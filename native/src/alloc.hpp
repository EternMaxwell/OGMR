#pragma once

#include "ogmr/ogmr.h"
#include "yyjson.h"

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <new>
#include <type_traits>
#include <utility>

namespace ogmr::detail {

struct AllocState {
    OgmrAllocator custom = OGMR_ALLOCATOR_INIT;
    bool hasCustom = false;

    AllocState() = default;
    explicit AllocState(const OgmrAllocator* a) {
        if (a && a->alloc && a->free) {
            custom = *a;
            hasCustom = true;
        }
    }

    void* allocate(size_t size, size_t align = alignof(std::max_align_t)) const noexcept {
        if (size == 0) size = 1;
        if (align < alignof(void*)) align = alignof(void*);
        if (hasCustom) {
            return custom.alloc(custom.userdata, size, align);
        }
        return ::operator new(size, std::align_val_t{align}, std::nothrow);
    }

    void* reallocate(void* ptr, size_t oldSize, size_t newSize, size_t align = alignof(std::max_align_t)) const noexcept {
        if (newSize == 0) newSize = 1;
        if (align < alignof(void*)) align = alignof(void*);
        if (!ptr) return allocate(newSize, align);
        if (hasCustom) {
            if (custom.realloc) {
                return custom.realloc(custom.userdata, ptr, oldSize, newSize, align);
            }
            void* next = custom.alloc(custom.userdata, newSize, align);
            if (!next) return nullptr;
            std::memcpy(next, ptr, oldSize < newSize ? oldSize : newSize);
            custom.free(custom.userdata, ptr, oldSize, align);
            return next;
        }
        void* next = ::operator new(newSize, std::align_val_t{align}, std::nothrow);
        if (!next) return nullptr;
        std::memcpy(next, ptr, oldSize < newSize ? oldSize : newSize);
        ::operator delete(ptr, std::align_val_t{align});
        return next;
    }

    void deallocate(void* ptr, size_t size, size_t align = alignof(std::max_align_t)) const noexcept {
        if (!ptr) return;
        if (size == 0) size = 1;
        if (align < alignof(void*)) align = alignof(void*);
        if (hasCustom) {
            custom.free(custom.userdata, ptr, size, align);
            return;
        }
        ::operator delete(ptr, std::align_val_t{align});
    }

    template <typename T, typename... Args>
    T* create(Args&&... args) const {
        void* mem = allocate(sizeof(T), alignof(T));
        if (!mem) return nullptr;
        try {
            return ::new (mem) T(std::forward<Args>(args)...);
        } catch (...) {
            deallocate(mem, sizeof(T), alignof(T));
            throw;
        }
    }

    template <typename T>
    void destroy(T* ptr) const noexcept {
        if (!ptr) return;
        ptr->~T();
        deallocate(ptr, sizeof(T), alignof(T));
    }

    // Bridge into yyjson_alc so even temporary JSON parsing uses OgmrAllocator with exact size/align.
    struct YyHeader {
        size_t size;
        size_t _pad;
    };
    static_assert(sizeof(YyHeader) == 16);

    static void* yyMalloc(void* ctx, size_t size) noexcept {
        const auto* st = static_cast<const AllocState*>(ctx);
        const size_t total = sizeof(YyHeader) + size;
        void* raw = st->allocate(total, 16);
        if (!raw) return nullptr;
        auto* hdr = static_cast<YyHeader*>(raw);
        hdr->size = total;
        hdr->_pad = 0;
        return hdr + 1;
    }

    static void* yyRealloc(void* ctx, void* ptr, size_t /*oldSize*/, size_t size) noexcept {
        const auto* st = static_cast<const AllocState*>(ctx);
        if (!ptr) return yyMalloc(ctx, size);
        auto* oldHdr = static_cast<YyHeader*>(ptr) - 1;
        const size_t oldTotal = oldHdr->size;
        const size_t newTotal = sizeof(YyHeader) + size;
        void* raw = st->reallocate(oldHdr, oldTotal, newTotal, 16);
        if (!raw) return nullptr;
        auto* newHdr = static_cast<YyHeader*>(raw);
        newHdr->size = newTotal;
        newHdr->_pad = 0;
        return newHdr + 1;
    }

    static void yyFree(void* ctx, void* ptr) noexcept {
        if (!ptr) return;
        const auto* st = static_cast<const AllocState*>(ctx);
        auto* hdr = static_cast<YyHeader*>(ptr) - 1;
        const size_t total = hdr->size;
        st->deallocate(hdr, total, 16);
    }

    yyjson_alc makeYyjsonAlc() const noexcept {
        yyjson_alc alc{};
        alc.malloc = &AllocState::yyMalloc;
        alc.realloc = &AllocState::yyRealloc;
        alc.free = &AllocState::yyFree;
        alc.ctx = const_cast<AllocState*>(this);
        return alc;
    }
};

// Allocator-propagating byte buffer (guaranteed to always use AllocState on copy/move/grow).
class ByteBuf {
public:
    ByteBuf() = default;
    explicit ByteBuf(AllocState a) noexcept : alloc_(a) {}

    ByteBuf(const ByteBuf& o) : alloc_(o.alloc_) {
        assign(o.data_, o.size_);
    }

    ByteBuf& operator=(const ByteBuf& o) {
        if (this == &o) return *this;
        if (alloc_.hasCustom != o.alloc_.hasCustom ||
            alloc_.custom.alloc != o.alloc_.custom.alloc ||
            alloc_.custom.userdata != o.alloc_.custom.userdata) {
            releaseMem();
            alloc_ = o.alloc_;
        }
        assign(o.data_, o.size_);
        return *this;
    }

    ByteBuf(ByteBuf&& o) noexcept
        : alloc_(o.alloc_), data_(o.data_), size_(o.size_), cap_(o.cap_) {
        o.data_ = nullptr;
        o.size_ = 0;
        o.cap_ = 0;
    }

    ByteBuf& operator=(ByteBuf&& o) noexcept {
        if (this == &o) return *this;
        releaseMem();
        alloc_ = o.alloc_;
        data_ = o.data_;
        size_ = o.size_;
        cap_ = o.cap_;
        o.data_ = nullptr;
        o.size_ = 0;
        o.cap_ = 0;
        return *this;
    }

    ~ByteBuf() { releaseMem(); }

    void assign(const void* src, size_t n) {
        if (!src || n == 0) {
            size_ = 0;
            return;
        }
        if (n > cap_) {
            releaseMem();
            void* mem = alloc_.allocate(n, alignof(std::max_align_t));
            if (!mem) throw std::bad_alloc();
            data_ = static_cast<uint8_t*>(mem);
            cap_ = n;
        }
        std::memcpy(data_, src, n);
        size_ = n;
    }

    void clear() noexcept { size_ = 0; }
    bool empty() const noexcept { return size_ == 0; }
    size_t size() const noexcept { return size_; }
    const uint8_t* data() const noexcept { return data_; }
    uint8_t* data() noexcept { return data_; }
    AllocState allocator() const noexcept { return alloc_; }

    OgmrBytesView view() const noexcept {
        return OgmrBytesView{size_ > 0 ? data_ : nullptr, size_};
    }

private:
    void releaseMem() noexcept {
        if (data_) {
            alloc_.deallocate(data_, cap_, alignof(std::max_align_t));
            data_ = nullptr;
            size_ = 0;
            cap_ = 0;
        }
    }

    AllocState alloc_{};
    uint8_t* data_ = nullptr;
    size_t size_ = 0;
    size_t cap_ = 0;
};

// Base class for all ref-counted opaque C ABI handles.
template <typename Derived>
struct RefCounted {
    std::atomic<uint32_t> refCount{1};
    AllocState alloc;

    explicit RefCounted(AllocState a) noexcept : alloc(a) {}

    void addRef() noexcept {
        refCount.fetch_add(1, std::memory_order_relaxed);
    }

    void release() noexcept {
        if (refCount.fetch_sub(1, std::memory_order_acq_rel) == 1) {
            AllocState a = alloc;
            a.destroy(static_cast<Derived*>(this));
        }
    }
};

} // namespace ogmr::detail
