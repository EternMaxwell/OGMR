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

struct AllocOwner {
    std::atomic<uint32_t> refs{1};
    OgmrUserdataDestroyCallback destroy = nullptr;
    void* userdata = nullptr;
    bool armed = false;

    void addRef() noexcept {
        refs.fetch_add(1, std::memory_order_relaxed);
    }

    void release() noexcept {
        if (refs.fetch_sub(1, std::memory_order_acq_rel) == 1) {
            if (armed && destroy) {
                destroy(userdata);
            }
            delete this;
        }
    }
};

struct AllocState {
    OgmrAllocator custom = OGMR_ALLOCATOR_INIT;
    bool hasCustom = false;
    AllocOwner* owner = nullptr;

    AllocState() noexcept = default;
    explicit AllocState(const OgmrAllocator* a) {
        if (a && a->alloc && a->free) {
            custom = *a;
            hasCustom = true;
            if (a->destroyUserdata) {
                owner = new AllocOwner{};
                owner->destroy = a->destroyUserdata;
                owner->userdata = a->userdata;
            }
        }
    }

    AllocState(const AllocState& o) noexcept
        : custom(o.custom), hasCustom(o.hasCustom), owner(o.owner) {
        if (owner) owner->addRef();
    }

    AllocState& operator=(const AllocState& o) noexcept {
        if (this != &o) {
            if (owner != o.owner) {
                if (o.owner) o.owner->addRef();
                if (owner) owner->release();
                owner = o.owner;
            }
            custom = o.custom;
            hasCustom = o.hasCustom;
        }
        return *this;
    }

    AllocState(AllocState&& o) noexcept
        : custom(o.custom), hasCustom(o.hasCustom), owner(std::exchange(o.owner, nullptr)) {}

    AllocState& operator=(AllocState&& o) noexcept {
        if (this != &o) {
            if (owner) owner->release();
            custom = o.custom;
            hasCustom = o.hasCustom;
            owner = std::exchange(o.owner, nullptr);
        }
        return *this;
    }

    ~AllocState() noexcept {
        if (owner) owner->release();
    }

    void armDestroy() noexcept {
        if (owner) owner->armed = true;
    }

    void* allocate(size_t size, size_t align = alignof(std::max_align_t)) const noexcept {
        if (size == 0) size = 1;
        if (align < alignof(void*)) align = alignof(void*);
        if (hasCustom) {
            return custom.alloc(custom.userdata, size, align);
        }
        if (align <= __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
            return ::operator new(size, std::nothrow);
        }
        return ::operator new(size, std::align_val_t{align}, std::nothrow);
    }

    void* reallocate(void* ptr, size_t oldSize, size_t newSize, size_t align = alignof(std::max_align_t)) const noexcept {
        if (newSize == 0) newSize = 1;
        if (align < alignof(void*)) align = alignof(void*);
        if (!ptr) return allocate(newSize, align);
        if (oldSize == 0) oldSize = 1;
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
        void* next = allocate(newSize, align);
        if (!next) return nullptr;
        std::memcpy(next, ptr, oldSize < newSize ? oldSize : newSize);
        deallocate(ptr, oldSize, align);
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
        if (align <= __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
            ::operator delete(ptr);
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
    struct alignas(16) YyHeader {
        uint64_t size;
        uint64_t _pad;
    };
    static_assert(sizeof(YyHeader) == 16);

    static void* yyMalloc(void* ctx, size_t size) noexcept {
        if (size > SIZE_MAX - sizeof(YyHeader)) return nullptr;
        const auto* st = static_cast<const AllocState*>(ctx);
        const size_t total = sizeof(YyHeader) + size;
        void* raw = st->allocate(total, 16);
        if (!raw) return nullptr;
        auto* hdr = static_cast<YyHeader*>(raw);
        hdr->size = static_cast<uint64_t>(total);
        hdr->_pad = 0;
        return hdr + 1;
    }

    static void* yyRealloc(void* ctx, void* ptr, size_t /*oldSize*/, size_t size) noexcept {
        if (size > SIZE_MAX - sizeof(YyHeader)) return nullptr;
        const auto* st = static_cast<const AllocState*>(ctx);
        if (!ptr) return yyMalloc(ctx, size);
        auto* oldHdr = static_cast<YyHeader*>(ptr) - 1;
        const size_t oldTotal = static_cast<size_t>(oldHdr->size);
        const size_t newTotal = sizeof(YyHeader) + size;
        void* raw = st->reallocate(oldHdr, oldTotal, newTotal, 16);
        if (!raw) return nullptr;
        auto* newHdr = static_cast<YyHeader*>(raw);
        newHdr->size = static_cast<uint64_t>(newTotal);
        newHdr->_pad = 0;
        return newHdr + 1;
    }

    static void yyFree(void* ctx, void* ptr) noexcept {
        if (!ptr) return;
        const auto* st = static_cast<const AllocState*>(ctx);
        auto* hdr = static_cast<YyHeader*>(ptr) - 1;
        const size_t total = static_cast<size_t>(hdr->size);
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

// Non-owning-allocator byte buffer with 32-byte inline SBO (zero AllocOwner atomics on copy/move/dtor).
// Caller guarantees the referenced `AllocState` outlives this `ByteBuf` (e.g., `OgmrRunImpl::alloc`).
class ByteBuf {
public:
    static constexpr size_t kInlineCap = 32;

    ByteBuf() noexcept = default;
    explicit ByteBuf(const AllocState& a) noexcept : alloc_(&a) {}
    explicit ByteBuf(const AllocState* a) noexcept : alloc_(a) {}
    ByteBuf(const AllocState&&) = delete;

    ByteBuf(const ByteBuf& o) : alloc_(o.alloc_) {
        assign(o.data(), o.size_);
    }

    ByteBuf& operator=(const ByteBuf& o) {
        if (this == &o) return *this;
        if (!sameAllocator(alloc_, o.alloc_)) {
            ByteBuf tmp(o.alloc_);
            tmp.assign(o.data(), o.size_);
            *this = std::move(tmp);
            return *this;
        }
        assign(o.data(), o.size_);
        return *this;
    }

    ByteBuf(ByteBuf&& o) noexcept
        : alloc_(o.alloc_), size_(o.size_), cap_(o.cap_) {
        if (o.heap_) {
            heap_ = std::exchange(o.heap_, nullptr);
            o.size_ = 0;
            o.cap_ = kInlineCap;
        } else {
            if (size_ > 0) std::memcpy(inline_, o.inline_, size_);
            o.size_ = 0;
        }
    }

    ByteBuf& operator=(ByteBuf&& o) noexcept {
        if (this == &o) return *this;
        releaseHeap();
        alloc_ = o.alloc_;
        size_ = o.size_;
        if (o.heap_) {
            heap_ = std::exchange(o.heap_, nullptr);
            cap_ = o.cap_;
            o.size_ = 0;
            o.cap_ = kInlineCap;
        } else {
            cap_ = kInlineCap;
            if (size_ > 0) std::memcpy(inline_, o.inline_, size_);
            o.size_ = 0;
        }
        return *this;
    }

    ~ByteBuf() noexcept { releaseHeap(); }

    void assign(const void* src, size_t n) {
        if (!src || n == 0) {
            size_ = 0;
            return;
        }
        if (n <= cap_) {
            std::memmove(data(), src, n);
            size_ = n;
            return;
        }
        void* mem = allocPtr()->allocate(n, alignof(std::max_align_t));
        if (!mem) throw std::bad_alloc();
        std::memcpy(mem, src, n);
        releaseHeap();
        heap_ = static_cast<uint8_t*>(mem);
        cap_ = n;
        size_ = n;
    }

    void clear() noexcept { size_ = 0; }
    bool empty() const noexcept { return size_ == 0; }
    size_t size() const noexcept { return size_; }
    const uint8_t* data() const noexcept { return heap_ ? heap_ : inline_; }
    uint8_t* data() noexcept { return heap_ ? heap_ : inline_; }
    const AllocState* allocatorPtr() const noexcept { return alloc_; }

    OgmrBytesView view() const noexcept {
        return OgmrBytesView{size_ > 0 ? data() : nullptr, size_};
    }

private:
    static const AllocState& defaultAlloc() noexcept {
        static const AllocState kDefault{};
        return kDefault;
    }

    const AllocState* allocPtr() const noexcept {
        return alloc_ ? alloc_ : &defaultAlloc();
    }

    static bool sameAllocator(const AllocState* a, const AllocState* b) noexcept {
        if (a == b) return true;
        const AllocState& ra = a ? *a : defaultAlloc();
        const AllocState& rb = b ? *b : defaultAlloc();
        if (ra.hasCustom != rb.hasCustom) return false;
        if (!ra.hasCustom) return true;
        return ra.owner == rb.owner &&
               ra.custom.alloc == rb.custom.alloc &&
               ra.custom.realloc == rb.custom.realloc &&
               ra.custom.free == rb.custom.free &&
               ra.custom.userdata == rb.custom.userdata;
    }

    void releaseHeap() noexcept {
        if (heap_) {
            allocPtr()->deallocate(heap_, cap_, alignof(std::max_align_t));
            heap_ = nullptr;
            cap_ = kInlineCap;
        }
        size_ = 0;
    }

    const AllocState* alloc_ = nullptr;
    uint8_t* heap_ = nullptr;
    size_t size_ = 0;
    size_t cap_ = kInlineCap;
    alignas(std::max_align_t) uint8_t inline_[kInlineCap]{};
};

// Base class for all ref-counted opaque C ABI handles.
template <typename Derived>
struct RefCounted {
    std::atomic<uint32_t> refCount{1};
    AllocState alloc;

    explicit RefCounted(AllocState a) noexcept : alloc(std::move(a)) {}

    void addRef() noexcept {
        refCount.fetch_add(1, std::memory_order_relaxed);
    }

    void release() noexcept {
        if (refCount.fetch_sub(1, std::memory_order_acq_rel) == 1) {
            AllocState a = std::move(alloc);
            a.destroy(static_cast<Derived*>(this));
        }
    }
};

} // namespace ogmr::detail
