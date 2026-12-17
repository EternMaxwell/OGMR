#pragma once

#include "ogmr/ogmr.h"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <new>
#include <string_view>
#include <type_traits>
#include <utility>

namespace ogmr::detail {

inline size_t checkedMulSize(size_t a, size_t b) {
    if (a != 0u && b > std::numeric_limits<size_t>::max() / a) {
        throw std::bad_alloc();
    }
    return a * b;
}

inline size_t checkedAddSize(size_t a, size_t b) {
    if (b > std::numeric_limits<size_t>::max() - a) {
        throw std::bad_alloc();
    }
    return a + b;
}

/**
 * Value-copied custom aligned allocator wrapper enforcing every OgmrAllocator TCB contract:
 *  - alignment is always a non-zero power of 2 (>= alignof(void*))
 *  - allocate / reallocate are NEVER called with size == 0 or newSize == 0
 *  - reallocate ALWAYS receives non-NULL ptr with original (oldSize, alignment) and preserves ptr on NULL failure
 *  - deallocate is NEVER called with NULL
 */
struct AllocState {
    OgmrAllocator custom{};
    bool hasCustom = false;

    AllocState() noexcept = default;

    explicit AllocState(const OgmrAllocator* a) noexcept {
        if (a && a->allocate && a->reallocate && a->deallocate) {
            custom = *a;
            hasCustom = true;
        }
    }

    static constexpr size_t normalizeAlign(size_t align) noexcept {
        constexpr size_t kMaxPow2 = size_t{1} << (sizeof(size_t) * 8u - 1u);
        if (align > kMaxPow2) return 0; // No representable alignment can satisfy this request.
        if (align < alignof(void*)) {
            align = alignof(void*);
        }
        if (!std::has_single_bit(align)) {
            align = std::bit_ceil(align);
        }
        return align;
    }

    void* allocate(size_t size, size_t align = alignof(std::max_align_t)) const noexcept {
        if (size == 0) size = 1;
        align = normalizeAlign(align);
        if (!align) return nullptr;
        if (hasCustom) {
            return custom.allocate(custom.userdata, size, align);
        }
        if (align <= __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
            return ::operator new(size, std::nothrow);
        }
        return ::operator new(size, std::align_val_t{align}, std::nothrow);
    }

    void* reallocate(void* ptr, size_t oldSize, size_t newSize,
                     size_t align = alignof(std::max_align_t)) const noexcept {
        if (newSize == 0) newSize = 1;
        align = normalizeAlign(align);
        if (!align) return nullptr;
        if (!ptr) {
            return allocate(newSize, align);
        }
        if (oldSize == 0) oldSize = 1;
        if (hasCustom) {
            return custom.reallocate(custom.userdata, ptr, oldSize, newSize, align);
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
        align = normalizeAlign(align);
        if (!align) return;
        if (hasCustom) {
            custom.deallocate(custom.userdata, ptr, size, align);
            return;
        }
        if (align <= __STDCPP_DEFAULT_NEW_ALIGNMENT__) {
            ::operator delete(ptr);
            return;
        }
        ::operator delete(ptr, std::align_val_t{align});
    }

    bool operator==(const AllocState& o) const noexcept {
        if (hasCustom != o.hasCustom) return false;
        if (!hasCustom) return true;
        return custom.userdata == o.custom.userdata &&
               custom.allocate == o.custom.allocate &&
               custom.reallocate == o.custom.reallocate &&
               custom.deallocate == o.custom.deallocate;
    }

    template <typename T, typename... Args>
    T* create(Args&&... args) const {
        void* mem = allocate(sizeof(T), alignof(T));
        if (!mem) throw std::bad_alloc();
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
};

/**
 * Lightweight allocator tag carrying AllocState for CoreVec / CoreString construction.
 */
template <typename T>
class CoreAllocator {
public:
    using value_type = T;
    AllocState state;

    CoreAllocator() noexcept = default;
    explicit CoreAllocator(AllocState s) noexcept : state(s) {}

    template <typename U>
    CoreAllocator(const CoreAllocator<U>& o) noexcept : state(o.state) {}

    template <typename U>
    bool operator==(const CoreAllocator<U>& o) const noexcept {
        return state == o.state;
    }
};

/**
 * Zero-proxy dynamic array routed exclusively through AllocState.
 * Empty construction is unconditionally noexcept with ZERO heap allocation in ALL build modes
 * (eliminating MSVC Debug _Container_proxy global operator new entirely).
 */
template <typename T>
class CoreVec {
public:
    using value_type      = T;
    using iterator        = T*;
    using const_iterator  = const T*;
    using difference_type = std::ptrdiff_t;
    using size_type       = size_t;

    CoreVec() noexcept = default;
    explicit CoreVec(AllocState a) noexcept : alloc_(a) {}
    explicit CoreVec(CoreAllocator<T> a) noexcept : alloc_(a.state) {}

    CoreVec(size_t count, const T& val, AllocState a) : alloc_(a) {
        try {
            assign(count, val);
        } catch (...) {
            destroyAll();
            if (data_) alloc_.deallocate(data_, cap_ * sizeof(T), alignof(T));
            data_ = nullptr;
            cap_ = 0;
            throw;
        }
    }

    CoreVec(size_t count, const T& val, CoreAllocator<T> a) : alloc_(a.state) {
        try {
            assign(count, val);
        } catch (...) {
            destroyAll();
            if (data_) alloc_.deallocate(data_, cap_ * sizeof(T), alignof(T));
            data_ = nullptr;
            cap_ = 0;
            throw;
        }
    }

    CoreVec(const CoreVec& o) : alloc_(o.alloc_) {
        if (o.size_ > 0) {
            try {
                reserve(o.size_);
                for (size_t i = 0; i < o.size_; ++i) {
                    ::new (static_cast<void*>(data_ + i)) T(o.data_[i]);
                    ++size_;
                }
            } catch (...) {
                destroyAll();
                if (data_) alloc_.deallocate(data_, cap_ * sizeof(T), alignof(T));
                data_ = nullptr;
                cap_ = 0;
                throw;
            }
        }
    }

    CoreVec& operator=(const CoreVec& o) {
        if (this == &o) return *this;
        CoreVec tmp(o);
        swap(tmp);
        return *this;
    }

    CoreVec(CoreVec&& o) noexcept
        : alloc_(o.alloc_),
          data_(std::exchange(o.data_, nullptr)),
          size_(std::exchange(o.size_, 0)),
          cap_(std::exchange(o.cap_, 0)) {}

    CoreVec& operator=(CoreVec&& o) noexcept {
        if (this == &o) return *this;
        destroyAll();
        if (data_) {
            alloc_.deallocate(data_, cap_ * sizeof(T), alignof(T));
        }
        alloc_ = o.alloc_;
        data_  = std::exchange(o.data_, nullptr);
        size_  = std::exchange(o.size_, 0);
        cap_   = std::exchange(o.cap_, 0);
        return *this;
    }

    ~CoreVec() noexcept {
        destroyAll();
        if (data_) {
            alloc_.deallocate(data_, cap_ * sizeof(T), alignof(T));
        }
    }

    CoreAllocator<T> get_allocator() const noexcept { return CoreAllocator<T>{alloc_}; }
    const AllocState& allocState() const noexcept { return alloc_; }

    T* data() noexcept { return data_; }
    const T* data() const noexcept { return data_; }
    size_t size() const noexcept { return size_; }
    size_t capacity() const noexcept { return cap_; }
    bool empty() const noexcept { return size_ == 0; }

    T* begin() noexcept { return data_; }
    const T* begin() const noexcept { return data_; }
    T* end() noexcept { return data_ + size_; }
    const T* end() const noexcept { return data_ + size_; }

    T& front() noexcept { return data_[0]; }
    const T& front() const noexcept { return data_[0]; }
    T& back() noexcept { return data_[size_ - 1]; }
    const T& back() const noexcept { return data_[size_ - 1]; }

    T& operator[](size_t i) noexcept { return data_[i]; }
    const T& operator[](size_t i) const noexcept { return data_[i]; }

    void clear() noexcept {
        destroyAll();
    }

    void swap(CoreVec& o) noexcept {
        std::swap(alloc_, o.alloc_);
        std::swap(data_, o.data_);
        std::swap(size_, o.size_);
        std::swap(cap_, o.cap_);
    }

    void reserve(size_t newCap) {
        if (newCap <= cap_) return;
        if (newCap > (std::numeric_limits<size_t>::max)() / sizeof(T)) {
            throw std::bad_alloc();
        }
        void* mem = alloc_.allocate(newCap * sizeof(T), alignof(T));
        if (!mem) throw std::bad_alloc();
        T* newData = static_cast<T*>(mem);
        size_t constructed = 0;
        try {
            for (size_t i = 0; i < size_; ++i) {
                if constexpr (std::is_nothrow_move_constructible_v<T> || !std::is_copy_constructible_v<T>) {
                    ::new (static_cast<void*>(newData + i)) T(std::move(data_[i]));
                } else {
                    ::new (static_cast<void*>(newData + i)) T(data_[i]);
                }
                ++constructed;
            }
        } catch (...) {
            for (size_t j = constructed; j > 0; --j) {
                newData[j - 1].~T();
            }
            alloc_.deallocate(newData, newCap * sizeof(T), alignof(T));
            throw;
        }
        const size_t oldSize = size_;
        destroyAll();
        if (data_) {
            alloc_.deallocate(data_, cap_ * sizeof(T), alignof(T));
        }
        data_ = newData;
        size_ = oldSize;
        cap_  = newCap;
    }

    void assign(size_t count, const T& val) {
        if (count == 0) {
            clear();
            return;
        }
        T valCopy(val);
        if (count > cap_) {
            CoreVec tmp(alloc_);
            tmp.reserve(count);
            for (size_t i = 0; i < count; ++i) {
                ::new (static_cast<void*>(tmp.data_ + i)) T(valCopy);
                ++tmp.size_;
            }
            swap(tmp);
            return;
        }
        clear();
        for (size_t i = 0; i < count; ++i) {
            ::new (static_cast<void*>(data_ + i)) T(valCopy);
            ++size_;
        }
    }

    void resize(size_t newSize) {
        if (newSize < size_) {
            while (size_ > newSize) {
                data_[--size_].~T();
            }
            return;
        }
        if (newSize > cap_) {
            reserve(growCap(newSize));
        }
        while (size_ < newSize) {
            ::new (static_cast<void*>(data_ + size_)) T();
            ++size_;
        }
    }

    void resize(size_t newSize, const T& val) {
        if (newSize < size_) {
            while (size_ > newSize) {
                data_[--size_].~T();
            }
            return;
        }
        if (newSize > size_) {
            T valCopy(val);
            if (newSize > cap_) {
                reserve(growCap(newSize));
            }
            while (size_ < newSize) {
                ::new (static_cast<void*>(data_ + size_)) T(valCopy);
                ++size_;
            }
        }
    }

    template <typename... Args>
    T& emplace_back(Args&&... args) {
        if (size_ == cap_) {
            T tmp(std::forward<Args>(args)...);
            reserve(growCap(size_ + 1));
            ::new (static_cast<void*>(data_ + size_)) T(std::move(tmp));
            return data_[size_++];
        }
        ::new (static_cast<void*>(data_ + size_)) T(std::forward<Args>(args)...);
        return data_[size_++];
    }

    void push_back(const T& val) {
        if (size_ == cap_) {
            T tmp(val);
            reserve(growCap(size_ + 1));
            ::new (static_cast<void*>(data_ + size_)) T(std::move(tmp));
            ++size_;
            return;
        }
        ::new (static_cast<void*>(data_ + size_)) T(val);
        ++size_;
    }

    void push_back(T&& val) {
        if (size_ == cap_) {
            T tmp(std::move(val));
            reserve(growCap(size_ + 1));
            ::new (static_cast<void*>(data_ + size_)) T(std::move(tmp));
            ++size_;
            return;
        }
        ::new (static_cast<void*>(data_ + size_)) T(std::move(val));
        ++size_;
    }

    void pop_back() noexcept {
        if (size_ > 0) {
            data_[--size_].~T();
        }
    }

    iterator insert(const_iterator pos, T&& val) {
        const size_t idx = data_ ? static_cast<size_t>(pos - data_) : 0u;
        T tmp(std::move(val));
        if (size_ == cap_) reserve(growCap(size_ + 1));
        return insertMoveAt(idx, std::move(tmp));
    }

    iterator insert(const_iterator pos, const T& val) {
        T tmp(val);
        return insert(pos, std::move(tmp));
    }

    // Precondition (matching C++23 std::vector::insert [sequence.reqmts]):
    //   [first, last) MUST NOT be iterators into *this (non-aliasing input range).
    template <typename InputIt>
    iterator insert(const_iterator pos, InputIt first, InputIt last) {
        const size_t idx = data_ ? static_cast<size_t>(pos - data_) : 0u;
        const size_t count = static_cast<size_t>(last - first);
        if (count == 0) return data_ + idx;
        if constexpr (std::is_nothrow_move_constructible_v<T> &&
                      std::is_nothrow_move_assignable_v<T>) {
            if (size_ + count <= cap_) {
                // Spare capacity already exists: zero allocation, per-element rollback on throw, and
                // direct move-only 3-reversal rotation (never calls potentially throwing ADL swap!).
                const size_t oldSize = size_;
                try {
                    for (InputIt it = first; it != last; ++it) {
                        ::new (static_cast<void*>(data_ + size_)) T(*it);
                        ++size_;
                    }
                } catch (...) {
                    while (size_ > oldSize) {
                        pop_back();
                    }
                    throw;
                }
                reverseMove(data_ + idx, data_ + oldSize);
                reverseMove(data_ + oldSize, data_ + size_);
                reverseMove(data_ + idx, data_ + size_);
                return data_ + idx;
            }
            // Growth with nothrow-movable T: construct [first, last) FIRST before touching *this
            // (strong guarantee for non-aliasing ranges, even for move-only types!), then move & rotate noexcept.
            CoreVec<T> tmp(alloc_);
            tmp.reserve(growCap(size_ + count));
            for (InputIt it = first; it != last; ++it) {
                tmp.emplace_back(*it);
            }
            for (size_t i = 0; i < size_; ++i) {
                tmp.push_back(std::move(data_[i]));
            }
            reverseMove(tmp.data_, tmp.data_ + count);
            reverseMove(tmp.data_ + count, tmp.data_ + count + idx);
            reverseMove(tmp.data_, tmp.data_ + count + idx);
            *this = std::move(tmp);
            return data_ + idx;
        } else {
            // Potentially throwing moves: stage into a fresh buffer and commit atomically
            // (copying if copyable for strong guarantee, or moving for move-only throwing types).
            CoreVec<T> tmp(alloc_);
            tmp.reserve(growCap(size_ + count));
            for (size_t i = 0; i < idx; ++i) {
                if constexpr (std::is_copy_constructible_v<T>) tmp.push_back(data_[i]);
                else tmp.push_back(std::move(data_[i]));
            }
            for (InputIt it = first; it != last; ++it) {
                tmp.emplace_back(*it);
            }
            for (size_t i = idx; i < size_; ++i) {
                if constexpr (std::is_copy_constructible_v<T>) tmp.push_back(data_[i]);
                else tmp.push_back(std::move(data_[i]));
            }
            *this = std::move(tmp);
            return data_ + idx;
        }
    }

    iterator erase(const_iterator pos) noexcept(std::is_nothrow_move_assignable_v<T>) {
        const size_t idx = static_cast<size_t>(pos - data_);
        for (size_t i = idx; i + 1 < size_; ++i) {
            data_[i] = std::move(data_[i + 1]);
        }
        data_[--size_].~T();
        return data_ + idx;
    }

private:
    static void reverseMove(T* first, T* last) noexcept {
        while (first != last && first != --last) {
            T tmp(std::move(*first));
            *first = std::move(*last);
            *last  = std::move(tmp);
            ++first;
        }
    }

    size_t growCap(size_t minCap) const noexcept {
        size_t next = (cap_ == 0) ? 4u : (cap_ + (cap_ >> 1) + 1u);
        if (next < minCap) next = minCap;
        return next;
    }

    iterator insertMoveAt(size_t idx, T&& val) {
        if (idx == size_) {
            ::new (static_cast<void*>(data_ + size_)) T(std::move(val));
            ++size_;
            return data_ + idx;
        }
        if constexpr (std::is_nothrow_move_constructible_v<T> && std::is_nothrow_move_assignable_v<T>) {
            ::new (static_cast<void*>(data_ + size_)) T(std::move(data_[size_ - 1]));
            for (size_t i = size_ - 1; i > idx; --i) {
                data_[i] = std::move(data_[i - 1]);
            }
            data_[idx] = std::move(val);
            ++size_;
            return data_ + idx;
        } else {
            // Track live size_ immediately so ~CoreVec destroys all constructed elements if any move throws.
            ::new (static_cast<void*>(data_ + size_)) T(std::move(data_[size_ - 1]));
            ++size_;
            for (size_t i = size_ - 2; i > idx; --i) {
                data_[i] = std::move(data_[i - 1]);
            }
            data_[idx] = std::move(val);
            return data_ + idx;
        }
    }

    void destroyAll() noexcept {
        for (size_t i = size_; i > 0; --i) {
            data_[i - 1].~T();
        }
        size_ = 0;
    }

    AllocState alloc_{};
    T* data_ = nullptr;
    size_t size_ = 0;
    size_t cap_ = 0;
};

template<class T>
void growReserve(CoreVec<T>& vec, size_t needed) {
    const auto cap = vec.capacity();
    if (needed <= cap) return;
    const auto doubled = cap <= (SIZE_MAX / sizeof(T)) / 2 ? cap + cap : needed;
    vec.reserve(std::max(needed, doubled));
}

/**
 * Zero-proxy UTF-8 string backed by CoreVec<char> (zero heap allocation on empty construction).
 */
class CoreString {
public:
    CoreString() noexcept = default;
    explicit CoreString(AllocState a) noexcept : buf_(a) {}
    explicit CoreString(CoreAllocator<char> a) noexcept : buf_(a) {}

    void assign(const char* s, size_t n) {
        buf_.clear();
        if (n > 0 && s) {
            buf_.reserve(n);
            for (size_t i = 0; i < n; ++i) {
                buf_.push_back(s[i]);
            }
        }
    }

    void assign(std::string_view sv) { assign(sv.data(), sv.size()); }

    const char* data() const noexcept { return buf_.data(); }
    size_t size() const noexcept { return buf_.size(); }
    bool empty() const noexcept { return buf_.empty(); }

    operator std::string_view() const noexcept {
        return std::string_view{buf_.data(), buf_.size()};
    }

    bool operator==(const CoreString& o) const noexcept {
        return std::string_view{*this} == std::string_view{o};
    }

    bool operator!=(const CoreString& o) const noexcept {
        return !(*this == o);
    }

private:
    CoreVec<char> buf_;
};

/**
 * 16-byte-aligned opaque Locus byte buffer (alignof(std::max_align_t) guaranteed on every non-empty view).
 * Uses 32-byte SBO inline storage for small world structs AND an atomic-refcounted immutable heap block
 * for larger payloads so copy construction and copy assignment are ALWAYS O(1), zero-alloc, and noexcept
 * (eliminating all mid-step locus-copy OOM failure paths), while preserving custom allocator reallocate()
 * when growing uniquely-owned heap payloads.
 */
#if defined(_MSC_VER)
#  pragma warning(push)
#  pragma warning(disable : 4324)
#endif
class AlignedLocusBuf {
public:
    static constexpr size_t kInlineCap = 32;
    static constexpr size_t kAlign = (alignof(std::max_align_t) > 16) ? alignof(std::max_align_t) : 16;
    static_assert(kAlign >= 16 && kAlign >= alignof(std::max_align_t));

    struct alignas(kAlign) SharedBlock {
        std::atomic<uint64_t> refCount{1};
        size_t cap = 0;

        uint8_t* payload() noexcept { return reinterpret_cast<uint8_t*>(this + 1); }
        const uint8_t* payload() const noexcept { return reinterpret_cast<const uint8_t*>(this + 1); }
    };
    static_assert(sizeof(SharedBlock) % kAlign == 0);
    static_assert(std::is_trivially_destructible_v<SharedBlock>);

    AlignedLocusBuf() noexcept = default;
    explicit AlignedLocusBuf(AllocState a) noexcept : alloc_(a) {}

    AlignedLocusBuf(const AlignedLocusBuf& o) noexcept
        : alloc_(o.alloc_), block_(o.block_), size_(o.size_) {
        if (block_) {
            block_->refCount.fetch_add(1, std::memory_order_relaxed);
        } else if (size_ > 0) {
            std::memcpy(inline_, o.inline_, size_);
        }
    }

    AlignedLocusBuf& operator=(const AlignedLocusBuf& o) noexcept {
        if (this == &o) return *this;
        if (o.block_) {
            o.block_->refCount.fetch_add(1, std::memory_order_relaxed);
        }
        releaseBlock();
        alloc_ = o.alloc_;
        block_ = o.block_;
        size_  = o.size_;
        if (!block_ && size_ > 0) {
            std::memcpy(inline_, o.inline_, size_);
        }
        return *this;
    }

    AlignedLocusBuf(AlignedLocusBuf&& o) noexcept
        : alloc_(o.alloc_), block_(std::exchange(o.block_, nullptr)), size_(std::exchange(o.size_, 0)) {
        if (!block_ && size_ > 0) {
            std::memcpy(inline_, o.inline_, size_);
        }
    }

    AlignedLocusBuf& operator=(AlignedLocusBuf&& o) noexcept {
        if (this == &o) return *this;
        releaseBlock();
        alloc_ = o.alloc_;
        block_ = std::exchange(o.block_, nullptr);
        size_  = std::exchange(o.size_, 0);
        if (!block_ && size_ > 0) {
            std::memcpy(inline_, o.inline_, size_);
        }
        return *this;
    }

    ~AlignedLocusBuf() noexcept { releaseBlock(); }

    void assign(const void* src, size_t n) {
        if (!src || n == 0) {
            releaseBlock();
            size_ = 0;
            return;
        }
        if (n <= kInlineCap) {
            // Stage on stack so src aliasing block_->payload() or inline_ is always safe.
            uint8_t tmp[kInlineCap];
            std::memcpy(tmp, src, n);
            releaseBlock();
            std::memcpy(inline_, tmp, n);
            size_ = n;
            return;
        }
        if (n > (std::numeric_limits<size_t>::max)() - sizeof(SharedBlock)) {
            throw std::bad_alloc();
        }
        if (block_ && block_->refCount.load(std::memory_order_acquire) == 1u) {
            if (n <= block_->cap) {
                std::memmove(block_->payload(), src, n);
                size_ = n;
                return;
            }
            const auto srcAddr = reinterpret_cast<uintptr_t>(src);
            const auto blkBeg  = reinterpret_cast<uintptr_t>(block_->payload());
            const auto blkEnd  = blkBeg + block_->cap;
            const bool overlapsBlock = (srcAddr >= blkBeg && srcAddr < blkEnd) ||
                                       (srcAddr < blkBeg && srcAddr + n > blkBeg);
            if (!overlapsBlock) {
                const size_t oldBytes = sizeof(SharedBlock) + block_->cap;
                const size_t newBytes = sizeof(SharedBlock) + n;
                void* mem = alloc_.reallocate(block_, oldBytes, newBytes, kAlign);
                if (!mem) throw std::bad_alloc();
                block_ = ::new (mem) SharedBlock{};
                block_->cap = n;
                std::memcpy(block_->payload(), src, n);
                size_ = n;
                return;
            }
        }
        const size_t totalBytes = sizeof(SharedBlock) + n;
        void* mem = alloc_.allocate(totalBytes, kAlign);
        if (!mem) throw std::bad_alloc();
        auto* next = ::new (mem) SharedBlock{};
        next->cap = n;
        std::memcpy(next->payload(), src, n);
        releaseBlock();
        block_ = next;
        size_  = n;
    }

    void assign(OgmrBytesView v) { assign(v.data, v.size); }

    void clear() noexcept {
        releaseBlock();
        size_ = 0;
    }

    bool empty() const noexcept { return size_ == 0; }
    size_t size() const noexcept { return size_; }
    const uint8_t* data() const noexcept { return block_ ? block_->payload() : inline_; }
    const AllocState& allocState() const noexcept { return alloc_; }

    OgmrBytesView view() const noexcept {
        return OgmrBytesView{size_ > 0 ? static_cast<const void*>(data()) : nullptr, size_};
    }

private:
    void releaseBlock() noexcept {
        if (block_) {
            if (block_->refCount.fetch_sub(1, std::memory_order_acq_rel) == 1u) {
                const size_t totalBytes = sizeof(SharedBlock) + block_->cap;
                block_->~SharedBlock();
                alloc_.deallocate(block_, totalBytes, kAlign);
            }
            block_ = nullptr;
        }
    }

    AllocState alloc_{};
    SharedBlock* block_ = nullptr;
    size_t size_ = 0;
    alignas(kAlign) uint8_t inline_[kInlineCap]{};
};
#if defined(_MSC_VER)
#  pragma warning(pop)
#endif

/** Base class for internally retained atomic ref-counted immutable assets and contexts. */
template <typename Derived>
struct RefCounted {
    std::atomic<uint64_t> refCount{1};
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

/** RAII intrusive smart pointer for RefCounted handles (guarantees order-independent lifetime). */
template <typename T>
class IntrusivePtr {
public:
    IntrusivePtr() noexcept = default;
    explicit IntrusivePtr(T* ptr, bool addRef = false) noexcept : ptr_(ptr) {
        if (ptr_ && addRef) ptr_->addRef();
    }
    IntrusivePtr(const IntrusivePtr& o) noexcept : ptr_(o.ptr_) {
        if (ptr_) ptr_->addRef();
    }
    IntrusivePtr& operator=(const IntrusivePtr& o) noexcept {
        IntrusivePtr tmp(o);
        std::swap(ptr_, tmp.ptr_);
        return *this;
    }
    IntrusivePtr(IntrusivePtr&& o) noexcept : ptr_(std::exchange(o.ptr_, nullptr)) {}
    IntrusivePtr& operator=(IntrusivePtr&& o) noexcept {
        IntrusivePtr tmp(std::move(o));
        std::swap(ptr_, tmp.ptr_);
        return *this;
    }
    ~IntrusivePtr() noexcept {
        if (ptr_) ptr_->release();
    }

    T* get() const noexcept { return ptr_; }
    T* operator->() const noexcept { return ptr_; }
    T& operator*() const noexcept { return *ptr_; }
    explicit operator bool() const noexcept { return ptr_ != nullptr; }

    T* detach() noexcept { return std::exchange(ptr_, nullptr); }
    void reset(T* p = nullptr, bool addRef = false) noexcept {
        if (p && addRef) p->addRef();
        T* old = std::exchange(ptr_, p);
        if (old) old->release();
    }

private:
    T* ptr_ = nullptr;
};

} // namespace ogmr::detail
