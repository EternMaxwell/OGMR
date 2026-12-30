#ifndef OGMR_NAPI_MIN_H
#define OGMR_NAPI_MIN_H

// Minimal ABI-stable Node-API v8 header with zero external dependencies.
// Types, enum values, and struct layouts match the official Node-API v8 C ABI verbatim.

#include <cstddef>
#include <cstdint>

#define NAPI_VERSION 8
#define NAPI_AUTO_LENGTH SIZE_MAX

#if defined(_WIN32)
#  define OGMR_NODE_EXPORT __declspec(dllexport)
#elif (defined(__GNUC__) && __GNUC__ >= 4) || defined(__clang__)
#  define OGMR_NODE_EXPORT __attribute__((visibility("default")))
#else
#  define OGMR_NODE_EXPORT
#endif

extern "C" {

typedef struct napi_env__* napi_env;
typedef struct napi_value__* napi_value;
typedef struct napi_ref__* napi_ref;
typedef struct napi_handle_scope__* napi_handle_scope;
typedef struct napi_escapable_handle_scope__* napi_escapable_handle_scope;
typedef struct napi_callback_info__* napi_callback_info;

typedef enum {
    napi_ok = 0,
    napi_invalid_arg,
    napi_object_expected,
    napi_string_expected,
    napi_name_expected,
    napi_function_expected,
    napi_number_expected,
    napi_boolean_expected,
    napi_array_expected,
    napi_generic_failure,
    napi_pending_exception,
    napi_cancelled,
    napi_escape_called_twice,
    napi_handle_scope_mismatch,
    napi_callback_scope_mismatch,
    napi_queue_full,
    napi_closing,
    napi_bigint_expected,
    napi_date_expected,
    napi_arraybuffer_expected,
    napi_detachable_arraybuffer_expected,
    napi_would_deadlock,
    napi_no_external_buffers_allowed,
    napi_cannot_run_js
} napi_status;

typedef enum {
    napi_undefined = 0,
    napi_null,
    napi_boolean,
    napi_number,
    napi_string,
    napi_symbol,
    napi_object,
    napi_function,
    napi_external,
    napi_bigint
} napi_valuetype;

typedef enum {
    napi_int8_array = 0,
    napi_uint8_array,
    napi_uint8_clamped_array,
    napi_int16_array,
    napi_uint16_array,
    napi_int32_array,
    napi_uint32_array,
    napi_float32_array,
    napi_float64_array,
    napi_bigint64_array,
    napi_biguint64_array,
    napi_float16_array
} napi_typedarray_type;

typedef enum {
    napi_default = 0,
    napi_writable = 1 << 0,
    napi_enumerable = 1 << 1,
    napi_configurable = 1 << 2,
    napi_static = 1 << 10,
    napi_default_method = napi_writable | napi_configurable,
    napi_default_jsproperty = napi_writable | napi_enumerable | napi_configurable
} napi_property_attributes;

typedef napi_value (*napi_callback)(napi_env env, napi_callback_info info);
typedef void (*napi_finalize)(napi_env env, void* finalize_data, void* finalize_hint);

typedef struct {
    const char* utf8name;
    napi_value name;
    napi_callback method;
    napi_callback getter;
    napi_callback setter;
    napi_value value;
    napi_property_attributes attributes;
    void* data;
} napi_property_descriptor;

} // extern "C"

#define OGMR_NAPI_FUNCTIONS(X)                                                                                        \
    X(napi_define_properties, (napi_env, napi_value, size_t, const napi_property_descriptor*))                        \
    X(napi_get_cb_info, (napi_env, napi_callback_info, size_t*, napi_value*, napi_value*, void**))                    \
    X(napi_get_undefined, (napi_env, napi_value*))                                                                    \
    X(napi_get_null, (napi_env, napi_value*))                                                                         \
    X(napi_get_boolean, (napi_env, bool, napi_value*))                                                                \
    X(napi_typeof, (napi_env, napi_value, napi_valuetype*))                                                           \
    X(napi_coerce_to_bool, (napi_env, napi_value, napi_value*))                                                       \
    X(napi_create_object, (napi_env, napi_value*))                                                                    \
    X(napi_create_array_with_length, (napi_env, size_t, napi_value*))                                                 \
    X(napi_create_uint32, (napi_env, uint32_t, napi_value*))                                                          \
    X(napi_create_int32, (napi_env, int32_t, napi_value*))                                                            \
    X(napi_create_double, (napi_env, double, napi_value*))                                                            \
    X(napi_create_bigint_uint64, (napi_env, uint64_t, napi_value*))                                                   \
    X(napi_create_string_utf8, (napi_env, const char*, size_t, napi_value*))                                          \
    X(napi_create_function, (napi_env, const char*, size_t, napi_callback, void*, napi_value*))                       \
    X(napi_create_external, (napi_env, void*, napi_finalize, void*, napi_value*))                                     \
    X(napi_get_value_external, (napi_env, napi_value, void**))                                                        \
    X(napi_get_value_bool, (napi_env, napi_value, bool*))                                                             \
    X(napi_get_value_uint32, (napi_env, napi_value, uint32_t*))                                                       \
    X(napi_get_value_int32, (napi_env, napi_value, int32_t*))                                                         \
    X(napi_get_value_double, (napi_env, napi_value, double*))                                                         \
    X(napi_get_value_bigint_uint64, (napi_env, napi_value, uint64_t*, bool*))                                         \
    X(napi_get_value_string_utf8, (napi_env, napi_value, char*, size_t, size_t*))                                     \
    X(napi_set_named_property, (napi_env, napi_value, const char*, napi_value))                                       \
    X(napi_get_named_property, (napi_env, napi_value, const char*, napi_value*))                                      \
    X(napi_has_named_property, (napi_env, napi_value, const char*, bool*))                                            \
    X(napi_is_array, (napi_env, napi_value, bool*))                                                                   \
    X(napi_get_array_length, (napi_env, napi_value, uint32_t*))                                                       \
    X(napi_get_element, (napi_env, napi_value, uint32_t, napi_value*))                                                \
    X(napi_set_element, (napi_env, napi_value, uint32_t, napi_value))                                                 \
    X(napi_is_typedarray, (napi_env, napi_value, bool*))                                                              \
    X(napi_get_typedarray_info,                                                                                       \
      (napi_env, napi_value, napi_typedarray_type*, size_t*, void**, napi_value*, size_t*))                           \
    X(napi_create_arraybuffer, (napi_env, size_t, void**, napi_value*))                                               \
    X(napi_create_typedarray, (napi_env, napi_typedarray_type, size_t, napi_value, size_t, napi_value*))              \
    X(napi_create_reference, (napi_env, napi_value, uint32_t, napi_ref*))                                             \
    X(napi_delete_reference, (napi_env, napi_ref))                                                                    \
    X(napi_get_reference_value, (napi_env, napi_ref, napi_value*))                                                    \
    X(napi_call_function, (napi_env, napi_value, napi_value, size_t, const napi_value*, napi_value*))                 \
    X(napi_open_handle_scope, (napi_env, napi_handle_scope*))                                                         \
    X(napi_close_handle_scope, (napi_env, napi_handle_scope))                                                         \
    X(napi_create_error, (napi_env, napi_value, napi_value, napi_value*))                                             \
    X(napi_throw_error, (napi_env, const char*, const char*))                                                         \
    X(napi_throw_type_error, (napi_env, const char*, const char*))                                                    \
    X(napi_throw, (napi_env, napi_value))                                                                             \
    X(napi_is_exception_pending, (napi_env, bool*))                                                                   \
    X(napi_get_and_clear_last_exception, (napi_env, napi_value*))                                                     \
    X(napi_add_finalizer, (napi_env, napi_value, void*, napi_finalize, void*, napi_ref*))                             \
    X(napi_set_instance_data, (napi_env, void*, napi_finalize, void*))                                                \
    X(napi_get_instance_data, (napi_env, void**))

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  ifndef NOMINMAX
#    define NOMINMAX
#  endif
#  include <windows.h>
#  include <mutex>

#  define OGMR_NAPI_DECL(name, args) inline napi_status (*name) args = nullptr;
OGMR_NAPI_FUNCTIONS(OGMR_NAPI_DECL)
#  undef OGMR_NAPI_DECL

inline const char*& ogmr_napi_missing_symbol_storage() noexcept {
    static const char* missing = nullptr;
    return missing;
}

inline const char* ogmr_napi_missing_symbol() noexcept {
    return ogmr_napi_missing_symbol_storage();
}

inline bool ogmr_napi_has_throw_error() noexcept {
    return napi_throw_error != nullptr;
}

inline bool ogmr_napi_init() noexcept {
    static std::once_flag initOnce;
    static bool initialized = false;
    std::call_once(initOnce, []() noexcept {
        HMODULE host = GetModuleHandleW(nullptr);
        if (!host) {
            ogmr_napi_missing_symbol_storage() = "<GetModuleHandleW(nullptr) failed>";
            return;
        }
        bool ok = true;
#  define OGMR_NAPI_LOAD(name, args)                                                                                  \
        name = reinterpret_cast<napi_status (*) args>(GetProcAddress(host, #name));                                   \
        if (!name) {                                                                                                  \
            if (ogmr_napi_missing_symbol_storage() == nullptr) {                                                      \
                ogmr_napi_missing_symbol_storage() = #name;                                                           \
            }                                                                                                         \
            ok = false;                                                                                               \
        }
        OGMR_NAPI_FUNCTIONS(OGMR_NAPI_LOAD)
#  undef OGMR_NAPI_LOAD
        initialized = ok;
    });
    return initialized;
}
#else
extern "C" {
#  define OGMR_NAPI_DECL(name, args) OGMR_NODE_EXPORT napi_status name args;
OGMR_NAPI_FUNCTIONS(OGMR_NAPI_DECL)
#  undef OGMR_NAPI_DECL
}

inline const char* ogmr_napi_missing_symbol() noexcept {
    return nullptr;
}

inline bool ogmr_napi_has_throw_error() noexcept {
    return true;
}

inline bool ogmr_napi_init() noexcept {
    return true;
}
#endif

extern "C" OGMR_NODE_EXPORT int32_t node_api_module_get_api_version_v1(void);
extern "C" OGMR_NODE_EXPORT napi_value napi_register_module_v1(napi_env env, napi_value exports);

#endif // OGMR_NAPI_MIN_H
