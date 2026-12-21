/* Auto-generated C99 FFI header by Taut compiler */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

extern int64_t kova_abi_version(void);
extern int64_t kova_verify_all_target_packs(void);
extern int64_t kova_verify_rules_count(void);
extern int64_t kova_verify_kir_cstr(const uint8_t* src);
extern int64_t kova_compile_kir_file(const uint8_t* src, int64_t target_id, int64_t opt_level, const uint8_t* out_path);
extern int64_t kova_compile_file(const uint8_t* in_path, int64_t target_id, int64_t opt_level, const uint8_t* out_path);
extern int64_t kova_compile_file_ex(const uint8_t* in_path, int64_t target_id, int64_t opt_level, int64_t debug_flag, const uint8_t* cache_dir, const uint8_t* out_path);
extern int64_t kova_jit_eval_0_i64(const uint8_t* in_path, const uint8_t* fn_name);
extern int64_t kova_build_exe_file(const uint8_t* src, int64_t target_id, int64_t opt_level, const uint8_t* entry_cstr, const uint8_t* out_path);
extern int64_t kova_build_exe_from_file(const uint8_t* in_path, int64_t target_id, int64_t opt_level, const uint8_t* entry_cstr, int64_t print_ret, const uint8_t* out_path);
extern int64_t kova_jit_eval_2_i64(const uint8_t* src, const uint8_t* fn_name, int64_t a0, int64_t a1);
extern int64_t kova_compile_smoke_code_bytes(int64_t target_id, int64_t opt_level);
extern int64_t kova_compile_kbc_buf(const uint8_t* kbc_ptr, int64_t kbc_len, int64_t target_id, int64_t opt_level, uint8_t* out_buf, int64_t out_cap);
extern int64_t kova_jit_compile_kbc_buf(const uint8_t* kbc_ptr, int64_t kbc_len, int64_t target_id, int64_t opt_level, uint8_t* out_code_buf, int64_t out_code_cap, uint8_t* out_meta_buf, int64_t out_meta_cap);
extern int32_t kova_supports_target(const uint8_t* target_cstr);
extern const uint8_t* kova_last_error(void);
extern void kova_free_buf(const uint8_t* ptr, int64_t len);
extern int64_t kova_compile_kbc_mem(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot);
extern int64_t kova_assemble(const uint8_t* src_ptr, int64_t src_len, const uint8_t* dialect_cstr, const uint8_t* target_cstr, int64_t* out_ptr_slot, int64_t* out_len_slot);
extern int64_t kova_targets_json(int64_t* out_ptr_slot, int64_t* out_len_slot);
extern int64_t kova_compile_kbc_mem_reentrant(const uint8_t* kbc_ptr, int64_t kbc_len, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot, int64_t* out_err_ptr_slot, int64_t* out_err_len_slot);
extern int64_t kova_thinlto_summary_mem(const uint8_t* kbc_ptr, int64_t kbc_len, int64_t* out_ptr_slot, int64_t* out_len_slot, int64_t* out_err_ptr_slot, int64_t* out_err_len_slot);
extern int64_t kova_compile_kbc_thinlto_mem_reentrant(const uint8_t* kbc_ptr, int64_t kbc_len, const int64_t* peer_ptrs, const int64_t* peer_lens, int64_t peer_count, const uint8_t* target_cstr, int64_t opt_level, int64_t* out_ptr_slot, int64_t* out_len_slot, int64_t* out_err_ptr_slot, int64_t* out_err_len_slot);

#ifdef __cplusplus
}
#endif
