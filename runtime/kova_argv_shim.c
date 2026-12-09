// runtime/kova_argv_shim.c — Minimal cross-platform argv bridge (~45 LOC) for standalone `kova` CLI
#include <stdint.h>
#include <stddef.h>

#if defined(__APPLE__)
#include <crt_externs.h>
#include <sys/stat.h>

int64_t kova_os_chmod_exec(const char *path) {
    if (!path) return -1;
    return (int64_t)chmod(path, 0755);
}

int64_t kova_os_argc(void) {
    int *p = _NSGetArgc();
    return p ? (int64_t)(*p) : 0;
}

int64_t kova_os_arg_len(int64_t idx) {
    int *cp = _NSGetArgc();
    char ***vp = _NSGetArgv();
    if (!cp || !vp || idx < 0 || idx >= *cp) return -1;
    const char *s = (*vp)[idx];
    if (!s) return -1;
    int64_t n = 0;
    while (s[n] != '\0') n++;
    return n;
}

int64_t kova_os_arg_byte(int64_t idx, int64_t pos) {
    int *cp = _NSGetArgc();
    char ***vp = _NSGetArgv();
    if (!cp || !vp || idx < 0 || idx >= *cp || pos < 0) return -1;
    const char *s = (*vp)[idx];
    if (!s) return -1;
    return (int64_t)(uint8_t)s[pos];
}
#else
#if !defined(_WIN32)
#include <sys/stat.h>
int64_t kova_os_chmod_exec(const char *path) {
    if (!path) return -1;
    return (int64_t)chmod(path, 0755);
}
#else
int64_t kova_os_chmod_exec(const char *path) { (void)path; return 0; }
#endif
static int g_kova_argc = 0;
static char **g_kova_argv = NULL;

__attribute__((constructor))
static void kova_capture_argv(int argc, char **argv) {
    g_kova_argc = argc;
    g_kova_argv = argv;
}

int64_t kova_os_argc(void) { return (int64_t)g_kova_argc; }

int64_t kova_os_arg_len(int64_t idx) {
    if (!g_kova_argv || idx < 0 || idx >= g_kova_argc || !g_kova_argv[idx]) return -1;
    const char *s = g_kova_argv[idx];
    int64_t n = 0;
    while (s[n] != '\0') n++;
    return n;
}

int64_t kova_os_arg_byte(int64_t idx, int64_t pos) {
    if (!g_kova_argv || idx < 0 || idx >= g_kova_argc || !g_kova_argv[idx] || pos < 0) return -1;
    return (int64_t)(uint8_t)g_kova_argv[idx][pos];
}
#endif
