// What GCC and Clang give for C's implementation-defined and undefined cases that the core
// picks a result for, computed at run time. Each case runs in a child process, so a trap is
// reported as its signal rather than ending the run. Inputs come from volatile variables so
// the compiler cannot fold them; the `folded_` cases use constants, to show where folding
// gives another answer. See README.md for how to run it.
#include <limits.h>
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile int32_t v_200 = 200, v_neg8 = -8, v_one = 1, v_zero = 0, v_minus1 = -1, v_5 = 5;
static volatile int32_t v_int_max = INT32_MAX, v_int_min = INT32_MIN;
static volatile uint32_t v_u3e9 = 3000000000u, v_32 = 32, v_33 = 33;
static volatile int32_t v_neg_shift = -1;
static volatile double v_1e20 = 1e20, v_m1e20 = -1e20, v_m1 = -1.0, v_zero_d = 0.0;
static volatile uintptr_t v_ptr_id = 42;
static int32_t *volatile v_null = 0;

enum small { SMALL_A, SMALL_B };
struct bits { int x : 3; };

static long long char_from_200(void) { return (char)v_200; }
static long long int8_from_200(void) { return (int8_t)v_200; }
static long long int32_from_3e9(void) { return (int32_t)v_u3e9; }
static long long shift_right_negative(void) { return v_neg8 >> 1; }
static long long enum_minus1_lt_0(void) { enum small e = (enum small)v_minus1; return e < 0; }
static long long plain_int_bitfield_7(void) { struct bits b; b.x = (int)(v_200 - 193); return b.x; }
static long long char_xff(void) { return '\xff'; }
static long long union_float_bits(void) {
  union { float f; uint32_t u; } x;
  x.f = (float)v_one;
  return x.u;
}
static long long nan_payload_kept(void) {
  // A NaN with a payload, copied through a double variable and through an addition.
  uint64_t bits = 0x7ff8000000000123ull, copied, added;
  volatile double d;
  memcpy((void *)&d, &bits, 8);
  double c = d;
  memcpy(&copied, &c, 8);
  double a = d + v_zero_d;
  memcpy(&added, &a, 8);
  return (copied == bits) * 10 + (added == bits);
}
static long long int_to_pointer_and_back(void) {
  int *p = (int *)v_ptr_id;
  return (long long)(uintptr_t)p;
}

static long long signed_overflow(void) { return v_int_max + v_one; }
static long long signed_overflow_compare(void) { int32_t x = v_int_max; return x + 1 > x; }
static long long int_min_div_minus1(void) { return v_int_min / v_minus1; }
static long long int_min_mod_minus1(void) { return v_int_min % v_minus1; }
static long long div_by_zero(void) { return v_one / v_zero; }
static long long unsigned_div_by_zero(void) { return (uint32_t)v_one / (uint32_t)v_zero; }
static long long mod_by_zero(void) { return v_5 % v_zero; }
static long long unsigned_mod_by_zero(void) { return (uint32_t)v_5 % (uint32_t)v_zero; }
static long long shift_by_32(void) { return 1u << v_32; }
static long long shift_by_33(void) { return 1u << v_33; }
static long long shift_by_minus1(void) { return 1u << v_neg_shift; }
static long long shift64_by_64(void) { return (long long)(1ull << (v_32 + v_32)); }
static long long double_1e20_to_int32(void) { return (int32_t)v_1e20; }
static long long double_m1e20_to_int32(void) { return (int32_t)v_m1e20; }
static long long nan_to_int32(void) { return (int32_t)(v_zero_d / v_zero_d); }
static long long minus1_to_uint32(void) { return (uint32_t)v_m1; }
static long long double_1e20_to_uint64(void) { return (long long)(uint64_t)v_1e20; }
__attribute__((noinline)) static int32_t read_uninit(int32_t c) {
  int32_t x;
  if (c) x = 7;
  return x;
}
static long long uninitialized_read(void) { return read_uninit(v_zero); }
static long long null_read(void) { return *v_null; }

// Unspecified: the order of calls that write what the other reads.
__attribute__((noinline)) static int32_t next_value(int32_t *s) { *s = *s * 5 + 1; return *s; }
__attribute__((noinline)) static int32_t pair_of(int32_t a, int32_t b) { return a * 1000 + b; }
static long long order_of_operands(void) {
  int32_t s = v_one;
  return next_value(&s) * 1000 + next_value(&s);
}
static long long order_of_compared(void) { int32_t s = v_one; return next_value(&s) < next_value(&s); }
static long long order_in_initializer(void) {
  int32_t s = v_one;
  struct { int32_t a, b; } p = { next_value(&s), next_value(&s) };
  return p.a * 1000 + p.b;
}
static long long order_of_arguments(void) {
  int32_t s = v_one;
  return pair_of(next_value(&s), next_value(&s));
}

// Unspecified: whether a variable is read before or after a call in another operand that writes it.
__attribute__((noinline)) static int32_t add_to(int32_t *a, int32_t b) { *a += b; return *a; }
static long long read_beside_call(void) { int32_t x = v_one; return x + add_to(&x, 1); }
static long long read_beside_call_compared(void) { int32_t x = v_one; return x < add_to(&x, 1); }
static long long read_beside_call_scaled(void) { int32_t x = v_one; return x * 1000 + add_to(&x, 1); }
static long long call_beside_read_scaled(void) { int32_t x = v_one; return add_to(&x, 1) * 1000 + x; }
static long long read_beside_call_assigned(void) {
  int32_t x = v_one;
  x = x + add_to(&x, 1);
  return x;
}
static long long read_beside_call_compound(void) {
  int32_t x = v_one;
  x += add_to(&x, 1);
  return x;
}
static long long read_beside_call_argument(void) { int32_t x = v_one; return pair_of(x, add_to(&x, 1)); }
static long long read_beside_call_initializer(void) {
  int32_t x = v_one;
  struct { int32_t a, b; } p = { x, add_to(&x, 1) };
  return p.a * 1000 + p.b;
}
static long long read_beside_call_index(void) {
  int32_t x = v_one;
  int32_t a[3] = { 0, 0, 0 };
  a[x] = add_to(&x, 1);
  return a[1] * 10 + a[2];
}
static long long read_in_argument_beside_call(void) {
  struct { int32_t x, y; } s = { v_one, v_one };
  return add_to(&s.y, s.x) * 1000 + add_to(&s.x, 7);
}

#pragma GCC diagnostic ignored "-Wshift-count-overflow"
#pragma GCC diagnostic ignored "-Wdiv-by-zero"
#pragma GCC diagnostic ignored "-Woverflow"
#pragma clang diagnostic ignored "-Wshift-count-overflow"
#pragma clang diagnostic ignored "-Wdivision-by-zero"
#pragma clang diagnostic ignored "-Wconstant-conversion"
#pragma clang diagnostic ignored "-Wliteral-conversion"
#pragma clang diagnostic ignored "-Winteger-overflow"
static long long folded_shift_by_32(void) { return 1u << 32; }
static long long folded_double_1e20_to_int32(void) { return (int32_t)1e20; }
static long long folded_signed_overflow(void) { return INT32_MAX + 1; }
static long long folded_div_by_zero(void) { int32_t z = 0; return 1 / z; }

#define CASE(f) {#f, f}
static const struct { const char *name; long long (*f)(void); } cases[] = {
  CASE(char_from_200), CASE(int8_from_200), CASE(int32_from_3e9), CASE(shift_right_negative),
  CASE(enum_minus1_lt_0), CASE(plain_int_bitfield_7), CASE(char_xff), CASE(union_float_bits),
  CASE(nan_payload_kept), CASE(int_to_pointer_and_back),
  CASE(signed_overflow), CASE(signed_overflow_compare), CASE(int_min_div_minus1),
  CASE(int_min_mod_minus1), CASE(div_by_zero), CASE(unsigned_div_by_zero), CASE(mod_by_zero),
  CASE(unsigned_mod_by_zero), CASE(shift_by_32),
  CASE(shift_by_33), CASE(shift_by_minus1), CASE(shift64_by_64), CASE(double_1e20_to_int32),
  CASE(double_m1e20_to_int32), CASE(nan_to_int32), CASE(minus1_to_uint32),
  CASE(double_1e20_to_uint64), CASE(uninitialized_read), CASE(null_read),
  CASE(order_of_operands), CASE(order_of_compared), CASE(order_in_initializer),
  CASE(order_of_arguments), CASE(read_beside_call), CASE(read_beside_call_compared),
  CASE(read_beside_call_scaled), CASE(call_beside_read_scaled), CASE(read_beside_call_assigned),
  CASE(read_beside_call_compound), CASE(read_beside_call_argument),
  CASE(read_beside_call_initializer), CASE(read_beside_call_index), CASE(read_in_argument_beside_call),
  CASE(folded_shift_by_32), CASE(folded_double_1e20_to_int32), CASE(folded_signed_overflow),
  CASE(folded_div_by_zero),
};

int main(void) {
  for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      printf("%s\t%lld\n", cases[i].name, cases[i].f());
      fflush(stdout);
      _exit(0);
    }
    int status;
    waitpid(pid, &status, 0);
    if (WIFSIGNALED(status)) printf("%s\t%s\n", cases[i].name, strsignal(WTERMSIG(status)));
  }
  return 0;
}
