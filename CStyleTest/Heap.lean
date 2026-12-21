module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Heap objects: `T *` pointers to one object, heap arrays, `malloc` and `calloc`, `NULL`. -/

typedef int32_t i32;
typedef uint32_t u32;

typedef struct Node {
  i32 value;
  struct Node *next;
} Node;

Node *push(Node *head, i32 v) {
  Node *n = malloc(sizeof(Node));
  n->value = v;
  n->next = head;
  return n;
}

i32 total(const Node *list) {
  i32 sum = 0;
  const Node *p = list;
  while (p != NULL) {
    sum += p->value;
    p = p->next;
  }
  return sum;
}

i32 demo() {
  Node *list = NULL;
  list = push(list, 1);
  list = push(list, 2);
  list = push(list, 3);
  list->next->value = 20;
  return total(list);
}

-- The list is 3, 20, 1.
#guard demo == 24

/-! Heap arrays. -/

u32 squares() {
  u32 *a = malloc(sizeof(u32) * 4);
  for (u32 i = 0; i < 4; i += 1) a[i] = i * i;
  return a[3] + a[1];
}

double average(u32 n) {
  double *xs = calloc(n, sizeof(double));
  for (u32 i = 0; i < n; i += 1) xs[i] = (double)i;
  double s = 0.0;
  for (u32 j = 0; j < n; j += 1) s += xs[j];
  return s / (double)n;
}

#guard squares == 10
#guard average 4 == 1.5

/-! `NULL`: reading through it gives zero, and writing through it does nothing. -/

i32 null_reads() {
  Node *p = NULL;
  p->value = 5;
  if (p) return 100;
  return p->value;
}

#guard null_reads == 0

/-! A pointer parameter used only through `->` takes the object, written back into the caller's
pointer or variable; one compared with `NULL` is a pointer, which a variable's address becomes. -/

void bump(Node *n) {
  n->value += 1;
}

void set_value(Node *n, i32 v) {
  if (n != NULL) n->value = v;
}

i32 passing() {
  Node *p = push(NULL, 41);
  bump(p);
  Node loc = {.value = 1};
  bump(&loc);
  Node *q = push(NULL, 0);
  set_value(q, 7);
  set_value(&loc, 9);
  return p->value + loc.value + q->value;
}

#guard passing == 42 + 9 + 7

/-! A struct pointing to itself through its tag, and one owning a heap array. -/

typedef struct tree_s {
  i32 key;
  struct tree_s *left;
  struct tree_s *right;
} Tree;

i32 three() {
  Tree *t = malloc(sizeof(Tree));
  t->key = 2;
  t->left = calloc(1, sizeof(Tree));
  t->left->key = 1;
  t->right = malloc(sizeof(Tree));
  t->right->key = 3;
  return t->key + t->left->key + t->right->key + (t->left->left == NULL ? 10 : 0);
}

#guard three == 16

typedef struct {
  u32 count;
  double samples[];
} Series;

double series() {
  Series s = {.count = 3};
  s.samples = calloc(s.count, sizeof(double));
  s.samples[1] = 2.5;
  return s.samples[1] + (double)s.count;
}

#guard series == 5.5

/-! What C's pointers do beyond that is rejected. -/

/-- error: there is no `free`: memory is freed when its last reference goes -/
#guard_msgs in
void release(Node *p) {
  free(p);
}

/-- error: `malloc`'s size is `sizeof(T)` or `sizeof(T) * n` -/
#guard_msgs in
void raw() {
  u32 *p = malloc(16);
}

/-! Moves: a pointer assigned, kept by a call or returned is moved, and cannot be used until it is
assigned again. A `const` view copies nothing. -/

Node *keep(Node *n) {
  return n;
}

i32 views() {
  Node *list = push(push(NULL, 1), 2);
  const Node *v = list;
  i32 first = v->value;
  Node *rest = list->next;
  list->next = NULL;
  list = keep(list);
  list->next = rest;
  return first + total(list) + v->value;
}

#guard views == 2 + 3 + 2

/-- error: `a->value` cannot be used here: `a` was moved at line 172. Assign it a new value first, or copy from it into a `const` view instead of moving it -/
#guard_msgs in
i32 copied() {
  Node *a = push(NULL, 1);
  Node *b = a;
  b->value = 5;
  return a->value;
}

/-- error: `a->value` cannot be used here: `a` was moved at line 181. Assign it a new value first, or copy from it into a `const` view instead of moving it -/
#guard_msgs in
i32 kept() {
  Node *a = push(NULL, 1);
  keep(a);
  return a->value;
}

/-- error: `list` cannot be used here: `list->next`, part of it, was moved at line 189. Assign it a new value first, or copy from it into a `const` view instead of moving it -/
#guard_msgs in
i32 partly() {
  Node *list = push(push(NULL, 1), 2);
  Node *rest = list->next;
  return total(list) + rest->value;
}

/-- error: `list->value` cannot be used here: `list` was moved at line 197. Assign it a new value first, or copy from it into a `const` view instead of moving it -/
#guard_msgs in
i32 cursor() {
  Node *list = push(push(NULL, 1), 2);
  Node *p = list;
  while (p != NULL) p = p->next;
  return list->value;
}

/-- error: `v` points to `const` data: it cannot be written through -/
#guard_msgs in
void through_view(const Node *n) {
  const Node *v = n;
  v->value = 1;
}

/-! Recursion: a function calling itself is `partial`. A pointer member passed to a call that
writes through it is written back. -/

i32 sum_rec(const Node *n) {
  if (n == NULL) return 0;
  return n->value + sum_rec(n->next);
}

void bump_all(Node *n) {
  if (n != NULL) {
    n->value += 1;
    bump_all(n->next);
  }
}

Tree *tree_insert(Tree *t, i32 k) {
  if (t == NULL) {
    Tree *n = malloc(sizeof(Tree));
    n->key = k;
    return n;
  }
  if (k < t->key) t->left = tree_insert(t->left, k);
  else t->right = tree_insert(t->right, k);
  return t;
}

i32 tree_sum(const Tree *t) {
  if (t == NULL) return 0;
  return t->key + tree_sum(t->left) + tree_sum(t->right);
}

i32 depth(const Tree *t) {
  if (t == NULL) return 0;
  i32 l = depth(t->left);
  i32 r = depth(t->right);
  return 1 + (l > r ? l : r);
}

u32 fib(u32 n) {
  if (n < 2) return n;
  return fib(n - 1) + fib(n - 2);
}

i32 recursion() {
  Node *list = push(push(push(NULL, 1), 2), 3);
  bump_all(list);
  Tree *t = NULL;
  t = tree_insert(t, 5);
  t = tree_insert(t, 2);
  t = tree_insert(t, 8);
  t = tree_insert(t, 1);
  return sum_rec(list) * 1000 + tree_sum(t) * 10 + depth(t);
}

#guard recursion == 9000 + 160 + 3
#guard fib 20 == 6765

/-! A parameter the function walks is its own, as `reverse` takes its list. Calls that write back
are taken out of the expressions they are in, each with its own result. -/

Node *reverse(Node *list) {
  Node *rev = NULL;
  while (list != NULL) {
    Node *next = list->next;
    list->next = rev;
    rev = list;
    list = next;
  }
  return rev;
}

bool bump_if(Node *n, i32 v) {
  if (n == NULL) return false;
  if (n->value == v) {
    n->value += 10;
    return true;
  }
  return bump_if(n->next, v);
}

i32 rewritten() {
  Node *l = push(push(push(NULL, 1), 2), 3);
  l = reverse(l);
  i32 order = l->value * 100 + l->next->value * 10 + l->next->next->value;
  i32 misses = 0;
  if (!bump_if(l, 2)) misses += 1;
  if (!bump_if(l, 9)) misses += 1;
  return order * 1000 + misses * 100 + total(l) + sum_rec(l) * 0;
}

-- 1, 2, 3 reversed is 1 → 2 → 3 read from the head; 2 becomes 12; total 16.
#guard rewritten == 123 * 1000 + 100 + 16

/-! Heap arrays as results and parameters: a `T *` function returning an array allocation, or a
variable holding one, returns the array; a `T *p` parameter the function subscripts is an array. -/

double *ramp(u32 n) {
  double *xs = calloc(n, sizeof(double));
  for (u32 i = 0; i < n; i += 1) xs[i] = (double)i * 0.5;
  return xs;
}

u32 *zeros(u32 n) {
  return malloc(sizeof(u32) * n);
}

double sum_all(const double *xs, u32 n) {
  double s = 0.0;
  for (u32 i = 0; i < n; i += 1) s += xs[i];
  return s;
}

void scale_all(double *xs, u32 n, double k) {
  for (u32 i = 0; i < n; i += 1) xs[i] *= k;
}

double arrays_out() {
  double *a = ramp(4);
  scale_all(a, 4, 2.0);
  u32 *z = zeros(3);
  double *none = NULL;
  return sum_all(a, 4) + (double)z[2] + (none == NULL ? 100.0 : 0.0);
}

-- 0, 0.5, 1, 1.5 doubled sum to 6.
#guard arrays_out == 106.0

/-! `NULL` from a function returning a heap array is the empty array. -/
double *ramp_or_null(u32 n) {
  if (n == 0) return NULL;
  double *xs = calloc(n, sizeof(double));
  xs[n - 1] = 7.0;
  return xs;
}

u32 nulls() {
  double *a = ramp_or_null(0);
  double *b = ramp_or_null(2);
  return (a == NULL ? 10 : 0) + (b != NULL ? 1 : 0) + (u32)b[1];
}

#guard nulls == 18

/-! An array a function returns from a call, directly or through a variable, is returned too. -/

double *doubled(u32 n) {
  double *xs = ramp(n);
  scale_all(xs, n, 2.0);
  return xs;
}

double *ramp_again(u32 n) {
  return ramp(n);
}

double through_calls() {
  double *a = doubled(4);
  double *b = ramp_again(3);
  return sum_all(a, 4) + sum_all(b, 3);
}

-- 6 and 0 + 0.5 + 1.
#guard through_calls == 7.5

/-! Recursion that provably ends is a `def`, which proofs unfold: down a list or tree, and on a
smaller integer. Recursion Lean cannot prove ends stays `partial`. -/

theorem sum_rec_null : sum_rec CStyle.CPtr.null = 0 := by unfold sum_rec; rfl
theorem tree_sum_null : tree_sum CStyle.CPtr.null = 0 := by unfold tree_sum; rfl
theorem fib_one : fib 1 = 1 := by unfold fib; rfl

-- A value written through a pointer may be a variable called `x`, the name the write binds the
-- old object to: the variable is still the one in scope.
i32 x_member(i32 x) {
  Node *n = malloc(sizeof(Node));
  n->value = x;
  return n->value;
}

u32 x_deref(u32 x) {
  u32 *a = malloc(sizeof(u32));
  *a = x;
  return *a;
}

#guard x_member 5 == 5
#guard x_deref 5 == 5
