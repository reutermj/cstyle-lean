module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Out-parameters: a `T **p` parameter refers to the caller's `T *`. The function reads it as
`*p`, assigns it with `*p = ...` and writes through it with `(*p)->m = ...`; the call `f(&q)`
writes the pointer back into `q`. -/

typedef int32_t i32;
typedef uint32_t u32;

typedef struct Node {
  i32 value;
  struct Node *next;
} Node;

typedef struct Core {
  u32 id;
  struct Core *peer;
} Core;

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

/-! A result returned through an out-parameter, as C APIs return the objects they make. -/

i32 claim_core(u32 id, Core **out) {
  if (id > 3) return -1;
  Core *c = malloc(sizeof(Core));
  c->id = id;
  *out = c;
  return 0;
}

u32 claimed() {
  Core *c = NULL;
  i32 status = claim_core(2, &c);
  if (status != 0 || c == NULL) return 0;
  return c->id + 10;
}

#guard claimed == 12

u32 refused() {
  Core *c = NULL;
  i32 status = claim_core(9, &c);
  return (c == NULL ? 1 : 0) + (status == -1 ? 10 : 0);
}

#guard refused == 11

-- An out-parameter passed on to another call is passed as the caller's pointer.
i32 claim_pair(Core **a, Core **b) {
  i32 status = claim_core(1, a);
  if (status != 0) return status;
  return claim_core(2, b);
}

u32 pair() {
  Core *a = NULL;
  Core *b = NULL;
  claim_pair(&a, &b);
  return a->id * 10 + b->id;
}

#guard pair == 12

/-! `*p` tested against `NULL`, assigned, and written through. -/

void ensure(Node **slot, i32 v) {
  if (*slot == NULL) *slot = push(NULL, v);
  else (*slot)->value += v;
}

-- The classic insertion through a link: `link` is the caller's pointer, then the `next` of each
-- node in turn.
void append(Node **link, i32 v) {
  if (*link == NULL) {
    Node *n = malloc(sizeof(Node));
    n->value = v;
    *link = n;
  } else {
    append(&(*link)->next, v);
  }
}

i32 links() {
  Node *list = NULL;
  ensure(&list, 1);
  ensure(&list, 2);
  append(&list, 10);
  append(&list, 20);
  ensure(&list->next->next, 100);
  return total(list) + list->next->next->value * 1000;
}

-- The list is 3, 10, 120.
#guard links == 133 + 120000

/-! `const`: `const T **p` points the caller's view at `const` data; `T *const *p` cannot be
assigned, but what it points to can be written. -/

void first_view(const Node *list, const Node **out) {
  *out = list;
}

void bump(Node *const *p) {
  (*p)->value += 1;
}

i32 consts() {
  Node *list = push(push(NULL, 1), 2);
  bump(&list);
  const Node *v = NULL;
  first_view(list, &v);
  return v->value * 10 + total(list);
}

#guard consts == 30 + 4

-- What `claim_core` hands back is the core it made.
theorem claim_core_id (c : Core.«*») : (CStyle.CPtr.get (claim_core 2 c).2).id = 2 := by
  unfold claim_core; rfl

/-! Handles: an out-parameter of a handle type, as C APIs hand out the objects they keep. A handle
is copied, never moved, so `*out` may be copied out. -/

typedef struct nh_core nh_core;

typedef struct {
  bool claimed[4];
  u32 num_cores;
} device;

i32 nh_claim_core(device *dev, nh_core **out) {
  for (u32 i = 0; i < dev->num_cores; i += 1) {
    if (!dev->claimed[i]) {
      dev->claimed[i] = true;
      *out = (nh_core *)(uintptr_t)(i + 1);
      return 0;
    }
  }
  *out = NULL;
  return -1;
}

i32 peek(nh_core **out) {
  nh_core *c = *out;
  if (c == NULL) return -1;
  return (i32)(uintptr_t)c;
}

void swap(nh_core **a, nh_core **b) {
  nh_core *t = *a;
  *a = *b;
  *b = t;
}

-- Copied out, then handed back unchanged.
nh_core *kept(nh_core **out) {
  nh_core *c = *out;
  return c;
}

u32 handles() {
  device d = {.num_cores = 2};
  nh_core *a = NULL;
  nh_core *b = NULL;
  nh_core *c = (nh_core *)(uintptr_t)7;
  i32 s1 = nh_claim_core(&d, &a);
  i32 s2 = nh_claim_core(&d, &b);
  i32 s3 = nh_claim_core(&d, &c);
  swap(&a, &b);
  nh_core *k = kept(&a);
  u32 r = (u32)(uintptr_t)a * 100 + (u32)(uintptr_t)b * 10 + (c == NULL ? 1 : 0);
  if (s1 == 0 && s2 == 0 && s3 == -1) r += 1000;
  if (k == a) r += 100000;
  return r + (u32)peek(&a) * 10000;
}

-- After the swap `a` is core 2 and `b` core 1; the third claim fails and sets `c` to `NULL`.
#guard handles == 100000 + 20000 + 1000 + 200 + 10 + 1

/-! What a pointer to a pointer does beyond that is rejected. -/

/-- error: `out` refers to the caller's pointer, which is never `NULL` and cannot be kept: use `*out`, or pass `out` on to a call -/
#guard_msgs in
i32 checked(Core **out) {
  if (out == NULL) return -1;
  return claim_core(1, out);
}

/-- error: `*out` is moved here, but `*out` is the caller's pointer, handed back when the function returns. Assign it a new value first, or copy from it into a `const` view instead of moving it -/
#guard_msgs in
i32 taken(Node **out) {
  Node *n = *out;
  return n->value;
}

/-- error: Part of `*out` is moved here, but `*out` is the caller's pointer, handed back when the function returns. Assign it a new value first, or copy from it into a `const` view instead of moving it -/
#guard_msgs in
i32 split(Node **out) {
  Node *rest = (*out)->next;
  return rest->value;
}

/-- error: `*p` is `const`: it cannot be assigned -/
#guard_msgs in
void reseat(Node *const *p) {
  *p = NULL;
}

/-- error: `out` points to `const` data: it cannot be written through -/
#guard_msgs in
void poke(const Node **out) {
  (*out)->value = 1;
}

/-- error: a pointer to a pointer is supported only as a parameter -/
#guard_msgs in
void declared() {
  Node **pp;
}

/-- error: a pointer to a pointer is supported only as a parameter -/
#guard_msgs in
typedef struct {
  Node **slot;
} Holder;

/-- error: a pointer to a pointer is supported only as a parameter -/
#guard_msgs in
Node **find(Node *list);

/-- error: a parameter points to at most a pointer: `T **p` -/
#guard_msgs in
void deep(Node ***p) {
}
