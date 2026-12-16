module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Handles: a pointer to an incomplete struct is an identity, with `NULL` as 0. A model of a
library mints them and keeps what each stands for; callers copy, compare and pass them back. -/

typedef struct nh_core nh_core;
struct nh_device;
typedef struct nh_queue_s nh_queue;

typedef struct {
  bool claimed;
  uint32_t uses;
} core_state;

typedef struct {
  core_state cores[4];
  uint32_t num_cores;
} host;

-- The handle of core `i`: its index plus one, since 0 is `NULL`.
nh_core *core_handle(uint32_t i) {
  return (nh_core *)(uintptr_t)(i + 1);
}

-- The core `c` stands for, or -1 if it stands for none.
int32_t core_index(const host *h, nh_core *c) {
  uintptr_t id = (uintptr_t)c;
  if (id == 0 || id > (uintptr_t)h->num_cores) return -1;
  return (int32_t)(id - 1);
}

nh_core *claim(host *h) {
  for (uint32_t i = 0; i < h->num_cores; i += 1) {
    if (!h->cores[i].claimed) {
      h->cores[i].claimed = true;
      return core_handle(i);
    }
  }
  return NULL;
}

bool release(host *h, nh_core *c) {
  int32_t i = core_index(h, c);
  if (i < 0) return false;
  h->cores[i].claimed = false;
  return true;
}

-- `c`, passed on to a call, is not handed back: nothing can be written through a handle.
#guard release.cRefs == "0"
example : host → nh_core.«*» → Bool × host := release

void use(host *h, nh_core *c) {
  int32_t i = core_index(h, c);
  if (i >= 0) h->cores[i].uses += 1;
}

bool same(nh_core *a, nh_core *b) {
  return a == b;
}

uint32_t demo(void) {
  host h = {.num_cores = 3};
  nh_core *a = claim(&h);
  nh_core *b = claim(&h);
  -- A handle is copied, not moved: `a` stays usable.
  nh_core *c = a;
  uint32_t r = 0;
  if (a != b) r += 1;
  if (same(c, a)) r += 10;
  if (release(&h, a)) r += 100;
  nh_core *d = claim(&h);
  if (d == c) r += 1000;
  if (b != NULL && b) r += 10000;
  use(&h, a);
  use(&h, c);
  use(&h, NULL);
  return r + 100000 * h.cores[0].uses;
}

#guard demo == 211111

uint32_t exhaust(void) {
  host h = {.num_cores = 2};
  nh_core *a = claim(&h);
  nh_core *b = claim(&h);
  nh_core *c = claim(&h);
  if (c == NULL && !c) return (uint32_t)(uintptr_t)a + (uint32_t)(uintptr_t)b;
  return 0;
}

#guard exhaust == 3

bool is_set(const nh_core *c) {
  return c != NULL;
}

uint32_t reassigned(void) {
  nh_core *x = NULL;
  nh_core *y = x;
  x = core_handle(2);
  if (is_set(y) || !is_set(x)) return 0;
  y = x;
  return (uint32_t)(uintptr_t)x + (uint32_t)(uintptr_t)y;
}

#guard reassigned == 6

/-! Handles held in structs and arrays, and an incomplete struct spelled through its tag. -/

typedef struct {
  nh_core *core;
  uint32_t ticket;
} lease;

lease take(host *h, uint32_t ticket) {
  nh_core *c = claim(h);
  lease l = {.core = c, .ticket = ticket};
  return l;
}

uint32_t score(lease l) {
  return (uint32_t)(uintptr_t)l.core * 10 + l.ticket;
}

uint32_t leases(void) {
  host h = {.num_cores = 4};
  nh_core *held[3];
  for (uint32_t i = 0; i < 3; i += 1) held[i] = claim(&h);
  lease l = take(&h, 7);
  if (held[0] == held[1] || held[2] == NULL) return 0;
  return score(l);
}

#guard leases == 47

uintptr_t device_id(struct nh_device *d) {
  return (uintptr_t)d;
}

nh_queue *queue_of(struct nh_device *d) {
  if (d == NULL) return NULL;
  return (nh_queue *)((uintptr_t)d * 2);
}

#guard device_id ⟨5⟩ == 5
#guard (queue_of ⟨5⟩).id == 10
#guard (queue_of ⟨0⟩).id == 0

/-! What a model proves about its handles: `==` is the handles' equality, and a handle minted from
an identity gives it back. -/

theorem same_iff (a b : nh_core.«*») : same a b = true ↔ a = b := by
  simp [same]

theorem core_handle_id (i : uint32_t) : (core_handle i).id = (i + 1).toUInt64 := rfl


/-! A handle has no object behind it. -/

/-- error: `c` is a pointer to an incomplete struct, a handle: it cannot be dereferenced or subscripted -/
#guard_msgs in
uint32_t peek(nh_core *c) {
  return c->uses;
}

/-- error: `nh_core` is an incomplete struct, which has no values: only a pointer to it, a handle, can be declared -/
#guard_msgs in
uint32_t whole(void) {
  nh_core v;
  return 0;
}

-- A parameter keeps `make` a function: as a constant, its value (`sorry`, after the error) would
-- be computed when a program that imports this module starts.
/-- error: `nh_core` is an incomplete struct, which has no values: only a pointer to it, a handle, can be declared -/
#guard_msgs in
void make(uint32_t n) {
  nh_core *c = malloc(n * sizeof(nh_core));
}

/-! An incomplete struct stays incomplete. -/

/-- error: `nh_device` was declared incomplete, so pointers to it are handles: it cannot be given members -/
#guard_msgs in
struct nh_device {
  uint32_t fd;
};
