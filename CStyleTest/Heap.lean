module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! `heap` functions: real pointers into memory, `malloc`, pointer arithmetic. -/

typedef int32_t i32;
typedef uint32_t u32;

typedef struct Node {
  i32 value;
  struct Node *next;
} Node;

heap Node *push(Node *head, i32 v) {
  Node *n = malloc(sizeof(Node));
  n->value = v;
  n->next = head;
  return n;
}

heap i32 total(Node *list) {
  i32 sum = 0;
  Node *p = list;
  while (p != NULL) {
    sum += p->value;
    p = p->next;
  }
  return sum;
}

heap i32 demo() {
  Node *list = NULL;
  list = push(list, 1);
  list = push(list, 2);
  list = push(list, 3);
  list->next->value = 20;
  return total(list);
}

heap u32 arr() {
  u32 *a = malloc(sizeof(u32) * 4);
  for (u32 i = 0; i < 4; i++) a[i] = i * i;
  *a = 7;
  u32 *b = a + 2;
  return *b + a[3] + *a;
}

open CStyle

-- `demo` runs on empty memory: the list is 3, 20, 1.
#guard Mem.run demo == 24
#guard Mem.run arr == 20

/-- What is stored through a pointer is loaded back. -/
theorem load_store (m : Mem) (p : Ptr `u32) (v : u32) (h : 8 * p.addr.toNat + 32 ≤ 8 * m.bytes.size) :
    (m.store p v).load p = v :=
  Mem.read_write m _ v h
