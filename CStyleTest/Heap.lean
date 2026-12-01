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

/-! `free` returns a block for `malloc` to reuse, zeroed. -/

heap bool reuses() {
  u32 *a = malloc(sizeof(u32) * 4);
  a[1] = 9;
  free(a);
  u32 *b = malloc(sizeof(u32) * 2);
  return a == b && b[1] == 0;
}

heap u32 churn() {
  u32 sum = 0;
  for (u32 i = 0; i < 100; i++) {
    u32 *p = malloc(sizeof(u32) * 16);
    p[15] = i;
    sum += p[15];
    free(p);
  }
  return sum;
}

-- Freed neighbours merge, so a block as large as both fits where they were.
heap bool merges() {
  u32 *a = malloc(16);
  u32 *b = malloc(16);
  u32 *c = malloc(16);
  free(a);
  free(b);
  u32 *d = malloc(40);
  free(c);
  free(NULL);
  return a == d;
}

#guard Mem.run reuses
#guard Mem.run churn == 4950
#guard Mem.run merges
-- 100 rounds of `malloc` and `free` use one block.
#guard ((churn.run Mem.empty).2.bytes.size) ≤ 8 + 8 + 64

/-! String literals in `heap` functions: a pointer into memory where a pointer is expected, with
static storage, or an array. -/

heap size_t ptr_len(char *s) {
  size_t n = 0;
  while (s[n] != 0) n++;
  return n;
}

heap size_t literals() {
  char *a = "hello";
  char *b = "hello";
  char arr[] = "hey";
  size_t same = a == b ? 100 : 0;
  size_t n = ptr_len(a);
  size_t m = ptr_len("hi");
  return same + n + m + strlen(arr);
}

heap int8_t literal_byte() {
  char *s = "abc";
  free(s);
  char *t = malloc(4);
  return s[1] + t[0];
}

#guard Mem.run literals == 100 + 5 + 2 + 3
-- A literal is not freed, so its bytes survive a later `malloc`.
#guard Mem.run literal_byte == 98
