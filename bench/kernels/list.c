//@ n=20000
//@ desc=singly linked list: build 1000 nodes, reverse in place, sum
typedef struct Node {
  uint64_t value;
  struct Node *next;
} Node;

static Node *push(Node *head, uint64_t v) {
  Node *n = malloc(sizeof(Node));
  n->value = v;
  n->next = head;
  return n;
}

static Node *reverse(Node *list) {
  Node *rev = NULL;
  while (list != NULL) {
    Node *next = list->next;
    list->next = rev;
    rev = list;
    list = next;
  }
  return rev;
}

static uint64_t sum(const Node *list) {
  uint64_t s = 0;
  const Node *p = list;
  while (p != NULL) {
    s += p->value * 3 + 1;
    p = p->next;
  }
  return s;
}

static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    Node *list = NULL;
    for (uint64_t i = 0; i < 1000; i += 1) {
      list = push(list, i ^ r);
    }
    list = reverse(list);
    acc += sum(list) + list->value;
  }
  return acc;
}
