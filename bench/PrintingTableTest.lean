module

public import bench.PrintingTable
meta import bench.PrintingTable

/-! The outcomes `bench/printing.md`'s table fails on, and how it quotes a refusal. -/

def refused : String :=
  "{\"printed\":false,\"refusal\":{\"function\":\"run\",\"construct\":\"double\",\
    \"reason\":\"floating-point types are not supported\"}}"

def printed : String := "{\"printed\":true,\"functions\":[],\"externs\":[],\"guards\":[]}"

def guarded : String :=
  "{\"printed\":true,\"functions\":[],\"externs\":[],\"guards\":[{\"function\":\"run\",\
    \"construct\":\"a [ i ]\",\"kind\":\"index\",\"needs\":\"i < 8u\"}]}"

def kernel (name info : String) : Kernel :=
  match parseKernel name #["//@ n = 1", "uint64_t run(uint64_t n) {", "}"] info with
  | .ok k => k
  | .error e => panic! e

#guard (kernel "k" refused).lines == 2
#guard (kernel "k" printed).guards == 0
#guard (kernel "k" guarded).guards == 1
#guard (kernel "k" refused).refusal ==
  some ("`run`: `double`: floating-point types are not supported", "floating-point types are not supported")
-- A refusal of the whole file names no function or construct.
#guard (kernel "k" "{\"printed\":false,\"refusal\":{\"function\":null,\"construct\":null,\"reason\":\"r\"}}").refusal ==
  some ("r", "r")

#guard (problems #[kernel "a" printed, kernel "b" refused] ["a"]).isEmpty
-- A kernel that prints with no difftest.
#guard (problems #[kernel "a" printed] []).size == 1
-- A kernel with a difftest that does not print.
#guard (problems #[kernel "b" refused] ["b"]).size == 1
-- A difftest of no kernel.
#guard (problems #[] ["c"]).size == 1
-- Not JSON from `c_source_info%`.
#guard (parseKernel "k" #[] "#error \"cannot print\"").toOption.isNone
