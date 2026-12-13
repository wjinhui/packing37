import Packing37.Frontier

namespace Packing37.Search

variable {n : Nat}

/-- `depth` counts advances after the initial marking. -/
def iterate (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (depth : Nat) (initial : Frontier n) : Frontier n :=
  Nat.repeat (advance t letters probes mean) depth initial

@[simp] theorem iterate_zero (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (initial : Frontier n) : iterate t letters probes mean 0 initial = initial := rfl

theorem iterate_succ (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (depth : Nat) (initial : Frontier n) :
    iterate t letters probes mean (depth + 1) initial =
      advance t letters probes mean (iterate t letters probes mean depth initial) := rfl

/-- The periodic search may start at any allowed letter. -/
def startCycle (t : Table n) (letters : Array (Fin n)) (mean : Int) : Frontier n :=
  letters.map fun j => (t.edge.get j).map (· - mean)

/-- The terminal-only coordinate is initialized to zero at the anchor. -/
def startAnchor (t : Table n) (e : Fin n) : Frontier n :=
  #[Vector.ofFn fun a => if a = e then 0 else t.edgeFn e a]

/-- All represented terminal times must exceed the threshold. An empty frontier passes. -/
def terminalAbove (rows : Frontier n) (e : Fin n) (T : Int) : Bool :=
  rows.all fun row => T < row.get e

/-- Check that all periodic prefixes with `depth` steps after the first marking are excluded. -/
def cycleEmpty (t : Table n) (letters probes : Array (Fin n)) (mean : Int) (depth : Nat) : Bool :=
  (iterate t letters probes mean depth (startCycle t letters mean)).isEmpty

/-- Check the time budget for a return to `e` after `depth` ordinary markings. -/
def anchorCheck (t : Table n) (letters probes : Array (Fin n)) (e : Fin n) (depth : Nat)
    (T : Int) : Bool :=
  terminalAbove (iterate t letters probes 0 depth (startAnchor t e)) e T

/-- Check consecutive anchored depths without recomputing their common prefix. -/
def anchorCheckPair (t : Table n) (letters probes : Array (Fin n)) (e : Fin n) (depth : Nat)
    (T U : Int) : Bool :=
  let rows := iterate t letters probes 0 depth (startAnchor t e)
  terminalAbove rows e T && terminalAbove (advance t letters probes 0 rows) e U

theorem anchorCheckPair_eq (t : Table n) (letters probes : Array (Fin n)) (e : Fin n)
    (depth : Nat) (T U : Int) :
    anchorCheckPair t letters probes e depth T U =
      (anchorCheck t letters probes e depth T && anchorCheck t letters probes e (depth + 1) U) :=
  rfl

end Packing37.Search
