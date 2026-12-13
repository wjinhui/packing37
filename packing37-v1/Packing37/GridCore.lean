module

public import Packing37.GapCore

@[expose] public section

namespace Packing37.Fixed

/-- Instrument cost for a sub-band whose left endpoint is `x`. -/
def baseFee (x price : Nat) : Nat :=
  if x < splitRadius then 0 else price * min 10000 (gapPoint wall x - 10000) / 10000

/-- `count` equal subdivisions (up to rounding to one radius unit). -/
def splitAt (b : Band) (count i : Nat) : Nat := b.lo + (b.hi - b.lo) * i / count

def subdivisions (b : Band) (count : Nat) : List Band :=
  (List.range count).map fun i => ⟨splitAt b count i, splitAt b count (i + 1)⟩

def upperGrid (count : Nat) : List Band :=
  let atIndex := fun i => splitRadius + (cap - splitRadius) * i * (4 * i + count) / (5 * count * count)
  (List.range count).map fun i => ⟨atIndex i, atIndex (i + 1)⟩

/-- The rightmost endpoint reached by sweeping a list of intervals from `lo`. -/
def reach : List Band → Nat → Nat
  | [], lo => lo
  | b :: bs, lo => reach bs (if b.lo ≤ lo then max b.hi lo else lo)

def covers (bs : List Band) (lo hi : Nat) : Bool :=
  bs.any (fun b => b.lo ≤ lo && lo ≤ b.hi) && hi ≤ reach bs lo

def valid (bs : List Band) : Bool := bs.all fun b => 0 < b.lo && b.lo ≤ b.hi

/-- Refine the intervals on which the angular charge varies. -/
def pieces (b : Band) : List Band := subdivisions b (if splitRadius < b.hi then 32 else 1)

def pieceFee (a : Band) (price bonus : Nat) : Nat :=
  baseFee a.lo price + if a.hi ≤ 300000 then bonus else 0

def bandCost (a : Band) (price bonus : Nat) : Nat :=
  (pieces a).foldl (fun m b => min m (pieceFee b price bonus)) (price + bonus)

def weightedGap (a b : Band) (price bonus : Nat) : Nat :=
  gapBand a b + (pieceFee a price bonus + pieceFee b price bonus) / 2

def bandEdge (a b : Band) (price bonus : Nat) : Nat :=
  (pieces a).foldl (fun m u =>
    (pieces b).foldl (fun m v => min m (weightedGap u v price bonus)) m) (2 * turn)

end Packing37.Fixed
