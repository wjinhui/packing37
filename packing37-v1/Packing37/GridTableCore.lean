import Packing37.GridCore
import Packing37.FrontierStep

namespace Packing37.Fixed

/-- Only half the grid is computed, since the unmodified edges are symmetric. -/
def gridTable (bands : Vector Band n) (price bonus : Nat) : Table n :=
  let upper := Vector.ofFn fun i : Fin n => Vector.ofFn fun j : Fin n =>
    if i ≤ j then (bandEdge (bands.get i) (bands.get j) price bonus : Int) else 0
  ⟨Vector.ofFn fun i => bandCost (bands.get i) price bonus,
   Vector.ofFn fun i => Vector.ofFn fun j => if i ≤ j then (upper.get i).get j else (upper.get j).get i⟩

/-- The two directed edges adjacent to the anchor can carry different seam bounds. -/
def seamTable (t : Table n) (endLetter : Fin n) (active : Fin n → Bool)
    (width : Vector Int n) (lo hi : Int) : Table n :=
  ⟨t.cost, Vector.ofFn fun i => Vector.ofFn fun j =>
    if i = endLetter ∧ j ≠ endLetter ∧ active j = true then
      max (t.edgeFn i j) (width.get j + t.cost.get j / 2 + lo)
    else if j = endLetter ∧ i ≠ endLetter ∧ active i = true then
      max (t.edgeFn i j) (width.get i + t.cost.get i / 2 - hi)
    else t.edgeFn i j⟩

/-- Copy the seam-width heuristic; correctness is checked separately. -/
def seamWidths (bands : Vector Band n) (first last : Nat) (inner : Bool) : Vector Int n :=
  ((Array.finRange n).foldl (fun u i =>
    if first ≤ i.val && i.val < last then
      let b := bands.get i
      let init : Int := if inner then min 34000 (min (62600 - 33 * (b.hi : Int) / 1000)
        (74000 - 45 * (b.hi : Int) / 1000)) else 10500
      let lim := min init ((gapBand b b : Int) / 2)
      let w := (Array.finRange n).foldl (fun w j =>
        if first ≤ j.val && j.val < i.val then
          min w ((gapBand b (bands.get j) : Int) - u.get j)
        else w) lim
      u.set i w
    else u) (Vector.replicate n 0))

def widthsOK (bands : Vector Band n) (active : Fin n → Bool) (u : Vector Int n) (cap : Nat) : Bool :=
  let coords := Array.finRange n
  coords.all (fun i => !active i || (0 ≤ u.get i && u.get i ≤ (cap : Int))) &&
  coords.all (fun i => coords.all fun j => !active i || !active j ||
    u.get i + u.get j ≤ (gapBand (bands.get i) (bands.get j) : Int))

end Packing37.Fixed
