import Packing37.GridCore

namespace Packing37.Fixed

/-- Inputs to one periodic-prefix exclusion in `check.cpp`. `depth` counts advances
    after the initial one-letter frontier. -/
structure CycleCase where
  core : Band
  grid : List Band
  price : Nat
  bonus : Nat
  mean : Nat
  minCount : Nat
  freeCount : Nat
  depth : Nat

private def cycleGrid (core : Band) (a upper bonus : Nat) : List Band :=
  let lower := if 0 < bonus then
      subdivisions core (a / 4) ++ subdivisions ⟨one - core.hi, 950000⟩ (a / 3)
    else
      let l := max 500000 core.lo
      (if core.lo < 500000 then subdivisions ⟨core.lo, 500000⟩ (a / 3) else []) ++
        subdivisions ⟨l, 950000⟩ ((3 * (950000 - l) * a + 1999999) / 2000000)
  lower ++ subdivisions ⟨950000, 1080000⟩ (a / 3) ++
    subdivisions ⟨1080000, 1462000⟩ (a / 2) ++ subdivisions ⟨1462000, 1780000⟩ (a / 3) ++
    subdivisions ⟨1780000, splitRadius⟩ (a / 4) ++ upperGrid upper

private def mkCycle (core : Band) (a upper bonus price mean minCount freeCount depth : Nat) :
    CycleCase :=
  ⟨core, cycleGrid core a upper bonus, price, bonus, mean, minCount, freeCount, depth⟩

def cycle0 : CycleCase := mkCycle ⟨300000, cap⟩ 18 19 0 18800 18940 20 19 39
def cycle1 : CycleCase := mkCycle ⟨200000, 300000⟩ 18 19 10000 17800 19390 20 19 68
def cycle2 : CycleCase := mkCycle ⟨150000, 200000⟩ 18 19 10000 17800 19390 20 19 102
def cycle3 : CycleCase := mkCycle ⟨850000, cap⟩ 27 31 0 16950 19570 21 18 116

def cycleCases : List CycleCase := [cycle0, cycle1, cycle2, cycle3]

def CycleCase.outerLo (c : CycleCase) : Nat := if 0 < c.bonus then one - c.core.hi else c.core.lo

def CycleCase.check (c : CycleCase) : Bool :=
  valid [c.core] && valid c.grid && covers c.grid c.core.lo c.core.hi &&
    covers c.grid c.outerLo cap && (c.price < c.mean) && (c.freeCount ≤ c.minCount) &&
    (turn + c.bonus + (c.minCount - c.freeCount) * c.price ≤ c.minCount * c.mean)

/-- The grid for excluding thirteen or more points in `[high, cap]`. -/
def upperAnnulusGrid : List Band := subdivisions ⟨high, splitRadius⟩ 5 ++ upperGrid 28

def upperAnnulusPrice : Nat := 22300

/-- An anchor band, with the grid of ordinary letters and the seam widths supported on
    indices `[first, last)`. `cuts` lists the consecutive endpoints of the allowed offsets. -/
structure AnchorCase where
  anchor : Band
  grid : List Band
  price : Nat
  cuts : List Nat
  inner : Bool
  first : Nat
  last : Nat

private def mkAnchor (anchor : Band) (price a upper : Nat) (inner : Bool) (cuts : List Nat) : AnchorCase :=
  let lower := subdivisions ⟨850000, 950000⟩ ((3 * a + 19) / 20) ++
    subdivisions ⟨950000, 1080000⟩ (a / 3) ++ subdivisions ⟨1080000, low⟩ (a / 6)
  let middle := subdivisions ⟨anchor.lo, high⟩ (((high - anchor.lo) * a * 14 + 9999999) / 10000000) ++
    subdivisions ⟨high, splitRadius⟩ (a / 4)
  let top := upperGrid upper
  let n := lower.length + middle.length
  ⟨anchor, lower ++ middle ++ top, price, cuts, inner,
    if inner then 0 else n, if inner then lower.length else n + top.length⟩

private def anchorStart (i : Nat) : Nat := low + min i 19 * 24000 + (i - 19) * 20000

private def anchorAt (i : Nat) : AnchorCase :=
  let l := anchorStart i
  let b : Band := ⟨l, min high (anchorStart (i + 1))⟩
  if l = 1368000 then mkAnchor b 17600 24 27 false [0, 5500, 10500]
  else if l < 1600000 then mkAnchor b 18400 21 23 false [0, 5500, 10500]
  else mkAnchor b 19300 24 26 true [0, 4000, 8000, 12000, 17000, 24000, 34000]

def anchorCases : List AnchorCase := (List.range 29).map anchorAt

def AnchorCase.offsets (a : AnchorCase) : List (Nat × Nat) := a.cuts.zip a.cuts.tail

def AnchorCase.maxOffset (a : AnchorCase) : Nat := a.cuts.getLastD 0

def AnchorCase.offsetBands (a : AnchorCase) : List Band :=
  a.offsets.map fun o => ⟨o.1, o.2⟩

def AnchorCase.check (a : AnchorCase) : Bool :=
  valid [a.anchor] && valid a.grid && covers a.grid 850000 low && covers a.grid a.anchor.lo cap &&
    (a.first < a.last) && (a.last ≤ a.grid.length) &&
    a.offsets.all (fun o => o.1 ≤ o.2) && covers a.offsetBands 0 a.maxOffset

end Packing37.Fixed
