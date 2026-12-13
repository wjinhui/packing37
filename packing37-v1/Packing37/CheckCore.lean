import Packing37.CaseData
import Packing37.GridTableCore
import Packing37.SearchCore

namespace Packing37.Fixed

def bandsOf (bs : List Band) : Vector Band bs.length := ⟨bs.toArray, by simp⟩

/-- Coordinate probes affect speed only; they cannot replace a dominance check. -/
def probes (bands : Vector Band n) (letters : Array (Fin n)) : Array (Fin n) :=
  #[0, 1000000, splitRadius, 1500000, cap, 1200000, 1720000, 850000].filterMap fun r =>
    (letters.find? (fun i => r < (bands.get i).hi)).or letters.back?

def CycleCase.tests (c : CycleCase) : Bool :=
  let bands := bandsOf c.grid
  let t := gridTable bands c.price c.bonus
  let letters := Array.finRange c.grid.length
  Search.cycleEmpty t letters (probes bands letters) c.mean c.depth

def AnchorCase.bands (a : AnchorCase) : Vector Band (a.grid.length + 1) := (bandsOf a.grid).push a.anchor

def AnchorCase.endpoint (a : AnchorCase) : Fin (a.grid.length + 1) := Fin.last a.grid.length

def AnchorCase.letters (a : AnchorCase) : Array (Fin (a.grid.length + 1)) :=
  (Array.finRange a.grid.length).map Fin.castSucc

def AnchorCase.active (a : AnchorCase) (i : Fin (a.grid.length + 1)) : Bool :=
  a.first ≤ i.val && i.val < a.last

def AnchorCase.widths (a : AnchorCase) : Vector Int (a.grid.length + 1) :=
  seamWidths a.bands a.first a.last a.inner

def AnchorCase.baseTable (a : AnchorCase) : Table (a.grid.length + 1) := gridTable a.bands a.price 0

def AnchorCase.table (a : AnchorCase) (o : Nat × Nat) : Table (a.grid.length + 1) :=
  seamTable a.baseTable a.endpoint a.active a.widths o.1 o.2

def AnchorCase.tests (a : AnchorCase) : Bool :=
  let bands := a.bands
  let e := a.endpoint
  let letters := a.letters
  let ps := probes bands letters
  let base := a.baseTable
  let u := a.widths
  widthsOK bands a.active u a.maxOffset &&
    a.offsets.all fun o =>
      let t := seamTable base e a.active u o.1 o.2
      Search.anchorCheckPair t letters ps e 18 (turn + a.price) (turn + 2 * a.price)

def upperAnnulusTests : Bool :=
  let bands := bandsOf upperAnnulusGrid
  let t := gridTable bands upperAnnulusPrice 0
  let is := Array.finRange upperAnnulusGrid.length
  is.all (fun i => is.all fun j => 29409 ≤ t.edgeFn i j)

/-- Closed computations required by the lower bound; their soundness does not rely on native evaluation. -/
structure ChecksValid : Prop where
  cycles : ∀ c ∈ cycleCases, c.tests = true
  anchors : ∀ a ∈ anchorCases, a.tests = true
  upperAnnulus : upperAnnulusTests = true
  chargedAnnulus : 20000 ≤ gapBand ⟨splitRadius, cap⟩ ⟨splitRadius, cap⟩

end Packing37.Fixed
