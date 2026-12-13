module

public import Lean

@[expose] public section

namespace Packing37.Fixed

/-- Trigonometric enclosures are rounded on this scale. -/
def scale : Int := 1000000000000000

def piUp : Int := 3141592653589794

def divisor : Int := 180000 * 4096

def ceilDiv (a b : Int) : Int := (a + b - 1) / b

/-- One directed-rounding doubling step; if the lower bound crosses zero,
return the unconditional lower bound rather than squaring a negative bound. -/
def double (y : Int) : Int :=
  if y < 0 then -scale else (2 * y * y) / scale - scale

def doubleN : Nat → Int → Int
  | 0, y => y
  | n + 1, y => doubleN n (double y)

/-- Parameter is a nonnegative angle in millidegrees. -/
def cosFloor (d : Nat) : Int :=
  let x := ceilDiv ((d : Int) * piUp) divisor
  doubleN 12 (scale - ceilDiv (x * x) (2 * scale))

def cosTable : Vector Int 180001 := Vector.ofFn (fun d => cosFloor d.val)

def cosAt (d : Nat) : Int := if h : d < 180001 then cosTable[d] else -scale

def one : Nat := 1000000
def wall : Nat := 2879390
def cap : Nat := 2532100
def splitRadius : Nat := 1969620
def low : Nat := 1152000
def high : Nat := 1800000
def turn : Nat := 360000

def sq (x : Int) : Int := x * x

structure Band where
  lo : Nat
  hi : Nat
  deriving BEq, Repr

/-- Keep a certified lower endpoint. The search need not find the largest possible bound. -/
def bisect (ok : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
      let mid := (lo + hi) / 2
      if ok mid then bisect ok fuel mid hi else bisect ok fuel lo mid

def gapPoint (x y : Nat) : Nat :=
  if x + y < one then turn
  else if x ≥ y + one || y ≥ x + one then 0
  else
    let a := (sq x + sq y - sq one) * scale
    let b := 2 * (x : Int) * y
    bisect (fun d => a ≤ b * cosAt d) 18 0 180001

def gapBand (x y : Band) : Nat :=
  min (min (gapPoint x.lo y.lo) (gapPoint x.lo y.hi))
      (min (gapPoint x.hi y.lo) (gapPoint x.hi y.hi))

end Packing37.Fixed
