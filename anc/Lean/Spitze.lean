/-
  Verification of the concrete certificate and of the positive witness.
  This module uses Lean's native_decide. The imported module proves the
  reduction from the ordered-ring window inequalities to the finite check.
-/
import Acht
namespace Eight
open Lean.Grind

def tree : List Row := readTree (include_str "../Pruefung/baum8.txt")

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem certified : (scan 41 [0] tree).isSome = true := by native_decide

theorem noExcess (R : Type) [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] : ¬ Escape R [0] := by
  have h := certified
  cases a : scan 41 [0] tree with
  | none => rw [a] at h; contradiction
  | some b => exact sound a

-- Independent check of the chronological word with integer rates.
def rates : List Nat := [855,285,228,190,30,30,30,30]
def plan : List Nat :=
  "AAABACADABACADABACADABACADABACADABACADABACAHABADACABAGAFEADCBA".toList.map
    (fun c => c.toNat - 'A'.toNat)

def replay : List Nat → List Nat → Option Nat
  | [], _ => none
  | i::tail, last =>
    let h := List.zipWith (· + ·) last rates
    let p := h.foldl max 0
    if i < 8 && h.getD i 0 == p then
      if tail.isEmpty then some p
      else replay tail (h.set i 0)
    else none

theorem exactPeak :
    rates.sum = 1678 ∧ plan.length = 62 ∧
    replay plan (List.replicate 8 0) = some 3420 ∧
    839 * 3420 = 1710 * rates.sum := by decide +kernel

#print axioms sound
#print axioms noExcess
#print axioms exactPeak
end Eight
