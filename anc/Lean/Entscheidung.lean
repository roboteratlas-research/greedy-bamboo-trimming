/-
  Verification of the concrete certificate and of the positive witness.
  This module uses Lean's native_decide. The imported module proves the
  reduction from the ordered-ring window inequalities to the finite check.
-/
import Bambus
namespace Bamboo
open Lean.Grind

def tree : List Row := readTree (include_str "../Pruefung/baum7.txt")

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem certified : (scan 33 [0] tree).isSome = true := by native_decide

theorem noSeven (R : Type) [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] : ¬ Escape R [0] := by
  have h := certified
  cases a : scan 33 [0] tree with
  | none => rw [a] at h; contradiction
  | some b => exact sound a

-- Direct integer simulation of the eight explicitly specified rates.
def rates : List Nat := [11685,3187,2656,2274,1925,797,422,423]
def peak (h : List Nat) := h.foldl max 0

def run : Nat → List Nat → Option (List Nat)
  | 0, last => some last
  | n+1, last =>
    let h := List.zipWith (· + ·) last rates
    let p := peak h
    if h.count p == 1 then
      if n == 0 then some h
      else run n (h.map (fun x => if x == p then 0 else x))
    else none

theorem strictEight :
    rates.sum = 23369 ∧
    run 59 (List.replicate 8 0) = some [46740,3187,5312,6822,9625,4782,3376,4230] ∧
    2 * rates.sum < 46740 := by decide +kernel

#print axioms sound
#print axioms noSeven
#print axioms strictEight
end Bamboo
