/-
  One override on the same nine-clock instance. Starting immediately
  after tick 956 all decisions again use the original greedy rule.
-/
import Wiederkehr
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
namespace Recurring

def target : State := some [1577,2104,2105,2415,1053,1456,0,78,418]
def forced : State :=
  match advance init 955 with
  | none => none
  | some h => some ((grow h).set 0 0)

def bounded (s : State) : Nat → Bool
  | 0 => true
  | n+1 => (s.isSome && decide (reading s ≤ 4734)) && bounded (step s) n

theorem bounded_spec (s : State) (n : Nat) (ok : bounded s n = true)
    (i : Nat) (h : i < n) :
    (advance s i).isSome = true ∧ reading (advance s i) ≤ 4734 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [show i+1=1+i by omega,add]
      exact ih (step s) ok.2 i (by omega)

theorem checks :
    bounded init 956 = true ∧ reading (advance init 491) = 4734 ∧
    (advance init 955).map grow = some [3154,2630,2947,3105,3159,56,150,780,286] ∧
    bounded forced 418 = true ∧ advance forced 106 = target ∧
    advance target 312 = target := by decide +kernel

def controlled (i : Nat) : State :=
  if i < 956 then advance init i else advance forced (i-956)

theorem below (n : Nat) : (advance forced n).isSome = true ∧
    reading (advance forced n) ≤ 4734 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<418
    · exact bounded_spec forced 418 checks.2.2.2.1 _ h
    · have eq : advance forced n = advance forced (n-312) := by
        have hx := checks.2.2.2.2
        calc
          _ = advance forced (106+312+(n-418)) := by congr 1; omega
          _ = advance target (n-418) := by
              rw [add forced (106+312),add forced 106 312,hx.1,hx.2]
          _ = advance forced (n-312) := by
              rw [show n-312=106+(n-418) by omega,add forced 106,hx.1]
      rw [eq]
      exact ih (n-312) (by omega)

theorem neverAgain (i : Nat) :
    (controlled i).isSome = true ∧ reading (controlled i) ≤ 4734 := by
  unfold controlled
  split
  next h => exact bounded_spec init 956 checks.1 _ h
  next _ => exact below _

theorem exactCap : reading (controlled 491) = 4734 := by
  rw [controlled,if_pos (show 491<956 by decide)]
  exact checks.2.1

#print axioms neverAgain
#print axioms exactCap
end Recurring
