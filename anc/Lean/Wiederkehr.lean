/-
  A fixed nine-bamboo example forcing infinitely many peaks above 2.
  No imports beyond Lean's Init. Every replay is evaluated by the
  kernel. The periodicity argument quantifies over all times.
-/
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3800000
namespace Recurring

def rates : List Nat := [1577,526,421,345,117,56,50,39,22]
abbrev State := Option (List Nat)
def init : State := some (List.replicate 9 0)
def closed : State := some [1577,1052,1684,2070,1170,1344,2350,663,0]
def grow (h : List Nat) : List Nat := List.zipWith (· + ·) h rates
def peak (v : List Nat) : Nat := v.foldl max 0

-- none records failure, including a tie between maximal coordinates.
def step : State → State
  | none => none
  | some h =>
    let v := grow h
    let p := peak v
    if v.count p == 1 then some (v.map fun x => if x == p then 0 else x)
    else none

def advance (s : State) : Nat → State
  | 0 => s
  | n+1 => step (advance s n)

theorem add (s : State) (a b : Nat) :
    advance s (a+b) = advance (advance s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ,advance,ih]
    rfl

def reading : State → Nat
  | none => 0
  | some h => peak (grow h)

def sweep (s : State) (base : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
      let v := reading s
      (s.isSome && decide (v ≤ 6308) && (decide (v > 2*rates.sum) == (base == 960)) &&
        ((base != 960) || v == 6308)) && sweep (step s) (base+1) n

theorem finite :
    rates.sum = 3153 ∧ advance init 316 = closed ∧
    advance closed 739 = closed ∧ sweep init 0 1055 = true := by decide +kernel

def correct (s : State) (j : Nat) : Prop :=
  s.isSome = true ∧ reading s ≤ 6308 ∧
  (reading s > 2*rates.sum ↔ j = 960) ∧ (j = 960 → reading s = 6308)

theorem sweep_spec (s : State) (b n : Nat) (ok : sweep s b n = true)
    (i : Nat) (h : i < n) : correct (advance s i) (b+i) := by
  induction n generalizing s b i with
  | zero => omega
  | succ n ih =>
    simp only [sweep,Bool.and_eq_true] at ok
    cases i with
    | zero =>
      simp only [advance,Nat.add_zero,correct]
      have h₁ := ok.1.1.1.1
      have h₂ := ok.1.1.1.2
      have h₃ := ok.1.1.2
      have h₄ := ok.1.2
      simp at h₂ h₃ h₄
      have tie : reading s > 2*rates.sum ↔ b=960 := by
        have hh := congrArg (fun x : Bool => x = true) h₃
        simp only [decide_eq_true_eq,beq_iff_eq] at hh
        exact iff_of_eq hh
      exact ⟨h₁,h₂,tie,by intro he; grind⟩
    | succ i =>
      rw [show i+1=1+i by omega,add,show b+(1+i)=b+1+i by omega]
      exact ih (step s) (b+1) ok.2 i (by omega)

theorem shift (a : Nat) :
    advance init (316+a+739) = advance init (316+a) := by
  rw [show 316+a+739=316+739+a by omega,add init (316+739),add init 316 739,
    add init 316 a,finite.2.1,finite.2.2.1]

/-- The index i counts *completed* steps. The next reading is at tick i+1. -/
theorem classification (i : Nat) :
    (advance init i).isSome = true ∧ reading (advance init i) ≤ 6308 ∧
    (reading (advance init i) > 2*rates.sum ↔ ∃ k : Nat, i=960+739*k) ∧
    ((∃ k : Nat, i=960+739*k) → reading (advance init i) = 6308) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 1055
    · have hc := sweep_spec init 0 1055 finite.2.2.2 i h
      rw [Nat.zero_add] at hc
      have hc' : (∃ k : Nat, i=960+739*k) ↔ i=960 := by
        constructor
        · rintro ⟨k,hk⟩; omega
        · intro eq; exact ⟨0,by omega⟩
      rw [hc']
      exact hc
    · have eq : advance init i = advance init (i-739) := by
        have e := shift (i-1055)
        rw [show 316+(i-1055)+739=i by omega,show 316+(i-1055)=i-739 by omega] at e
        exact e
      have eq' : (∃ k : Nat, i=960+739*k) ↔ ∃ k : Nat, i-739=960+739*k := by
        constructor
        · rintro ⟨k,hk⟩; exact ⟨k-1,by omega⟩
        · rintro ⟨k,hk⟩; exact ⟨k+1,by omega⟩
      rw [eq,eq']
      exact ih (i-739) (by omega)

/-- Unboundedly late, strict violations by a single fixed instance. -/
theorem infinitelyOften (N : Nat) :
    ∃ i : Nat, N < i ∧ (advance init i).isSome = true ∧
      reading (advance init i) > 2 * rates.sum := by
  have h := classification (960+739*N)
  exact ⟨_,by omega,h.1,h.2.2.1.mpr ⟨N,rfl⟩⟩

#print axioms classification
#print axioms infinitelyOften
end Recurring
