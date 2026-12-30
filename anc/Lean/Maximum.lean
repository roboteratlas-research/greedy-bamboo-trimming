/-
   Full connection from the standard, zero-start Greedy recurrence
   to the validated inequalities. Histories are newest event first.
   Requires only Lean Init and the previous two modules.
-/
import Spitze
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Eight
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

def exchange (a b i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

theorem exchange_perm :
    ∀ a b : Fin 8, ((List.range 8).map (exchange a.val b.val)).Perm (List.range 8) := by
  decide +kernel

structure Names where
  f : Nat → Nat
  small : ∀ i < 8, f i < 8
  inj : ∀ i < 8, ∀ j < 8, f i = f j → i = j
  onto : ∀ j < 8, ∃ i < 8, f i = j
  perm : ((List.range 8).map f).Perm (List.range 8)

def identity : Names where
  f := id
  small := by simp
  inj := by simp
  onto := by intro j h; exact ⟨j,h,rfl⟩
  perm := by simp

def Names.swap (s : Names) (a b : Nat) (ha : a < 8) (hb : b < 8) : Names where
  f := fun i => s.f (exchange a b i)
  small := by
    intro i hi
    apply s.small
    unfold exchange
    grind
  inj := by
    intro i hi j hj eq
    have h : exchange a b i = exchange a b j :=
      s.inj _ (by unfold exchange; grind)
        _ (by unfold exchange; grind) eq
    unfold exchange at h
    grind
  onto := by
    intro j hj
    obtain ⟨i,hi,eq⟩ := s.onto j hj
    refine ⟨exchange a b i, by unfold exchange; grind, ?_⟩
    have h : exchange a b (exchange a b i) = i := by
      by_cases v : i = a
      · subst i; by_cases ab : b = a <;> simp [exchange,ab]
      · by_cases u : i = b <;> simp [exchange,v,u]
    rw [h,eq]
  perm := by
    have hp := (exchange_perm ⟨a,ha⟩ ⟨b,hb⟩).map s.f
    rw [List.map_map] at hp
    exact hp.trans s.perm

theorem le_fold (w : Word) (x : Nat) : x ≤ w.foldl max x := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih => exact Nat.le_trans (Nat.le_max_left x a) (ih _)

theorem mem_le_fold (w : Word) (x : Nat) (i : Nat) (h : i ∈ w) :
    i ≤ w.foldl max x := by
  induction w generalizing x with
  | nil => contradiction
  | cons a w ih =>
    rcases List.mem_cons.mp h with h|h
    · subst i; exact Nat.le_trans (Nat.le_max_right x a) (le_fold w _)
    · exact ih _ h

theorem Names.next (s : Names) (w : Word) (a : Nat) (ha : a < 8) :
    ∃ t : Names, ∃ j ∈ symbols w, t.f j = a ∧ w.map t.f = w.map s.f := by
  obtain ⟨i,hi,eq⟩ := s.onto a ha
  let m := w.foldl max 0 + 1
  by_cases h : i ≤ m
  · exact ⟨s,i,List.mem_range.mpr (by unfold m at h; omega),eq,rfl⟩
  have hm : m < 8 := by omega
  refine ⟨s.swap m i hm hi,m,List.mem_range.mpr (by unfold m; omega),?_,?_⟩
  · change s.f (exchange m i m) = a
    simp [exchange,eq]
  · apply List.map_congr_left
    intro k hk
    have x : k < m := Nat.lt_succ_of_le (mem_le_fold w 0 k hk)
    change s.f (exchange m i k) = s.f k
    simp [exchange,show k ≠ m by omega,show k ≠ i by omega]

section Recurrence

variable {R : Type} [CommRing R]

def total (r : Nat → R) : R := ((List.range 8).map r).sum

theorem permSum {a b : List R} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem Names.total_eq (s : Names) (r : Nat → R) :
    total (fun i => r (s.f i)) = total r := by
  have h := s.perm.map r
  rw [List.map_map] at h
  exact permSum h

-- Load after all events in the history. Initially all loads are zero.
def load (r : Nat → R) : Word → Nat → R
  | [], _ => 0
  | j::rest, i => if j = i then 0 else load r rest i + r i

def height (r : Nat → R) (w : Word) (i : Nat) : R := load r w i + r i

theorem value_sub (x : Nat → R) (a b : Form) :
    value x (fun j => a j - b j) = value x a - value x b := by
  unfold value
  generalize vars = js
  induction js with
  | nil => simp [dot]; grind
  | cons j js ih => simp only [dot,ih]; grind

def oneCoord (i : Nat) (c : Int) : Form := fun j => if j = i then c else 0

theorem noCoord (x : Nat → R) (i : Nat) (c : Int) (js : List Nat)
    (hi : i ∉ js) : dot x (oneCoord i c) js = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h : i ≠ j := fun e => hi (List.mem_cons.mpr (.inl e))
    have h' : i ∉ js := fun e => hi (List.mem_cons.mpr (.inr e))
    simp only [dot,ih h',oneCoord,if_neg (Ne.symm h)]
    grind

theorem coordDot (x : Nat → R) (i : Nat) (c : Int) (js : List Nat)
    (hn : js.Nodup) (hi : i ∈ js) : dot x (oneCoord i c) js = (c : R) * x i := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    by_cases h : i = j
    · subst j
      rw [dot,noCoord x i c js hx]
      simp [oneCoord,Semiring.add_zero]
    · rw [dot,ih hs ((List.mem_cons.mp hi).resolve_left h)]
      simp only [oneCoord, if_neg (Ne.symm h)]
      grind

theorem coordVal (x : Nat → R) (i : Nat) (c : Int) (hi : i < 16) :
    value x (oneCoord i c) = (c : R) * x i :=
  coordDot x i c vars List.nodup_range (List.mem_range.mpr hi)

theorem baseSum (x : Nat → R) :
    value x (fun i => if i < 8 then 1710 else 0) = 1710 * total x := by
  have v : vars = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
  have w : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
  simp [value, v, dot, total, w]
  grind

def data (r : Nat → R) (s : Names) (before : Word) (j : Nat) : R :=
  if j < 8 then r (s.f j) else load r before (s.f (j-8))

theorem total_data (r : Nat → R) (s : Names) (before : Word) :
    total (data r s before) = total r := by
  refine Eq.trans ?_ (s.total_eq r)
  unfold total
  rfl

def age (js : Word) (i : Nat) : Int := Int.ofNat (js.idxOf i + 1)
def carried (js : Word) (i : Nat) : Int := if js.contains i then 0 else 1

theorem step_value (x : Nat → R) (w : Word) (k i : Nat) (hi : i < 8) :
    value x (atStep w k i) =
      (age (w.drop (k+1)) i : R) * x i +
      (carried (w.drop (k+1)) i : R) * x (8+i) := by
  have eq : atStep w k i = plus (oneCoord i (age (w.drop (k+1)) i))
      (oneCoord (8+i) (carried (w.drop (k+1)) i)) := by
    funext j
    simp only [atStep,oneCoord,plus,age,carried]
    split <;> grind
  rw [eq,value_plus,coordVal _ _ _ (by omega), coordVal _ _ _ (by omega)]

def InRange (w : Word) := ∀ j ∈ w, j < 8

theorem load_age (r : Nat → R) (s : Names) (before js : Word)
    (hin : InRange js) (i : Nat) (hi : i < 8) :
    height r (js.map s.f ++ before) (s.f i) =
      (age js i : R) * r (s.f i) + (carried js i : R) * load r before (s.f i) := by
  induction js with
  | nil =>
    simp [height,age,carried]
    grind
  | cons j js ih =>
    have hj := hin j (by simp)
    have hprev := ih (fun t h => hin t (by simp [h]))
    by_cases he : j = i
    · subst j
      simp [height,age,carried,load]
      grind
    · have hne : s.f j ≠ s.f i := fun t => he (s.inj j hj i hi t)
      have eage : age (j::js) i = age js i + 1 := by
        have hji : (j == i) = false := by simp [he]
        simp [age,List.idxOf_cons,hji]
      have eca : carried (j::js) i = carried js i := by
        simp [carried,Ne.symm he]
      rw [eage,eca]
      simp only [List.map_cons,List.cons_append,height,load,if_neg hne]
      unfold height at hprev
      grind

theorem height_exact (r : Nat → R) (s : Names) (w before : Word)
    (hin : InRange w) (k i : Nat) (hi : i < 8) :
    value (data r s before) (atStep w k i) =
    height r ((w.drop (k+1)).map s.f ++ before) (s.f i) := by
  rw [step_value _ _ _ _ hi, load_age r s before _ (fun j hj => hin j (List.mem_of_mem_drop hj)) i hi]
  simp [data,hi,show ¬8+i<8 by omega]

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

-- Padded zero rates are allowed. A chosen machine must have a positive rate.
def Greedy (r : Nat → R) : Word → Prop
  | [] => True
  | i::rest => i < 8 ∧ 0 < r i ∧
      (∀ j < 8, height r rest j ≤ height r rest i) ∧ Greedy r rest

omit [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem winner (r : Nat → R) (s : Names) (w before : Word)
    (hg : Greedy r (w.map s.f ++ before)) (k : Nat) (hk : k < w.length) :
    ∀ i < 8, height r ((w.drop (k+1)).map s.f ++ before) i ≤
      height r ((w.drop (k+1)).map s.f ++ before) (s.f (w.getD k 0)) := by
  induction w generalizing k with
  | nil => simp at hk
  | cons j w ih =>
    simp only [List.map_cons,List.cons_append,Greedy] at hg
    cases k with
    | zero => exact hg.2.2.1
    | succ k => exact ih hg.2.2.2 k (by simpa using hk)

omit [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem rate_pos (r : Nat → R) (w : Word) (hg : Greedy r w) (i : Nat) (hi : i ∈ w) :
    0 < r i := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    rw [Greedy] at hg
    rcases List.mem_cons.mp hi with e|e
    · subst i; exact hg.2.1
    · exact ih hg.2.2.2 e

theorem load_nonneg (r : Nat → R) (hr : ∀ i < 8, 0 ≤ r i) (w : Word) (i : Nat) (hi : i < 8) :
    0 ≤ load r w i := by
  induction w with
  | nil => exact Std.le_refl _
  | cons j w ih =>
    have hp := hr i hi
    rw [load]
    split <;> grind



def TooHigh (r : Nat → R) : Word → Prop
  | [] => False
  | a::w => 1710 * total r < 839 * height r w a

theorem get_member (w : Word) (k : Nat) (hk : k < w.length) : w.getD k 0 ∈ w := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

def actual (r : Nat → R) (hr : ∀ i < 8, 0 ≤ r i)
    (s : Names) (w before : Word) (hn : w ≠ []) (h7 : InRange w)
    (hg : Greedy r (w.map s.f ++ before)) (ht : TooHigh r (w.map s.f ++ before))
    (b : Bool) (hb : b = true → before = []) : Window R w b where
  x := data r s before
  nonneg := by
    intro j hj
    have h14 := List.mem_range.mp hj
    unfold data
    split
    next h => exact hr _ (s.small j h)
    next h => exact load_nonneg r hr _ _ (s.small _ (by omega))
  rates := by
    intro j hj hw
    have hm : j ∈ w := by simpa using hw
    simp only [data,if_pos hj]
    exact rate_pos _ _ hg _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  zeroes := by
    intro e j _ hj
    simp [data,hb e,load,show ¬j<8 by omega]
  greedy := by
    intro k hk i hi
    have hj := h7 _ (get_member w k hk)
    unfold comparison
    rw [value_sub,height_exact _ _ _ _ h7 k i hi,height_exact _ _ _ _ h7 k _ hj]
    have h := winner r s w before hg k hk _ (s.small i hi)
    grind
  high := by
    cases w with
    | nil => contradiction
    | cons i w =>
      have hi := h7 i (by simp)
      have e : goal (i::w) = (fun j => (if j < 8 then 1710 else 0)
          - (scale 839 (atStep (i::w) 0 i)) j) := by rfl
      rw [e,value_sub,baseSum,total_data,value_scale]
      rw [height_exact _ _ _ _ h7 0 i hi]
      change 1710 * total r - ((Int.ofNat 839 : Int) : R) *
          height r (w.map s.f ++ before) (s.f i) < 0
      change 1710 * total r < 839 * height r (w.map s.f ++ before) (s.f i) at ht
      grind

theorem escapeFrom (r : Nat → R) (hr : ∀ i < 8, 0 ≤ r i)
    (s : Names) (w before : Word) (hn : w ≠ []) (h7 : InRange w)
    (hg : Greedy r (w.map s.f ++ before)) (ht : TooHigh r (w.map s.f ++ before)) :
    Escape R w := by
  induction before generalizing s w with
  | nil => exact .initial (actual r hr s w [] hn h7 hg ht true (by simp))
  | cons i rest ih =>
    have ha : i < 8 := by
      have ht0 : ∀ (a : Word), Greedy r (a ++ i::rest) → Greedy r (i::rest) := by
        intro a
        induction a with
        | nil => exact id
        | cons j a h =>
          intro g
          rw [List.cons_append,Greedy] at g
          exact h g.2.2.2
      exact (show Greedy r (i::rest) from ht0 _ hg).1
    obtain ⟨t,j,hj,eq,hm⟩ := s.next w i ha
    refine .step (actual r hr s w (i::rest) hn h7 hg ht false (by simp)) hj ?_
    have hst : (w ++ [j]).map t.f ++ rest = w.map s.f ++ i::rest := by
      simp [List.map_append,hm,eq]
    apply ih t _ (by simp)
    · intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact h7 u h
      · have hb := List.mem_range.mp hj
        have he : u = j := by simpa using h
        omega
    · rw [hst]; exact hg
    · rw [hst]; exact ht

/-- Any finite legal history, with any tie-breaking choices, has ratio
at most 1710/839. There are eight slots, inactive ones may
have zero rate and cannot be selected. -/
theorem greedyBound (r : Nat → R) (hr : ∀ i < 8, 0 ≤ r i)
    (i : Nat) (w : Word) (hg : Greedy r (i::w)) :
    839 * height r w i ≤ 1710 * total r := by
  apply Std.not_lt.mp
  intro bad
  have hi : i < 8 := hg.1
  let s := identity.swap 0 i (by decide) hi
  have eq : [0].map s.f ++ w = i::w := by simp [s,Names.swap,exchange,identity]
  apply noExcess R
  apply escapeFrom r hr s [0] w (by simp) (by intro j h; simp at h; omega)
  · rw [eq]; exact hg
  · rw [eq]; exact bad

theorem allMachines (r : Nat → R) (hr : ∀ i < 8, 0 ≤ r i)
    (i : Nat) (w : Word) (hg : Greedy r (i::w)) (j : Nat) (hj : j < 8) :
    839 * height r w j ≤ 1710 * total r := by
  have h := greedyBound r hr i w hg
  have h' := hg.2.2.1 j hj
  grind

#print axioms greedyBound
#print axioms allMachines
end Recurrence
end Eight
