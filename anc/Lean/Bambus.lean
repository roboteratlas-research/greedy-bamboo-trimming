/-
  Independent check of a finite certificate for Greedy Bamboo Garden Trimming.
  Lean 4.29.0, Init only. No Mathlib or external solver is loaded.

  The intermediate statement is deliberately stronger than the reduction
  needed. A counterexample may change both rates and window loads when ONE
  MORE SYMBOL is read in reverse. Only the comparisons WITHIN a window and
  the order of first appearances must be consistent.

  Coordinates 0..6 are rates; coordinates 7..13 are initial loads.
  The text file baum7.txt is the decompression of Pruefung/baum7.txt.gz.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Bamboo
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Word := List Nat
abbrev Form := Nat → Int

def vars := List.range 14

def symbols (w : Word) : List Nat :=
  List.range (min 7 (w.foldl max 0 + 2))

def atStep (w : Word) (k i : Nat) : Form :=
  let past := w.drop (k + 1)
  let age : Int := Int.ofNat (past.idxOf i + 1)
  let carry : Int := if past.contains i then 0 else 1
  fun j => if j == i then age else if j == 7+i then carry else 0

def goal (w : Word) : Form :=
  let a := atStep w 0 (w.headD 0)
  fun j => (if j < 7 then 2 else 0) - a j

def comparison (w : Word) (k i : Nat) : Form :=
  let a := atStep w k i
  let b := atStep w k (w.getD k 0)
  fun j => a j - b j

def scale (c : Nat) (f : Form) : Form := fun j => (Int.ofNat c) * f j
def plus (f g : Form) : Form := fun j => f j + g j

structure Term where
  k : Nat
  i : Nat
  weight : Nat
  deriving Inhabited

structure Row where
  start : Bool
  den : Nat
  terms : List Term
  deriving Inhabited

def combine (w : Word) (den : Nat) : List Term → Form
  | [] => scale den (goal w)
  | t::ts => plus (scale t.weight (comparison w t.k t.i)) (combine w den ts)

def positive (w : Word) (start : Bool) (f : Form) : Bool :=
  vars.all (fun j => (start && decide (7 ≤ j)) || decide (0 ≤ f j)) &&
  (List.range 7).any (fun j => w.contains j && decide (0 < f j))

def valid (w : Word) (r : Row) : Bool :=
  decide (0 < r.den) &&
  r.terms.all (fun t => decide (t.k < w.length) && decide (t.i < 7)) &&
  positive w r.start (combine w r.den r.terms)

def scan : Nat → Word → List Row → Option (List Row)
  | 0, _, _ => none
  | _+1, _, [] => none
  | depth+1, w, r::rs =>
    if valid w r then
      if r.start then
        (symbols w).foldlM (fun rest i => scan depth (w ++ [i]) rest) rs
      else some rs
    else none

def terms : List String → List Term
  | a::b::xs => ⟨a.toNat! / 7, a.toNat! % 7, b.toNat!⟩ :: terms xs
  | _ => []

def parse (line : String) : Row :=
  match line.splitOn " " with
  | flag::n::xs => ⟨flag == "+", n.toNat!, terms xs⟩
  | _ => default

def readTree (text : String) : List Row :=
  (((text.splitOn "\n").drop 1).filter (· != "")).map parse

section Semantics

variable {R : Type} [CommRing R]

-- Evaluation of an integer form over any linearly ordered commutative ring.
def dot (x : Nat → R) (f : Form) : List Nat → R
  | [] => 0
  | j::js => (f j : R) * x j + dot x f js

def value (x : Nat → R) (f : Form) : R := dot x f vars

theorem value_plus (x : Nat → R) (a b : Form) :
    value x (plus a b) = value x a + value x b := by
  unfold value
  generalize vars = js
  induction js with
  | nil => simp [dot, Semiring.add_zero]
  | cons j js ih =>
    simp only [dot, ih, plus]
    grind

theorem value_scale (x : Nat → R) (c : Nat) (a : Form) :
    value x (scale c a) = ((Int.ofNat c : Int) : R) * value x a := by
  unfold value
  generalize vars = js
  induction js with
  | nil => simp [dot, Semiring.mul_zero]
  | cons j js ih =>
    simp only [dot, ih, scale]
    grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem dot_nonneg (x : Nat → R) (f : Form) (js : List Nat)
    (h : ∀ j ∈ js, 0 ≤ (f j : R) * x j) : 0 ≤ dot x f js := by
  induction js with
  | nil => exact Std.le_refl _
  | cons j js ih =>
    have hl := h j (by simp)
    have hr := ih (fun i hi => h i (by simp [hi]))
    rw [dot]
    grind

theorem dot_pos (x : Nat → R) (f : Form) (js : List Nat)
    (h : ∀ j ∈ js, 0 ≤ (f j : R) * x j)
    (p : ∃ j ∈ js, 0 < (f j : R) * x j) : 0 < dot x f js := by
  induction js with
  | nil => simp at p
  | cons j js ih =>
    have hl := h j (by simp)
    have ht : ∀ i ∈ js, 0 ≤ (f i : R) * x i := fun i hi => h i (by simp [hi])
    obtain ⟨i, hi, phi⟩ := p
    rw [dot]
    rcases List.mem_cons.mp hi with heq | hmem
    · subst i
      have := dot_nonneg x f js ht
      grind
    · have := ih ht ⟨i, hmem, phi⟩
      grind

structure Window (R : Type) [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (w : Word) (start : Bool) where
  x : Nat → R
  nonneg : ∀ j ∈ vars, 0 ≤ x j
  rates : ∀ j < 7, w.contains j = true → 0 < x j
  zeroes : start = true → ∀ j ∈ vars, 7 ≤ j → x j = 0
  greedy : ∀ k < w.length, ∀ i < 7, value x (comparison w k i) ≤ 0
  high : value x (goal w) ≤ 0

variable {w : Word} {start : Bool}

theorem Window.positive_value (win : Window R w start) (f : Form)
    (p : positive w start f = true) : 0 < value win.x f := by
  obtain ⟨h, ex⟩ := (Bool.and_eq_true _ _).mp p
  apply dot_pos
  · intro i hi
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h i hi) with hz|hn
    · obtain ⟨s,g⟩ := (Bool.and_eq_true _ _).mp hz
      rw [win.zeroes s i hi (of_decide_eq_true g), Semiring.mul_zero]
      exact Std.le_refl _
    · exact OrderedRing.mul_nonneg
        (OrderedRing.nonneg_intCast_of_nonneg _ (of_decide_eq_true hn)) (win.nonneg i hi)
  · obtain ⟨i, hi, b⟩ := List.any_eq_true.mp ex
    obtain ⟨hm, hp⟩ := (Bool.and_eq_true _ _).mp b
    have h7 := List.mem_range.mp hi
    exact ⟨i, List.mem_range.mpr (by omega), OrderedRing.mul_pos
      (OrderedRing.pos_intCast_of_pos _ (of_decide_eq_true hp)) (win.rates i h7 hm)⟩

theorem Window.combination_le_zero (win : Window R w start) (den : Nat) (ts : List Term)
    (good : ∀ t ∈ ts, t.k < w.length ∧ t.i < 7) :
    value win.x (combine w den ts) ≤ 0 := by
  induction ts with
  | nil =>
    rw [combine, value_scale]
    exact OrderedRing.mul_nonpos_of_nonneg_of_nonpos
      (OrderedRing.nonneg_intCast_of_nonneg _ (Int.natCast_nonneg _)) win.high
  | cons t ts ih =>
    obtain ⟨hk,hi⟩ := good t (by simp)
    have hr := ih (fun t' h => good t' (by simp [h]))
    have hl : ((Int.ofNat t.weight : Int) : R) * value win.x (comparison w t.k t.i) ≤ 0 :=
      OrderedRing.mul_nonpos_of_nonneg_of_nonpos
        (OrderedRing.nonneg_intCast_of_nonneg _ (Int.natCast_nonneg _)) (win.greedy t.k hk t.i hi)
    rw [combine, value_plus, value_scale]
    have h := OrderedAdd.add_le_add hl hr
    rw [AddCommMonoid.zero_add] at h
    exact h

theorem impossible {r : Row} (ok : valid w r = true)
    (win : Window R w r.start) : False := by
  obtain ⟨h, pos⟩ := (Bool.and_eq_true _ _).mp ok
  have targets := ((Bool.and_eq_true _ _).mp h).2
  have hn := win.combination_le_zero r.den r.terms (by
    intro t ht
    have hv := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp targets t ht)
    exact ⟨of_decide_eq_true hv.1, of_decide_eq_true hv.2⟩)
  have hp := win.positive_value _ pos
  exact (Std.not_lt_of_ge hn) hp

def relax (b : Window R w true) : Window R w false :=
  ⟨b.x, b.nonneg, b.rates, (by simp), b.greedy, b.high⟩

/-- For a real counterexample, take at every node the actual rates and
the actual loads at the start of the corresponding suffix. Stop when
this start is the initial zero state. Last-cut times give atStep. -/
inductive Escape (R : Type) [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] : Word → Prop
  | initial {a} (win : Window R a true) : Escape R a
  | step {a j} (win : Window R a false) (hj : j ∈ symbols a)
      (next : Escape R (a ++ [j])) : Escape R a

theorem children_ok {f : List Row → Nat → Option (List Row)}
    {a b : List Row} {js : List Nat}
    (pass : js.foldlM f a = some b) :
    ∀ i ∈ js, ∃ r s, f r i = some s := by
  induction js generalizing a with
  | nil => simp
  | cons j js ih =>
    rw [List.foldlM_cons] at pass
    have pass := Option.bind_eq_some_iff.mp pass
    obtain ⟨c, fc, rest⟩ := pass
    intro i hi
    rcases List.mem_cons.mp hi with he | hm
    · subst i
      exact ⟨a, c, fc⟩
    · exact ih rest i hm

theorem sound {d : Nat} {a b : List Row} (ok : scan d w a = some b) :
    ¬ Escape R w := by
  induction d generalizing w a b with
  | zero => simp [scan] at ok
  | succ d ih =>
    cases a with
    | nil => simp [scan] at ok
    | cons r rs =>
      rw [scan] at ok
      split at ok
      next cert =>
        intro bad
        cases bad with
        | initial win =>
          cases ht : r.start with
          | false => exact impossible cert (by rw [ht]; exact relax win)
          | true => exact impossible cert (by rw [ht]; exact win)
        | @step _ j win hj deeper =>
          cases ht : r.start with
          | false => exact impossible cert (by rw [ht]; exact win)
          | true =>
            simp only [ht, if_true] at ok
            obtain ⟨a', b', ok'⟩ := children_ok ok j hj
            exact ih ok' deeper
      next => contradiction

end Semantics
end Bamboo
