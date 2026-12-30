module

public import PairLab.Binary
public import PairLab.OddWitness
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Finite 32-label obstruction. Each diagram records queries after the selector
translation is fixed. The independent sums over the inner coordinates are
unnormalised. A false sign is +1. No division by the common cell size is needed.
-/

namespace PairLab
noncomputable section

abbrev Packet (p l r : ℕ) := Odd.Hits p (Odd.moduli l r)
abbrev Last := Binary.Record 31 37 41 43

structure Diagram where
  a : Packet 3 11 13
  b : Packet 5 17 19
  c : Packet 7 23 29
  d : Last

def Diagram.cost (z : Diagram) : ℕ :=
  Odd.cost z.a + Odd.cost z.b + Odd.cost z.c + Binary.cost z.d

def residueSign (p : ℕ) (x : Bool) : ZMod p := if x then -1 else 1

def oddRead {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (u : Packet p l r) (x : Bool) : ℚ :=
  Odd.moment (Odd.codes p (Odd.moduli l r)) u (residueSign p x)

theorem oddRead_eq {p l r : ℕ} [NeZero p] [NeZero l] [NeZero r]
    (u : Packet p l r) (hu : Odd.cost u < 8) : oddRead u false = oddRead u true :=
  Odd.invisible _ u hu _ _

def Diagram.sum (z : Diagram) (δ : Bool) : ℚ :=
  mix (oddRead z.a) (oddRead z.b) (oddRead z.c) (Binary.moment z.d) δ

theorem Diagram.invisible (z : Diagram) (hc : z.cost ≤ 31) :
    z.sum false = z.sum true := by
  apply four_costs (oddRead_eq z.a) (oddRead_eq z.b) (oddRead_eq z.c) (Binary.invisible z.d)
  exact Nat.lt_succ_of_le hc

/-- One site after its selector layer has been fixed. A background layer is a
constant 1. A hit stores the observable offsets for one concrete label. -/
inductive Site where
  | full
  | a (i : Odd.I) (h : ZMod 3 × ZMod (Odd.moduli 11 13 i))
  | b (i : Odd.I) (h : ZMod 5 × ZMod (Odd.moduli 17 19 i))
  | c (i : Odd.I) (h : ZMod 7 × ZMod (Odd.moduli 23 29 i))
  | d₁ (h : Binary.Hit 31)
  | d₂ (h : Binary.Hit 37)
  | d₃ (h : Binary.Hit 41)
  | d₄ (h : Binary.Hit 43)

def empty : Diagram :=
  ⟨fun _ => [], fun _ => [], fun _ => [], ⟨[], [], [], []⟩⟩

def put {p : ℕ} {q : Odd.I → ℕ} (z : Odd.Hits p q)
    (i : Odd.I) (h : ZMod p × ZMod (q i)) : Odd.Hits p q :=
  Function.update z i (h :: z i)

theorem cost_put {p : ℕ} {q : Odd.I → ℕ} (z : Odd.Hits p q)
    (i : Odd.I) (h : ZMod p × ZMod (q i)) :
    Odd.cost (put z i h) = Odd.cost z + 1 := by
  have hh : ∀ j, (put z i h j).length = (z j).length + (if j = i then 1 else 0) := by
    intro j
    by_cases hj : j = i
    · subst j; simp [put]
    · simp [put, hj]
  simp only [Odd.cost, hh, Finset.sum_add_distrib]
  simp

def prepend (s : Site) (z : Diagram) : Diagram :=
  match s with
  | .full => z
  | .a i h => {z with a := put z.a i h}
  | .b i h => {z with b := put z.b i h}
  | .c i h => {z with c := put z.c i h}
  | .d₁ h => {z with d := {z.d with first := h :: z.d.first}}
  | .d₂ h => {z with d := {z.d with second := h :: z.d.second}}
  | .d₃ h => {z with d := {z.d with third := h :: z.d.third}}
  | .d₄ h => {z with d := {z.d with fourth := h :: z.d.fourth}}

def pack (L : List Site) : Diagram := L.foldr prepend empty

theorem pack_cost (L : List Site) : (pack L).cost ≤ L.length := by
  induction L with
  | nil => simp [pack, empty, Diagram.cost, Odd.cost, Binary.cost]
  | cons s L ih =>
    change (prepend s (pack L)).cost ≤ L.length+1
    cases s <;> simp only [prepend, Diagram.cost, Binary.cost, List.length_cons, cost_put] at * <;> omega

theorem no_short_probe (L : List Site) (h : L.length ≤ 31) :
    (pack L).sum false = (pack L).sum true :=
  (pack L).invisible ((pack_cost L).trans h)

/-- Arbitrary selector shifts, arbitrary clusters and arbitrary real coefficients.
    The lists may be correlated across shifts and may contain repeated sites. -/
def energy {Clusters Shifts : Type*} [Fintype Clusters] [Fintype Shifts]
    (weights : Clusters → ℝ) (read : Clusters → Shifts → List Site) (δ : Bool) : ℝ :=
  ∑ i, weights i * (∑ t, ((pack (read i t)).sum δ : ℝ))

theorem equal_energy {Clusters Shifts : Type*} [Fintype Clusters] [Fintype Shifts]
    (weights : Clusters → ℝ) (read : Clusters → Shifts → List Site)
    (small : ∀ i t, (read i t).length ≤ 31) :
    energy weights read false = energy weights read true := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : ℝ => weights i * x) (Finset.sum_congr rfl fun t _ =>
    congrArg (fun z : ℚ => (z : ℝ)) (no_short_probe _ (small i t)))

def designated : Diagram :=
  ⟨Odd.witness (Odd.moduli 11 13) (Odd.target 3),
   Odd.witness (Odd.moduli 17 19) (Odd.target 5),
   Odd.witness (Odd.moduli 23 29) (Odd.target 7),
   Binary.witness⟩

theorem designated_cost : designated.cost = 32 := by
  simp only [designated, Diagram.cost, Odd.witness_cost, Binary.witness_cost]

theorem designated_gap :
    designated.sum false - designated.sum true = 1 := by
  have a := Odd.witness_pm (p:=3) (q:=Odd.moduli 11 13)
    (by exact ⟨1, rfl⟩) (by decide) (by intro i; fin_cases i <;> decide)
  have b := Odd.witness_pm (p:=5) (q:=Odd.moduli 17 19)
    (by exact ⟨2, rfl⟩) (by decide) (by intro i; fin_cases i <;> decide)
  have c := Odd.witness_pm (p:=7) (q:=Odd.moduli 23 29)
    (by exact ⟨3, rfl⟩) (by decide) (by intro i; fin_cases i <;> decide)
  unfold Diagram.sum
  rw [mix_difference]
  simp only [difference, designated, oddRead, residueSign, Bool.false_eq_true, ite_false, ite_true,
    a.1, a.2, b.1, b.2, c.1, c.2, Binary.witness_values.1, Binary.witness_values.2]
  norm_num

/-- After summing selector shifts there is still exactly one unit of discrepancy
    when the zero shift realizes the designated diagram and every other shift
    loses at least one of the 32 active hits. -/
theorem shifted_gap {T : Type*} [Fintype T] [DecidableEq T]
    (origin : T) (tests : T → Diagram)
    (atOrigin : tests origin = designated)
    (away : ∀ t, t ≠ origin → (tests t).cost ≤ 31) :
    (∑ t, (tests t).sum false) - (∑ t, (tests t).sum true) = 1 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single origin]
  · rw [atOrigin, designated_gap]
  · intro t _ ht
    exact sub_eq_zero.mpr ((tests t).invisible (away t ht))
  · simp

end
end PairLab
