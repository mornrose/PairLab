module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Init
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Accounting for frame rewards and the contributions of individual particles.
F indexes frame orbits, P indexes particle orbits in the candidate cell.
One occurrence in a slot list means one orbit of incidences. Several images
of a particle may occur in a single frame. They must not be deduplicated.
-/

namespace PairLab.Ledger
open scoped Classical
noncomputable section

structure Cell (F P : Type*) where
  m : ℕ
  g : ℕ
  B : ℝ
  active : F → Prop
  good : F → Prop
  gate : F → ℝ
  geometry : F → ℝ
  cost : F → ℝ
  slots : F → List P

variable {F P : Type*}

namespace Cell

variable (L : Cell F P)

def paid (f : F) : List P := if L.good f then L.slots f else []

def Accurate (f : F) : Prop := L.good f ∧ L.gate f = 1 ∧ L.geometry f = 0

def reward : ℝ := (L.m : ℝ) / L.g

variable [Fintype F] [Fintype P] [DecidableEq P]

def load (p : P) : ℕ := ∑ f, (L.paid f).count p

def energy : ℝ := (Fintype.card P : ℝ) + ∑ f, L.cost f

private theorem list_count (l : List P) : (∑ p, l.count p) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih]
    simp

/-- Sum over both ends of each incidence orbit, including occurrences
of the same beneficiary at distinct slots. -/
theorem double_count : (∑ f, (L.paid f).length) = ∑ p, L.load p := by
  unfold load
  rw [Finset.sum_comm (f := fun p f => (L.paid f).count p)]
  exact Finset.sum_congr rfl fun f _ => (list_count _).symm

/-- Inputs from the local tests and the geometric common-beneficiary bound.
An unrewarded, inactive frame is allowed to have zero cost. -/
structure Local : Prop where
  m_pos : 0 < L.m
  g_pos : 0 < L.g
  B_pos : 0 < L.B
  retained : ∀ f, L.good f → L.active f
  gate_bounds : ∀ f, L.good f → 0 < L.gate f ∧ L.gate f ≤ 1
  geometry_nonneg : ∀ f, L.good f → 0 ≤ L.geometry f
  good_cost : ∀ f, L.good f →
    L.cost f = L.gate f * (L.B * L.geometry f - L.reward)
  enough : ∀ f, L.good f → L.m ≤ (L.slots f).length
  other_nonneg : ∀ f, ¬ L.good f → 0 ≤ L.cost f
  other_strict : ∀ f, ¬ L.good f → L.active f → 0 < L.cost f
  capacity : ∀ p, L.load p ≤ L.g

def unclaimed (p : P) : ℝ := (L.g : ℝ) - L.load p
def balance (f : F) : ℝ := (L.g : ℝ) * L.cost f + (L.paid f).length

/-- Split the actual reward evenly among the slots, including when a
good frame has strictly more than m slots. -/
def share (f : F) (p : P) : ℝ :=
  if L.good f then ((L.slots f).count p : ℝ) *
    ((L.gate f * L.reward) / (L.slots f).length) else 0

theorem accounting :
    (L.g : ℝ) * L.energy = (∑ p, L.unclaimed p) + ∑ f, L.balance f := by
  have hc : (∑ f, ((L.paid f).length : ℝ)) = ∑ p, (L.load p : ℝ) := by
    exact_mod_cast L.double_count
  simp only [energy, unclaimed, balance, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hc]
  ring

variable {L} (H : L.Local)
include H

section
omit [Fintype P]

theorem good_balance {f : F} (hf : L.good f) :
    L.balance f = (L.g : ℝ) * L.gate f * L.B * L.geometry f +
      (1 - L.gate f) * L.m + (((L.slots f).length : ℝ) - L.m) := by
  have hg : (L.g : ℝ) ≠ 0 := (Nat.cast_pos.mpr H.g_pos).ne'
  have hr : (L.g : ℝ) * L.reward = L.m := mul_div_cancel₀ _ hg
  rw [balance, H.good_cost f hf, paid, ite_eq_left hf]
  calc
    _ = (L.g : ℝ) * L.gate f * L.B * L.geometry f -
        L.gate f * ((L.g : ℝ) * L.reward) + (L.slots f).length := by ring
    _ = _ := by rw [hr]; ring

theorem balance_nonneg (f : F) : 0 ≤ L.balance f := by
  have hg : (0 : ℝ) < L.g := Nat.cast_pos.mpr H.g_pos
  by_cases hf : L.good f
  · obtain ⟨hpos, hle⟩ := H.gate_bounds f hf
    rw [good_balance H hf]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_pos (mul_pos hg hpos) H.B_pos).le (H.geometry_nonneg f hf))
      (mul_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg _)))
      (sub_nonneg.mpr (Nat.cast_le.mpr (H.enough f hf)))
  · simp only [balance, paid, ite_eq_right hf, List.length_nil, Nat.cast_zero, add_zero]
    exact mul_nonneg hg.le (H.other_nonneg f hf)

theorem balance_eq_zero_iff (f : F) : L.balance f = 0 ↔
    (L.good f → L.Accurate f ∧ (L.slots f).length = L.m) ∧
    (¬ L.good f → L.cost f = 0) := by
  have hg : (0 : ℝ) < L.g := Nat.cast_pos.mpr H.g_pos
  have hm : (0 : ℝ) < L.m := Nat.cast_pos.mpr H.m_pos
  by_cases hf : L.good f
  · obtain ⟨hpos, hle⟩ := H.gate_bounds f hf
    have hcoef := mul_pos (mul_pos hg hpos) H.B_pos
    have h₁ := mul_nonneg hcoef.le (H.geometry_nonneg f hf)
    have h₂ := mul_nonneg (sub_nonneg.mpr hle) hm.le
    have h₃ := sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr (H.enough f hf))
    rw [good_balance H hf, add_eq_zero_iff_of_nonneg (add_nonneg h₁ h₂) h₃,
      add_eq_zero_iff_of_nonneg h₁ h₂]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      exact ⟨fun _ => ⟨⟨hf, (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hm.ne')).symm,
        (mul_eq_zero.mp ha).resolve_left hcoef.ne'⟩, Nat.cast_injective (sub_eq_zero.mp hc)⟩,
        fun hn => (hn hf).elim⟩
    · intro h
      obtain ⟨⟨_, hgate, hz⟩, hs⟩ := h.1 hf
      simp [hgate, hz, hs]
  · simp [balance, paid, hf, hg.ne']

theorem unclaimed_nonneg (p : P) : 0 ≤ L.unclaimed p :=
  sub_nonneg.mpr (Nat.cast_le.mpr (H.capacity p))

end

theorem energy_nonneg : 0 ≤ L.energy := by
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < L.g from Nat.cast_pos.mpr H.g_pos)
  rw [accounting]
  exact add_nonneg (Finset.sum_nonneg fun p _ => unclaimed_nonneg H p)
    (Finset.sum_nonneg fun f _ => balance_nonneg H f)

theorem shares_total (f : F) :
    (∑ p, L.share f p) = if L.good f then L.gate f * L.reward else 0 := by
  by_cases hf : L.good f
  · have hn : ((L.slots f).length : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (H.m_pos.trans_le (H.enough f hf))).ne'
    simp only [share, ite_eq_left hf, ← Finset.sum_mul, ← Nat.cast_sum, list_count,
      mul_div_cancel₀ _ hn]
  · simp [share, hf]

omit [Fintype P] in
theorem shares_bounded (p : P) : (∑ f, L.share f p) ≤ 1 := by
  have hg : (0 : ℝ) < L.g := Nat.cast_pos.mpr H.g_pos
  have lim (f : F) : L.share f p ≤ ((L.paid f).count p : ℝ) * (1 / L.g) := by
    by_cases hf : L.good f
    · have hn : (0 : ℝ) < (L.slots f).length :=
        Nat.cast_pos.mpr (H.m_pos.trans_le (H.enough f hf))
      rw [share, paid, ite_eq_left hf, ite_eq_left hf]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [div_le_iff₀ hn, reward, ← mul_div_assoc, div_mul_eq_mul_div, one_mul]
      apply div_le_div_of_nonneg_right _ hg.le
      exact (mul_le_of_le_one_left (Nat.cast_nonneg L.m) (H.gate_bounds f hf).2).trans
        (Nat.cast_le.mpr (H.enough f hf))
    · simp [share, paid, hf]
  refine (Finset.sum_le_sum (s := Finset.univ) fun f _ => lim f).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← mul_div_assoc, mul_one, div_le_iff₀ hg, one_mul]
  exact Nat.cast_le.mpr (H.capacity p)

/-- There is no cancellation among particle deficits and frame balances. -/
theorem energy_eq_zero_iff :
    L.energy = 0 ↔
      (∀ p, L.load p = L.g) ∧
      ∀ f, (L.good f → L.Accurate f ∧ (L.slots f).length = L.m) ∧
        (¬ L.good f → L.cost f = 0) := by
  have hp (p : P) : L.unclaimed p = 0 ↔ L.load p = L.g := by
    rw [unclaimed, sub_eq_zero, Nat.cast_inj, eq_comm]
  have hg : (L.g : ℝ) ≠ 0 := (Nat.cast_pos.mpr H.g_pos).ne'
  have scale : (L.g : ℝ) * L.energy = 0 ↔ L.energy = 0 := by simp [hg]
  rw [← scale, accounting, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun p _ => unclaimed_nonneg H p)
    (Finset.sum_nonneg fun f _ => balance_nonneg H f),
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ => unclaimed_nonneg H p),
    Finset.sum_eq_zero_iff_of_nonneg (fun f _ => balance_nonneg H f)]
  simp only [Finset.mem_univ, forall_const, hp, balance_eq_zero_iff H]

theorem active_accurate (hz : L.energy = 0) (f : F) (hf : L.active f) : L.Accurate f := by
  have hs := ((energy_eq_zero_iff H).mp hz).2 f
  by_cases h : L.good f
  · exact (hs.1 h).1
  · exact ((H.other_strict f h hf).ne' (hs.2 h)).elim

theorem shares_saturated (hz : L.energy = 0) (p : P) : (∑ f, L.share f p) = 1 := by
  obtain ⟨loads, frames⟩ := (energy_eq_zero_iff H).mp hz
  have hm : (L.m : ℝ) ≠ 0 := (Nat.cast_pos.mpr H.m_pos).ne'
  have hg : (L.g : ℝ) ≠ 0 := (Nat.cast_pos.mpr H.g_pos).ne'
  have exact_share (f : F) : L.share f p = ((L.paid f).count p : ℝ) / L.g := by
    by_cases hf : L.good f
    · obtain ⟨⟨_, gate, _⟩, hs⟩ := (frames f).1 hf
      simp only [share, paid, ite_eq_left hf, reward, gate, one_mul, hs,
        div_right_comm (L.m : ℝ) (L.g : ℝ) (L.m : ℝ), div_self hm, ← mul_div_assoc, mul_one]
    · simp [share, paid, hf]
  simp only [exact_share, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  change (L.load p : ℝ) * (L.g : ℝ)⁻¹ = 1
  rw [loads, mul_inv_cancel₀ hg]

theorem covered (hz : L.energy = 0) (p : P) :
    ∃ f, L.Accurate f ∧ p ∈ L.slots f := by
  have hp : L.load p ≠ 0 := ((energy_eq_zero_iff H).mp hz).1 p ▸ H.g_pos.ne'
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  by_cases h : L.good f
  · rw [paid, ite_eq_left h] at hf
    exact ⟨f, active_accurate H hz f (H.retained f h), List.count_pos_iff.mp (Nat.pos_of_ne_zero hf)⟩
  · simp [paid, h] at hf

theorem accurate_exists [Nonempty P] (hz : L.energy = 0) : ∃ f, L.Accurate f := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨f, hf, _⟩ := covered H hz p
  exact ⟨f, hf⟩

/-- On the target, count the active frames directly. Neither slot
saturation nor a vanishing energy is assumed in this direction. -/
theorem target_zero (hm : Fintype.card P = L.m)
    (hg : (Finset.univ.filter L.active).card = L.g)
    (ha : ∀ f, L.active f → L.Accurate f)
    (hoff : ∀ f, ¬ L.active f → L.cost f = 0) : L.energy = 0 := by
  have hc (f : F) : L.cost f = if L.active f then -L.reward else 0 := by
    split
    next h =>
      obtain ⟨good, gate, geo⟩ := ha f h
      rw [H.good_cost f good, gate, geo]
      ring
    next h => exact hoff f h
  have hn : (L.g : ℝ) ≠ 0 := (Nat.cast_pos.mpr H.g_pos).ne'
  simp only [energy, hm, hc, ← Finset.sum_filter, Finset.sum_const, hg,
    nsmul_eq_mul, mul_neg, reward, mul_div_cancel₀ _ hn, add_neg_cancel]

end Cell

/-! ## From one exact frame to the whole configuration

An address denotes an integer combination of the three placed target
periods. These are not assumed to be periods of the candidate. -/

abbrev Address := ℤ × ℤ × ℤ

inductive Step : Address → Address → Prop
  | xp (x y z : ℤ) : Step (x,y,z) (x+1,y,z)
  | xm (x y z : ℤ) : Step (x,y,z) (x-1,y,z)
  | yp (x y z : ℤ) : Step (x,y,z) (x,y+1,z)
  | ym (x y z : ℤ) : Step (x,y,z) (x,y-1,z)
  | zp (x y z : ℤ) : Step (x,y,z) (x,y,z+1)
  | zm (x y z : ℤ) : Step (x,y,z) (x,y,z-1)

private theorem line (T : ℤ → Prop) (base : T 0)
    (up : ∀ n, T n → T (n+1)) (down : ∀ n, T n → T (n-1)) : ∀ n, T n :=
  fun n => Int.induction_on n base (fun _ => up _) (fun _ => down _)

theorem propagate_axes (T : Address → Prop) (base : T 0)
    (step : ∀ a b, Step a b → T a → T b) : ∀ a, T a := by
  have hx : ∀ x, T (x,0,0) := line (fun x => T (x,0,0)) base
    (fun x => step _ _ (.xp x 0 0)) (fun x => step _ _ (.xm x 0 0))
  have hy (x : ℤ) : ∀ y, T (x,y,0) := line (fun y => T (x,y,0)) (hx x)
    (fun y => step _ _ (.yp x y 0)) (fun y => step _ _ (.ym x y 0))
  rintro ⟨x,y,z⟩
  exact line (fun k => T (x,y,k)) (hy x y)
    (fun k => step _ _ (.zp x y k)) (fun k => step _ _ (.zm x y k)) z

abbrev Pattern (X : Type*) := X → Bool

/-- The inspection region suffices to test the frame and its orientation.
The larger patch is the region certified by zero geometric error.
The relation 'placed' is permitted to be empty at any address. -/
structure Atlas (F X : Type*) where
  patch : Address → Set X
  inspection : Address → Set X
  detect : Address → Pattern X → Prop
  placed : Address → F → Prop
  view : Address → F → Pattern X
  shift : Address → Address → X → X
  sameClass : X → X → Prop
  carrier : Set X

variable {X : Type*}

namespace Atlas

variable (A : Atlas F X) (L : Cell F P) (C : Pattern X)

def Verified (a : Address) (f : F) : Prop := A.placed a f ∧ L.Accurate f

/-- Local geometric input for one choice of origin and orientation.
The views label periodic target extensions in common ambient coordinates.
Neither their mutual equality nor the existence of neighbouring frames
is assumed. Only the inspection region of the neighbour must fit. -/
structure LocalGeometry : Prop where
  detects : ∀ a, A.detect a C ↔ ∃ f, A.placed a f ∧ L.active f
  reads : ∀ a (V W : Pattern X), (∀ x ∈ A.inspection a, V x = W x) →
    (A.detect a V ↔ A.detect a W)
  inside : ∀ a, A.inspection a ⊆ A.patch a
  next_inside : ∀ a b, Step a b → A.inspection b ⊆ A.patch a
  covariance : ∀ a b, Step a b → ∀ V : Pattern X,
    A.detect a (V ∘ A.shift a b) ↔ A.detect b V
  shift_class : ∀ a b, Step a b → ∀ x, A.sameClass (A.shift a b x) x
  on_patch : ∀ a f, A.Verified L a f → ∀ x ∈ A.patch a, C x = A.view a f x
  periodic : ∀ a f, A.Verified L a f → ∀ x y, A.sameClass x y →
    A.view a f x = A.view a f y
  outside : ∀ a f, A.Verified L a f → ∀ x ∉ A.carrier, A.view a f x = false
  overlap : ∀ a b, Step a b → ∃ W : Finset X,
    (∀ y ∈ W, y ∈ A.patch a ∧ y ∈ A.patch b) ∧
    ∀ x ∈ A.carrier, ∃ y ∈ W, A.sameClass x y
  cover : ∀ x, ∃ a, x ∈ A.patch a

variable {A L C} (G : A.LocalGeometry L C)
include G

/-- A complete set of relevant period classes in the overlap determines
the two entire periodic extensions, including all vacant positions. -/
theorem adjacent_views {a b : Address} (e : Step a b) {f j : F}
    (ha : A.Verified L a f) (hb : A.Verified L b j) :
    A.view a f = A.view b j := by
  obtain ⟨W, both, reps⟩ := G.overlap a b e
  funext x
  by_cases hx : x ∈ A.carrier
  · obtain ⟨y, hy, he⟩ := reps x hx
    rw [G.periodic a f ha x y he, G.periodic b j hb x y he,
      ← G.on_patch a f ha y (both y hy).1, ← G.on_patch b j hb y (both y hy).2]
  · rw [G.outside a f ha x hx, G.outside b j hb x hx]

variable [Fintype F] [Fintype P] [DecidableEq P]
variable (H : L.Local) (hz : L.energy = 0)
include H

omit [Fintype P] in
/-- Starting from a retained accurate frame, transfer its detection to
the local extension, translate there, then read back on the candidate. -/
theorem next_active {a b : Address} (e : Step a b) {f : F}
    (ha : A.Verified L a f) : ∃ j, A.placed b j ∧ L.active j := by
  have ca := (G.detects a).mpr ⟨f, ha.1, H.retained f ha.2.1⟩
  have da : A.detect a (A.view a f) :=
    (G.reads a _ _ fun x hx => G.on_patch a f ha x (G.inside a hx)).mp ca
  have fixed : A.view a f ∘ A.shift a b = A.view a f :=
    funext fun x => G.periodic a f ha _ _ (G.shift_class a b e x)
  have db : A.detect b (A.view a f) := (G.covariance a b e _).mp (by rw [fixed]; exact da)
  apply (G.detects b).mp
  exact (G.reads b _ _ fun x hx => G.on_patch a f ha x (G.next_inside a b e hx)).mpr db

include hz

theorem propagate {f₀ : F} (start : A.Verified L 0 f₀) :
    ∀ a, ∃ f, A.Verified L a f ∧ A.view a f = A.view 0 f₀ := by
  refine propagate_axes _ ⟨f₀, start, rfl⟩ ?_
  rintro a b e ⟨f, hf, eq⟩
  obtain ⟨j, hj, hact⟩ := next_active G H e hf
  have hb : A.Verified L b j := ⟨hj, Cell.active_accurate H hz j hact⟩
  exact ⟨j, hb, (adjacent_views G e hf hb).symm.trans eq⟩

theorem global_view {f₀ : F} (start : A.Verified L 0 f₀) : C = A.view 0 f₀ := by
  funext x
  obtain ⟨a, hx⟩ := G.cover x
  obtain ⟨f, hf, heq⟩ := propagate G H hz start a
  exact (G.on_patch a f hf x hx).trans (congrFun heq x)

end Atlas

/-- A nonempty zero-energy cell supplies the starting frame. The local
certificate may use a different reference placement for each possible
starting frame. Only its target extension has to be in the desired class. -/
theorem zero_selects [Fintype F] [Fintype P] [DecidableEq P] [Nonempty P]
    {L : Cell F P} (H : L.Local) (hz : L.energy = 0) (C : Pattern X)
    (target : Set (Pattern X))
    (charts : ∀ f, L.Accurate f → ∃ A : Atlas F X, A.LocalGeometry L C ∧
      A.placed 0 f ∧ A.view 0 f ∈ target) : C ∈ target := by
  obtain ⟨f, hf⟩ := Cell.accurate_exists H hz
  obtain ⟨A, G, hp, ht⟩ := charts f hf
  rw [Atlas.global_view G H hz (f₀ := f) ⟨hp, hf⟩]
  exact ht

end
end PairLab.Ledger
