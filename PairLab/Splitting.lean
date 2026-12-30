module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Choose

@[expose] public section

/-! A local criterion for the selector polynomial.
The candidate type indexes translation classes in a fixed correlation layer.
Polynomial degree is recorded by a filtration of real-valued tests. -/

namespace PairLab.Splitting
noncomputable section
open scoped Classical

structure Tests (α : Type*) where
  level : ℕ → Submodule ℝ (α → ℝ)
  one : ∀ n, (fun _ => (1 : ℝ)) ∈ level n
  mono : Monotone level
  mul : ∀ {m n} {p q : α → ℝ}, p ∈ level m → q ∈ level n → p * q ∈ level (m + n)

variable {α : Type*} {P : Tests α} {k d : ℕ}

/-- The reading and its indicators may depend on A. Values away from A are
unconstrained. Only the values actually attained on A require indicators. -/
def Splits (P : Tests α) (k : ℕ) : Prop :=
  ∀ A : Finset α, 1 < A.card → ∃ (u : α → ℝ) (x y : α), x ∈ A ∧ y ∈ A ∧ u x ≠ u y ∧
    ∀ b ∈ A.image u, ∃ p ∈ P.level k, ∀ i ∈ A, p i = if u i = b then 1 else 0

def Kills (V : Submodule ℝ (α → ℝ)) (w : α → ℝ) (A : Finset α) : Prop :=
  ∀ p ∈ V, (∑ i ∈ A, w i * p i) = 0

variable {A : Finset α} {w : α → ℝ}

theorem Kills.slice (h : Kills (P.level (k * (d + 1))) w A) (u : α → ℝ) (b : ℝ)
    (hp : ∃ p ∈ P.level k, ∀ i ∈ A, p i = if u i = b then 1 else 0) :
    Kills (P.level (k * d)) w (A.filter fun i => u i = b) := by
  obtain ⟨p, hp, hval⟩ := hp
  intro q hq
  rw [Nat.mul_succ] at h
  refine Eq.trans ?_ (h _ (P.mul hq hp))
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hb : u i = b <;> simp [hval i hi, hb]

/-- Restrict to the nonzero support before calling the splitter. A singleton
cannot annihilate the constant, even if there is only one negative point. -/
theorem negative_card (split : Splits P k) (d : ℕ) (ne : A.Nonempty)
    (nz : ∀ i ∈ A, w i ≠ 0) (kill : Kills (P.level (k * d)) w A) :
    2 ^ d ≤ (A.filter fun i => w i < 0).card := by
  have total : (∑ i ∈ A, w i) = 0 := by simpa using kill _ (P.one _)
  induction d generalizing A with
  | zero =>
    rw [pow_zero]
    apply Finset.card_pos.mpr
    by_contra empty
    have pos : ∀ i ∈ A, 0 < w i := by
      intro i hi
      exact lt_of_le_of_ne (le_of_not_gt fun neg =>
        empty ⟨i, Finset.mem_filter.mpr ⟨hi, neg⟩⟩) (nz i hi).symm
    exact (Finset.sum_pos pos ne).ne' total
  | succ d ih =>
    have large : 1 < A.card := by
      by_contra h
      have h₁ := Finset.card_pos.mpr ne
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      exact nz i (Finset.mem_singleton_self _) (by simpa using total)
    obtain ⟨u, x, y, hx, hy, hxy, hu⟩ := split A large
    let C (b : ℝ) := (A.filter fun i => u i = b).filter fun i => w i < 0
    have part (i : α) (hi : i ∈ A) : 2 ^ d ≤ (C (u i)).card := by
      have hk := kill.slice u (u i) (hu _ (Finset.mem_image_of_mem _ hi))
      apply ih (A := A.filter fun j => u j = u i) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
        (fun j hj => nz j (Finset.mem_filter.mp hj).1) hk
      simpa using hk _ (P.one _)
    have dis : Disjoint (C (u x)) (C (u y)) := by
      rw [Finset.disjoint_left]
      intro i hix hiy
      exact hxy ((Finset.mem_filter.mp (Finset.mem_filter.mp hix).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hiy).1).2)
    have sub (b : ℝ) : C b ⊆ A.filter fun i => w i < 0 :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    rw [pow_succ, mul_two]
    refine (Nat.add_le_add (part x hx) (part y hy)).trans ?_
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_card (Finset.union_subset (sub _) (sub _))

variable [Fintype α]

theorem no_signed_measure (split : Splits P k) {T : Finset α} (small : T.card < 2 ^ d)
    (kill : Kills (P.level (k * d)) w Finset.univ) (off : ∀ i, i ∉ T → 0 ≤ w i) :
    ∀ i, w i = 0 := by
  intro i
  by_contra hi
  let A := Finset.univ.filter fun j => w j ≠ 0
  have hk : Kills (P.level (k * d)) w A := by
    intro p hp
    refine Eq.trans ?_ (kill p hp)
    unfold A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : w j = 0 <;> simp [hj]
  have sub : (A.filter fun j => w j < 0) ⊆ T := by
    intro j hj
    by_contra h
    exact (not_lt.mpr (off j h)) (Finset.mem_filter.mp hj).2
  exact (not_le.mpr small) ((negative_card split d
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    (fun _ hj => (Finset.mem_filter.mp hj).2) hk).trans (Finset.card_le_card sub))

/-! Finite-dimensional separation by elimination of one real variable at a
time. Off the target we ask for the stronger inequality p ≥ 1. On the target
we use both signs of a coordinate functional to impose equality. -/

private theorem interval {ι : Type*} (l u : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ l, ∀ j ∈ u, f i ≤ f j) :
    ∃ t, (∀ i ∈ l, f i ≤ t) ∧ ∀ j ∈ u, t ≤ f j := by
  by_cases hl : l.Nonempty
  · obtain ⟨i, hi, hmax⟩ := l.exists_max_image f hl
    exact ⟨f i, hmax, h i hi⟩
  by_cases hu : u.Nonempty
  · obtain ⟨j, _, hmin⟩ := u.exists_min_image f hu
    exact ⟨f j, fun i hi => (hl ⟨i, hi⟩).elim, hmin⟩
  exact ⟨0, fun i hi => (hl ⟨i, hi⟩).elim, fun j hj => (hu ⟨j, hj⟩).elim⟩

private theorem feasible {ι : Type*} (D : Finset ι) (a b : ι → ℝ)
    (zero : ∀ i ∈ D, a i = 0 → 0 ≤ b i)
    (cross : ∀ i ∈ D, 0 < a i → ∀ j ∈ D, a j < 0 →
      0 ≤ -a j * b i + a i * b j) :
    ∃ t : ℝ, ∀ i ∈ D, 0 ≤ b i + t * a i := by
  have step : ∀ i ∈ D.filter (fun i => 0 < a i), ∀ j ∈ D.filter (fun j => a j < 0),
      -b i / a i ≤ -b j / a j := by
    intro i hi j hj
    obtain ⟨hi, h₁⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, h₂⟩ := Finset.mem_filter.mp hj
    rw [show -b j / a j = b j / -a j by rw [div_neg, neg_div],
      div_le_div_iff₀ h₁ (neg_pos.mpr h₂)]
    linarith only [cross i hi h₁ j hj h₂]
  obtain ⟨t, lo, up⟩ := interval _ _ (fun i => -b i / a i) step
  refine ⟨t, fun i hi => ?_⟩
  rcases lt_trichotomy (a i) 0 with h | h | h
  · have ht := (le_div_iff_of_neg h).mp (up i (Finset.mem_filter.mpr ⟨hi, h⟩))
    linarith only [ht]
  · simpa [h] using zero i hi h
  · have ht := (div_le_iff₀ h).mp (lo i (Finset.mem_filter.mpr ⟨hi, h⟩))
    linarith only [ht]

private def dot (w p : α → ℝ) := ∑ i, w i * p i

private theorem dot_mix (a b : ℝ) (u v p : α → ℝ) :
    dot (a • u + b • v) p = a * dot u p + b * dot v p := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem eliminate (G : Finset (α → ℝ)) (target : α → ℝ)
    (C : (α → ℝ) → Prop)
    (closed : ∀ u v, C u → C v → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → C (a • u + b • v))
    (trivial : ∀ w, C w → (∀ p ∈ G, dot w p = 0) → w = 0)
    (D : Finset (α → ℝ)) (rows : ∀ w ∈ D, C w) :
    ∃ p ∈ Submodule.span ℝ (↑G : Set (α → ℝ)), ∀ w ∈ D, 0 ≤ dot w (p - target) := by
  induction G using Finset.induction_on generalizing C D with
  | empty =>
    refine ⟨0, Submodule.zero_mem _, fun w hw => ?_⟩
    rw [trivial w (rows w hw) (by simp)]
    simp [dot]
  | @insert v G _ ih =>
    let a := fun w => dot w v
    let combine := fun u w => (-a w) • u + a u • w
    let D' := D.filter (fun w => a w = 0) ∪
      Finset.image₂ combine (D.filter fun w => 0 < a w) (D.filter fun w => a w < 0)
    have step : ∃ q ∈ Submodule.span ℝ (↑G : Set (α → ℝ)),
        ∀ w ∈ D', 0 ≤ dot w (q - target) := by
      apply ih (fun w => C w ∧ dot w v = 0)
      · rintro u w ⟨hu, eu⟩ ⟨hw, ew⟩ s t hs ht
        exact ⟨closed u w hu hw s t hs ht, by rw [dot_mix, eu, ew]; simp⟩
      · rintro w ⟨hw, he⟩ hG
        apply trivial w hw
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact he
        · exact hG p hp
      · intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact ⟨rows w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
        obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_image₂.mp hw
        obtain ⟨hi, h₁⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj, h₂⟩ := Finset.mem_filter.mp hj
        refine ⟨closed i j (rows i hi) (rows j hj) _ _ (neg_nonneg.mpr h₂.le) h₁.le, ?_⟩
        unfold combine a
        rw [dot_mix]
        ring
    obtain ⟨q, hq, good⟩ := step
    have exists_t : ∃ t : ℝ, ∀ w ∈ D, 0 ≤ dot w (q - target) + t * a w := by
      apply feasible D a (fun w => dot w (q - target))
      · exact fun i hi h => good i (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      · intro i hi h₁ j hj h₂
        rw [← dot_mix]
        exact good (combine i j) (Finset.mem_union_right _ (Finset.mem_image₂.mpr
          ⟨i, Finset.mem_filter.mpr ⟨hi, h₁⟩, j, Finset.mem_filter.mpr ⟨hj, h₂⟩, rfl⟩))
    obtain ⟨t, ht⟩ := exists_t
    refine ⟨q + t • v, ?_, fun w hw => ?_⟩
    · apply Submodule.add_mem
      · exact Submodule.span_mono (show (↑G : Set (α → ℝ)) ⊆ ↑(insert v G) from
          fun _ h => Finset.mem_insert_of_mem h) hq
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    · rw [add_sub_right_comm]
      have he : dot w (q - target + t • v) = dot w (q - target) + t * a w := by
        simp only [dot, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          mul_left_comm (w _) t, Finset.sum_add_distrib, Finset.mul_sum]
      rw [he]
      exact ht w hw

/-- Finite separation specialized to selector values. A nonzero signed
annihilator with negative part supported on T is the only obstruction. -/
theorem separate (V : Submodule ℝ (α → ℝ)) (T : Finset α)
    (no : ∀ w, Kills V w Finset.univ → (∀ i, i ∉ T → 0 ≤ w i) → ∀ i, w i = 0) :
    ∃ p ∈ V, (∀ i ∈ T, p i = 0) ∧ ∀ i, i ∉ T → 1 ≤ p i := by
  have fg : V.FG := V.fg_top.mp Module.Finite.fg_top
  obtain ⟨G, hG⟩ := fg
  let target : α → ℝ := fun i => if i ∈ T then 0 else 1
  let C := fun w : α → ℝ => ∀ i, i ∉ T → 0 ≤ w i
  let e := fun i : α => (Pi.single i (1 : ℝ) : α → ℝ)
  let D := Finset.univ.image e ∪ T.image (fun i => -e i)
  have ex : ∃ p ∈ Submodule.span ℝ (↑G : Set (α → ℝ)), ∀ w ∈ D, 0 ≤ dot w (p - target) := by
    apply eliminate G target C
    · intro u v hu hv a b ha hb i hi
      exact add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))
    · intro w hw vanish
      apply funext
      apply no w _ hw
      rw [← hG]
      intro p hp
      change dot w p = 0
      induction hp using Submodule.span_induction with
      | mem x hx => exact vanish x hx
      | zero => simp [dot]
      | add x y _ _ hx hy =>
        simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
        rw [hx, hy, add_zero]
      | smul t x _ hx =>
        have eq : dot w (t • x) = t * dot w x := by
          simp only [dot, Pi.smul_apply, smul_eq_mul, mul_left_comm (w _) t, Finset.mul_sum]
        rw [eq, hx, mul_zero]
    · intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        intro j _
        by_cases h : j = i <;> simp [e, h]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        intro j hj
        have ne : j ≠ i := fun h => hj (h.symm ▸ hi)
        simp [e, ne]
  rw [hG] at ex
  obtain ⟨p, hp, good⟩ := ex
  have lo (i : α) : target i ≤ p i := by
    have h := good (e i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simpa [dot, e, Pi.single_apply, sub_nonneg] using h
  refine ⟨p, hp, ?_, fun i hi => by simpa [target, hi] using lo i⟩
  intro i hi
  have h := good (-e i) (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun j => -e j) hi))
  exact le_antisymm (by simpa [dot, e, Pi.single_apply, target, hi] using h)
    (by simpa [target, hi] using lo i)

theorem selector (split : Splits P k) {T : Finset α} (small : T.card < 2 ^ d) :
    ∃ p ∈ P.level (k * d), (∀ i ∈ T, p i = 0) ∧ ∀ i, i ∉ T → 1 ≤ p i :=
  separate _ T fun _ => no_signed_measure split small

/-- In one fixed layer, degree eight indicator tests suffice for every
target of at most 48 translation classes, since 48 < 2^6. -/
theorem selector48 (split : Splits P 8) {T : Finset α} (small : T.card ≤ 48) :
    ∃ p ∈ P.level 48, (∀ i ∈ T, p i = 0) ∧ ∀ i, i ∉ T → 1 ≤ p i :=
  selector (d := 6) split (small.trans_lt (by decide))

/-! Concrete total-degree filtration and the budget left for layer indicators. -/

variable {I : Type*}
open MvPolynomial

def evalLevel (points : α → I → ℝ) (n : ℕ) : Submodule ℝ (α → ℝ) where
  carrier := {f | ∃ p : MvPolynomial I ℝ, p.totalDegree ≤ n ∧ ∀ i, eval (points i) p = f i}
  zero_mem' := ⟨0, by simp, fun i => by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
    exact ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq),
      fun i => by simp only [map_add, ep, eq, Pi.add_apply]⟩
  smul_mem' := by
    rintro a f ⟨p, hp, ep⟩
    refine ⟨C a * p, (totalDegree_mul _ _).trans ?_, ?_⟩
    · simpa only [totalDegree_C, zero_add] using hp
    · intro i
      simp only [map_mul, eval_C, ep, Pi.smul_apply, smul_eq_mul]

def polynomials (points : α → I → ℝ) : Tests α where
  level := evalLevel points
  one := fun n => ⟨1, by simp, fun i => by simp⟩
  mono := by
    rintro m n h f ⟨p, hp, ep⟩
    exact ⟨p, hp.trans h, ep⟩
  mul := by
    rintro m n f g ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
    exact ⟨p * q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq),
      fun i => by simp only [map_mul, ep, eq, Pi.mul_apply]⟩

theorem polynomial_selector {points : α → I → ℝ} (split : Splits (polynomials points) k)
    {T : Finset α} (small : T.card < 2 ^ d) :
    ∃ p : MvPolynomial I ℝ, p.totalDegree ≤ k * d ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  obtain ⟨f, ⟨p, hp, ep⟩, zero, pos⟩ := selector split small
  exact ⟨p, hp, fun i hi => (ep i).trans (zero i hi), fun i hi => (pos i hi).trans_eq (ep i).symm⟩

/-- q is the number of fourth-order layers, s the number of target classes
in one layer, and t the degree of its indicator in fourth-order variables. -/
theorem layer_budget {q s t : ℕ} (pos : 0 < q) (size : q * s ≤ 48)
    (pairs : t ≤ q / 2) (group : t ≤ if q ≤ 24 then 8 else 9) :
    ∃ d : ℕ, s < 2 ^ d ∧ 4 * t + 8 * d ≤ 48 := by
  have bound (m : ℕ) (h : m ≤ q) : m * s ≤ 48 := (Nat.mul_le_mul_right _ h).trans size
  by_cases h₂ : q < 2
  · have := bound 1 pos
    exact ⟨6, by omega, by omega⟩
  by_cases h₄ : q < 4
  · have := bound 2 (by omega)
    exact ⟨5, by omega, by omega⟩
  by_cases h₇ : q < 7
  · have := bound 4 (by omega)
    exact ⟨4, by omega, by omega⟩
  by_cases h₁₃ : q < 13
  · have := bound 7 (by omega)
    exact ⟨3, by omega, by omega⟩
  split at group
  · have := bound 13 (by omega)
    exact ⟨2, by omega, by omega⟩
  · have := bound 25 (by omega)
    exact ⟨1, by omega, by omega⟩

theorem layer_selector48 {points : α → I → ℝ} (split : Splits (polynomials points) 8)
    {T : Finset α} {q t : ℕ} (pos : 0 < q) (size : q * T.card ≤ 48)
    (pairs : t ≤ q / 2) (group : t ≤ if q ≤ 24 then 8 else 9) :
    ∃ p : MvPolynomial I ℝ, 4 * t + p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  obtain ⟨d, small, budget⟩ := layer_budget pos size pairs group
  obtain ⟨p, hp, hz, ho⟩ := polynomial_selector split small
  exact ⟨p, by omega, hz, ho⟩

variable {β : Type*}

def fiberTargets (label : α → β) (b : β) (T : Finset α) : Finset {i // label i = b} :=
  Finset.univ.filter fun i => i.val ∈ T

/-- Combine all selected fourth-order layers. The finite-layer splitting,
orbit penalty and interpolation claims are explicit hypotheses. No sign or
size control of the interpolants outside those layers is needed. -/
theorem global_selector48 (points : α → I → ℝ) (T : Finset α)
    (label : α → β) (layers : Finset β) (targets : ∀ i ∈ T, label i ∈ layers)
    (size : ∀ b ∈ layers, layers.card * (fiberTargets label b T).card ≤ 48)
    (split : ∀ b ∈ layers, Splits (polynomials (fun i : {i // label i = b} => points i.val)) 8)
    {t : ℕ} (pairs : t ≤ layers.card / 2) (group : t ≤ if layers.card ≤ 24 then 8 else 9)
    (interpolate : ∀ b ∈ layers, ∃ q : MvPolynomial I ℝ, q.totalDegree ≤ 4 * t ∧
      ∀ i, label i ∈ layers → eval (points i) q = if label i = b then 1 else 0)
    (F : MvPolynomial I ℝ) (hF : F.totalDegree ≤ 48)
    (zero : ∀ i, label i ∈ layers → eval (points i) F = 0)
    (outside : ∀ i, label i ∉ layers → 0 < eval (points i) F) :
    ∃ p : MvPolynomial I ℝ, p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  have term (b : β) (hb : b ∈ layers) :
      ∃ q : MvPolynomial I ℝ, q.totalDegree ≤ 48 ∧ ∀ i, label i ∈ layers →
        (label i ≠ b → eval (points i) q = 0) ∧ (label i = b →
          (i ∈ T → eval (points i) q = 0) ∧ (i ∉ T → 1 ≤ eval (points i) q)) := by
    obtain ⟨p, hp, hz, ho⟩ := layer_selector48 (split b hb)
      (Finset.card_pos.mpr ⟨b, hb⟩) (size b hb) pairs group
    obtain ⟨q, hq, hval⟩ := interpolate b hb
    refine ⟨q * p, (totalDegree_mul _ _).trans (by omega), ?_⟩
    intro i hi
    rw [map_mul, hval i hi]
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    rw [ite_eq_left h, one_mul]
    exact ⟨fun hT => hz ⟨i, h⟩ (by simpa [fiberTargets] using hT),
      fun hT => ho ⟨i, h⟩ (by simpa [fiberTargets] using hT)⟩
  choose! q degree val using term
  let Q := ∑ b ∈ layers, q b
  have hQ : Q.totalDegree ≤ 48 := totalDegree_finsetSum_le degree
  have inside (i : α) (hi : label i ∈ layers) :
      (i ∈ T → eval (points i) Q = 0) ∧ (i ∉ T → 1 ≤ eval (points i) Q) := by
    unfold Q
    rw [map_sum, Finset.sum_eq_single_of_mem (label i) hi]
    · exact (val (label i) hi i hi).2 rfl
    · exact fun b hb h => (val b hb i hi).1 (Ne.symm h)
  let ratio (i : α) := (1 - eval (points i) Q) / eval (points i) F
  let M := ∑ i, |ratio i|
  have bound (i : α) : ratio i ≤ M :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |ratio j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨Q + C M * F, (totalDegree_add _ _).trans (max_le hQ
    ((totalDegree_mul _ _).trans (by simpa using hF))), ?_, ?_⟩
  · intro i hi
    have hin := targets i hi
    rw [map_add, map_mul, zero i hin, mul_zero, add_zero, (inside i hin).1 hi]
  · intro i hi
    rw [map_add, map_mul, eval_C]
    by_cases hin : label i ∈ layers
    · rw [zero i hin, mul_zero, add_zero]
      exact (inside i hin).2 hi
    · have h := (div_le_iff₀ (outside i hin)).mp (bound i)
      linarith only [h]

end
end PairLab.Splitting
