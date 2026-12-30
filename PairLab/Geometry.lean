module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Geometric rigidity of the orthogonal parent lattice for the lower bound.
Real coordinates are coefficients in the three orthogonal basis vectors.
The squared Euclidean length in these coordinates is `sqLength`.
-/

namespace PairLab.Geometry

abbrev Lattice := Fin 3 → ℤ
abbrev Space := Fin 3 → ℝ

def embed (v : Lattice) : Space := fun i => v i

theorem embed_sub (v w : Lattice) : embed (v - w) = embed v - embed w := by
  funext i
  simp [embed]

noncomputable def sqLength (g x : Space) : ℝ :=
  g 0 * (x 0) ^ 2 + g 1 * (x 1) ^ 2 + g 2 * (x 2) ^ 2

/-- Rational independence of the three diagonal entries of the Gram matrix. -/
def Independent (g : Space) : Prop :=
  ∀ a b c : ℚ, g 0 * a + g 1 * b + g 2 * c = 0 → a = 0 ∧ b = 0 ∧ c = 0

noncomputable def crystalGram : Space :=
  fun i => if i = 0 then 1 else if i = 1 then Real.sqrt 2 else Real.sqrt 3

unseal Nat.sqrt.iter in
private theorem irrational_sqrt_six : Irrational (Real.sqrt 6) := by decide

/-- Independence for the actual choice of weights, with no number theoretic hypotheses. -/
theorem crystalGram_independent : Independent crystalGram := by
  intro a b c h
  have heq : (a : ℝ) + Real.sqrt 2 * b + Real.sqrt 3 * c = 0 := by
    simpa [crystalGram] using h
  have h3 : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
  have hb : b = 0 ∨ c = 0 := by
    by_contra! hn
    have hbc : 2 * b * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hn.1) hn.2
    apply (irrational_sqrt_six.ratCast_mul hbc).ne_rat (a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2)
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hsq : (Real.sqrt 2 * b + Real.sqrt 3 * c) ^ 2 = (-(a : ℝ)) ^ 2 := by
      congr 1
      linarith only [heq]
    push_cast
    rw [h6]
    linear_combination hsq - (b : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      - (c : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases hb with rfl | rfl
  · have hc : c = 0 := by
      by_contra hc
      apply (h3.mul_ratCast hc).ne_rat (-a)
      push_cast
      simp only [Rat.cast_zero, mul_zero, add_zero] at heq
      linarith only [heq]
    subst c
    simpa using heq
  · have hb : b = 0 := by
      by_contra hb
      apply (irrational_sqrt_two.mul_ratCast hb).ne_rat (-a)
      push_cast
      simp only [Rat.cast_zero, mul_zero, add_zero] at heq
      linarith only [heq]
    subst b
    simpa using heq

theorem axes_of_equal_length {g : Space} (hg : Independent g) {x y : Lattice}
    (h : sqLength g (embed x) = sqLength g (embed y)) :
    ∀ i, x i ^ 2 = y i ^ 2 := by
  let d (i : Fin 3) := (x i : ℚ) ^ 2 - (y i : ℚ) ^ 2
  have hd : g 0 * d 0 + g 1 * d 1 + g 2 * d 2 = 0 := by
    unfold d
    push_cast
    unfold sqLength embed at h
    linear_combination h
  obtain ⟨h0, h1, h2⟩ := hg _ _ _ hd
  intro i
  have hdi : d i = 0 := by fin_cases i <;> assumption
  exact_mod_cast sub_eq_zero.mp hdi

/-- The sign is global for all labels on one axis, even if labels repeat. -/
theorem line_rigidity {ι : Type*} (x y : ι → ℤ)
    (h : ∀ i j, (x i - x j) ^ 2 = (y i - y j) ^ 2) :
    ∃ e t : ℤ, (e = 1 ∨ e = -1) ∧ ∀ i, y i = e * x i + t := by
  by_cases hn : Nonempty ι
  · obtain ⟨a⟩ := hn
    by_cases hs : ∀ i, x i - x a = y i - y a
    · refine ⟨1, y a - x a, Or.inl rfl, ?_⟩
      intro i
      have := hs i
      omega
    · push Not at hs
      obtain ⟨b, hb⟩ := hs
      have hba := (sq_eq_sq_iff_eq_or_eq_neg.mp (h b a)).resolve_left hb
      refine ⟨-1, y a + x a, Or.inr rfl, ?_⟩
      intro i
      have hia := sq_eq_sq_iff_eq_or_eq_neg.mp (h i a)
      have hib := sq_eq_sq_iff_eq_or_eq_neg.mp (h i b)
      omega
  · exact ⟨1, 0, Or.inl rfl, fun i => (hn ⟨i⟩).elim⟩

def Signs (e : Lattice) : Prop := ∀ k, e k = 1 ∨ e k = -1

/-- Ordered distance tables. No affine spanning or genericity assumption on the labels. -/
theorem table_rigidity {ι : Type*} {g : Space} (hg : Independent g)
    (x y : ι → Lattice)
    (h : ∀ i j, sqLength g (embed (x i - x j)) = sqLength g (embed (y i - y j))) :
    ∃ e t : Lattice, Signs e ∧ ∀ i k, y i k = e k * x i k + t k := by
  have hline (k : Fin 3) := line_rigidity (fun i => x i k) (fun i => y i k)
    (fun i j => axes_of_equal_length hg (h i j) k)
  choose e t he ht using hline
  exact ⟨e, t, he, fun i k => ht k i⟩

/-- Two realizations of an ordered table agree on all three signs and the shift
if each input coordinate takes at least two distinct values. -/
theorem table_action_unique {ι : Type*} {x y : ι → Lattice}
    (hv : ∀ k, ∃ i j, x i k ≠ x j k) {e t e' t' : Lattice}
    (h : ∀ i k, y i k = e k * x i k + t k)
    (h' : ∀ i k, y i k = e' k * x i k + t' k) : e = e' ∧ t = t' := by
  have he : e = e' := by
    funext k
    obtain ⟨i, j, hij⟩ := hv k
    apply mul_right_cancel₀ (sub_ne_zero.mpr hij)
    linear_combination h' i k - h i k - h' j k + h j k
  subst e'
  refine ⟨rfl, ?_⟩
  funext k
  obtain ⟨i, _, _⟩ := hv k
  exact add_left_cancel ((h i k).symm.trans (h' i k))

def FullDifferences {ι : Type*} (x : ι → Lattice) : Prop :=
  ∀ v : Lattice, ∃ i j, x i - x j = v

/-- A rigid map taking a full-difference pattern into lattice points is a signed
diagonal map on the entire real ambient space with integral translation. -/
theorem rigid_map {ι : Type*} {g : Space} (hg : Independent g) (x y : ι → Lattice)
    (hx : FullDifferences x) (O : Space →ₗ[ℝ] Space) (u : Space)
    (hO : ∀ v, sqLength g (O v) = sqLength g v)
    (hmap : ∀ i, O (embed (x i)) + u = embed (y i)) :
    ∃ e t : Lattice, Signs e ∧ u = embed t ∧
      ∀ (v : Space) (k : Fin 3), O v k = (e k : ℝ) * v k := by
  have hdiff (i j : ι) : O (embed (x i - x j)) = embed (y i - y j) := by
    rw [embed_sub, map_sub, embed_sub, ← hmap, ← hmap, add_sub_add_right_eq_sub]
  obtain ⟨e, t, he, ht⟩ := table_rigidity hg x y (fun i j => by
    rw [← hdiff, hO])
  have hlattice (v : Lattice) (k : Fin 3) : O (embed v) k = (e k : ℝ) * (v k : ℝ) := by
    obtain ⟨i, j, rfl⟩ := hx v
    rw [hdiff]
    simp only [embed, Pi.sub_apply, ht]
    push_cast
    ring
  refine ⟨e, t, he, ?_, ?_⟩
  · obtain ⟨i, _, _⟩ := hx 0
    funext k
    have hi := congrFun (hmap i) k
    rw [Pi.add_apply, hlattice] at hi
    simp only [embed, ht, Int.cast_add, Int.cast_mul] at hi
    exact add_left_cancel hi
  · intro v k
    have haxis (j : Fin 3) :
        O (fun i => if j = i then 1 else 0) k = (e k : ℝ) * (if j = k then 1 else 0) := by
      have hunit : embed (fun i => if j = i then 1 else 0) =
          (fun i => if j = i then 1 else 0) := by
        funext i
        simp [embed]
      simpa [hunit] using hlattice (fun i => if j = i then 1 else 0) k
    conv_lhs => rw [pi_eq_sum_univ v, map_sum]
    simp [map_smul, Finset.sum_apply, haxis, mul_comm]

/-! ## Finite translations and periodic lifting -/

/-- Sum the elements of the set before and after translation. -/
theorem shift_annihilated {G : Type*} [AddCommGroup G] (S : Finset G) (v : G)
    (h : ∀ x ∈ S, x + v ∈ S) : S.card • v = 0 := by
  classical
  have hinj : Function.Injective (fun x : G => x + v) := fun _ _ => add_right_cancel
  have him : S.image (fun x => x + v) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact h x hx
    · rw [Finset.card_image_of_injective _ hinj]
  have heq : (∑ x ∈ S, (x + v)) = ∑ x ∈ S, x := by
    calc
      _ = ∑ x ∈ S.image (fun x => x + v), x := (Finset.sum_image hinj.injOn).symm
      _ = _ := by rw [him]
  rw [Finset.sum_add_distrib, Finset.sum_const] at heq
  exact add_left_cancel (heq.trans (add_zero _).symm)

/-- A nonempty proper private scalar support in prime order cannot shift. -/
theorem private_shift_zero {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    (h₁ : S.Nonempty) (h₂ : S ≠ Finset.univ) (v : ZMod p)
    (h : ∀ x ∈ S, x + v ∈ S) : v = 0 := by
  have hc : S.card < p := by
    simpa [ZMod.card] using (Finset.card_lt_iff_ne_univ S).mpr h₂
  have hn : (S.card : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le.mpr hc) (Nat.le_of_dvd (Finset.card_pos.mpr h₁)
      ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hv := shift_annihilated S v h
  rw [nsmul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hn

abbrev Layer (p : ℕ) := Fin 3 → ZMod p

theorem selector_shift_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (S : Finset (Layer p)) (hc : S.card = 32) (v : Layer p)
    (h : ∀ x ∈ S, x + v ∈ S) : v = 0 := by
  have hn : (S.card : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rw [hc] at hd
    have hd2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from hd)
    exact (not_le.mpr hp2) (Nat.le_of_dvd (by decide) hd2)
  funext k
  have hv := congrFun (shift_annihilated S v h) k
  rw [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hv
  exact (mul_eq_zero.mp hv).resolve_left hn

/-- More than half of a finite abelian group realizes every difference. -/
theorem dense_differences {G : Type*} [AddCommGroup G] [Fintype G] (S : Finset G)
    (h : Fintype.card G < 2 * S.card) (v : G) : ∃ x ∈ S, x + v ∈ S := by
  classical
  let T := S.image (fun x => x + v)
  have hc : T.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ => add_right_cancel)
  have hi : 0 < (S ∩ T).card := by
    have := Finset.card_union_add_card_inter S T
    have := Finset.card_le_univ (S ∪ T)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hi
  obtain ⟨hyS, hyT⟩ := Finset.mem_inter.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
  exact ⟨x, hx, hyS⟩

def reduce (p : ℕ) (v : Lattice) : Layer p := fun k => v k

theorem reduce_add (p : ℕ) (v w : Lattice) :
    reduce p (v + w) = reduce p v + reduce p w := by
  funext k
  simp [reduce]

theorem reduce_mul (p : ℕ) (v w : Lattice) :
    reduce p (v * w) = reduce p v * reduce p w := by
  funext k
  simp [reduce]

theorem reduce_surjective (p : ℕ) [NeZero p] : Function.Surjective (reduce p) := by
  intro v
  refine ⟨fun k => ((v k).val : ℤ), ?_⟩
  funext k
  simp [reduce]

/-- An exceptional layer is a residue class with at least one missing point. -/
def Exceptional {p : ℕ} (S : Finset (Layer p)) (X : Set Lattice) : Prop :=
  ∀ c, c ∈ S ↔ ∃ v, reduce p v = c ∧ v ∉ X

theorem full_differences_of_layers {p : ℕ} [NeZero p] (hp : 17 ≤ p)
    {S : Finset (Layer p)} (hc : S.card = 32) {X : Set Lattice}
    (hX : Exceptional S X) : FullDifferences (fun x : X => x.val) := by
  classical
  have hl : 64 < Fintype.card (Layer p) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact lt_of_lt_of_le (by decide : 64 < 17 ^ 3) (Nat.pow_le_pow_left hp 3)
  have hd : Fintype.card (Layer p) < 2 * Sᶜ.card := by
    rw [Finset.card_compl]
    omega
  have hfull (w : Lattice) (hw : reduce p w ∈ Sᶜ) : w ∈ X := by
    by_contra hn
    exact Finset.mem_compl.mp hw ((hX _).mpr ⟨w, rfl, hn⟩)
  intro v
  obtain ⟨c, hc₀, hc₁⟩ := dense_differences Sᶜ hd (reduce p v)
  obtain ⟨w, rfl⟩ := reduce_surjective p c
  refine ⟨⟨w + v, hfull _ (by rw [reduce_add]; exact hc₁)⟩, ⟨w, hfull _ hc₀⟩, ?_⟩
  exact add_sub_cancel_left w v

/-! ## The concrete exceptional layers -/

abbrev Triple := ℤ × ℤ × ℤ

/-- Six choices of ordered axes for a fixed pair of signs. -/
def firstLayers (s t : ℤ) : Finset Triple :=
  {(2*s,t,0), (2*s,0,t), (t,2*s,0), (0,2*s,t), (t,0,2*s), (0,t,2*s)}

def layerCodes : Finset Triple :=
  firstLayers 1 1 ∪ firstLayers 1 (-1) ∪ firstLayers (-1) 1 ∪ firstLayers (-1) (-1) ∪
    {(1,0,0), (-1,0,0), (2,0,0), (-2,0,0), (3,0,0), (-3,0,0), (4,0,0), (-4,0,0)}

def point (a : Triple) : Lattice :=
  fun k => if k = 0 then a.1 else if k = 1 then a.2.1 else a.2.2

def selector (p : ℕ) : Finset (Layer p) := layerCodes.image (fun a => reduce p (point a))

theorem layerCodes_card : layerCodes.card = 32 := by decide

private theorem code_bounds : ∀ a ∈ layerCodes,
    a.1.natAbs ≤ 4 ∧ a.2.1.natAbs ≤ 4 ∧ a.2.2.natAbs ≤ 4 := by decide

private theorem small_cast_inj {p : ℕ} (hp : 17 ≤ p) {a b : ℤ}
    (ha : a.natAbs ≤ 4) (hb : b.natAbs ≤ 4) (h : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem selector_card {p : ℕ} (hp : 17 ≤ p) : (selector p).card = 32 := by
  unfold selector
  rw [Finset.card_image_of_injOn, layerCodes_card]
  intro a ha b hb h
  obtain ⟨ha₀, ha₁, ha₂⟩ := code_bounds a ha
  obtain ⟨hb₀, hb₁, hb₂⟩ := code_bounds b hb
  exact Prod.ext (small_cast_inj hp ha₀ hb₀ (congrFun h 0))
    (Prod.ext (small_cast_inj hp ha₁ hb₁ (congrFun h 1))
      (small_cast_inj hp ha₂ hb₂ (congrFun h 2)))

set_option maxHeartbeats 1000000 in
private theorem code_flips :
    ∀ a ∈ ({1,-1} : Finset ℤ), ∀ b ∈ ({1,-1} : Finset ℤ), ∀ c ∈ ({1,-1} : Finset ℤ),
      ∀ x ∈ layerCodes, (a*x.1,b*x.2.1,c*x.2.2) ∈ layerCodes := by decide

theorem selector_flips {p : ℕ} {e : Lattice} (he : Signs e) {c : Layer p}
    (hc : c ∈ selector p) : reduce p e * c ∈ selector p := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  have hm (k) : e k ∈ ({1,-1} : Finset ℤ) := by simpa using he k
  refine Finset.mem_image.mpr ⟨_, code_flips _ (hm 0) _ (hm 1) _ (hm 2) x hx, ?_⟩
  rw [← reduce_mul]
  apply congrArg (reduce p)
  funext k
  fin_cases k <;> rfl

theorem selector_not_periodic {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    (v : Layer p) (hv : v ≠ 0) : ∃ c ∈ selector p, c + v ∉ selector p := by
  by_contra! h
  exact hv (selector_shift_zero (by omega) (selector p) (selector_card hp) v h)

private theorem sign_twice {e : Lattice} (he : Signs e) (x : Lattice) :
    e * (e * x) = x := by
  funext k
  rcases he k with h | h <;> simp [h]

private theorem sign_twice_mod {p : ℕ} {e : Lattice} (he : Signs e) (c : Layer p) :
    reduce p e * (reduce p e * c) = c := by
  funext k
  rcases he k with h | h <;> simp [reduce, h]

theorem zero_layer_shift_of_registration {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {X Y : Set Lattice} (hX : Exceptional (selector p) X) (hY : Exceptional (selector p) Y)
    {e t : Lattice} (he : Signs e) (hreg : ∀ v, v ∈ X ↔ e * v + t ∈ Y) :
    reduce p t = 0 := by
  apply selector_shift_zero (by omega) (selector p) (selector_card hp)
  intro c hc
  obtain ⟨v, hv, hmiss⟩ := (hX _).mp (selector_flips he hc)
  refine (hY _).mpr ⟨e * v + t, ?_, fun hm => hmiss ((hreg _).mpr hm)⟩
  rw [reduce_add, reduce_mul, hv, sign_twice_mod he]

theorem embed_injective : Function.Injective embed := by
  intro v w h
  funext k
  exact Int.cast_injective (α := ℝ) (congrFun h k)

/-- Main geometric reduction. Once both patterns have exactly the prescribed exceptional
layers, a congruence must register their lattice coordinates by one of the eight signs
and a lattice translation whose selector residue vanishes. -/
theorem crystal_registration {p : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    {X Y : Set Lattice} (hX : Exceptional (selector p) X) (hY : Exceptional (selector p) Y)
    (O : Space →ₗ[ℝ] Space) (u : Space)
    (hO : ∀ v, sqLength crystalGram (O v) = sqLength crystalGram v)
    (hsets : (fun v => O (embed v) + u) '' X = embed '' Y) :
    ∃ e t : Lattice, Signs e ∧ u = embed t ∧
      (∀ (v : Space) (k : Fin 3), O v k = (e k : ℝ) * v k) ∧
      reduce p t = 0 ∧ ∀ v, v ∈ X ↔ e * v + t ∈ Y := by
  have hy (x : X) : ∃ y : Lattice, O (embed x.val) + u = embed y := by
    have hm : O (embed x.val) + u ∈ embed '' Y := by
      rw [← hsets]
      exact ⟨x.val, x.property, rfl⟩
    obtain ⟨y, _, h⟩ := hm
    exact ⟨y, h.symm⟩
  choose y hy using hy
  obtain ⟨e, t, he, hu, ho⟩ := rigid_map crystalGram_independent
    (fun x : X => x.val) y (full_differences_of_layers hp (selector_card hp) hX) O u hO hy
  have hact (v : Lattice) : O (embed v) + u = embed (e * v + t) := by
    funext k
    rw [Pi.add_apply, ho, hu]
    simp [embed]
  have hreg (v : Lattice) : v ∈ X ↔ e * v + t ∈ Y := by
    constructor
    · intro hv
      have hm : embed (e * v + t) ∈ embed '' Y := by
        rw [← hsets]
        exact ⟨v, hv, hact v⟩
      obtain ⟨w, hw, h⟩ := hm
      exact embed_injective h ▸ hw
    · intro hv
      have hm : embed (e * v + t) ∈ (fun w => O (embed w) + u) '' X := by
        rw [hsets]
        exact ⟨_, hv, rfl⟩
      obtain ⟨w, hw, h⟩ := hm
      have heq : e * w = e * v :=
        add_right_cancel (embed_injective ((hact w).symm.trans h))
      have hwv : w = v := by
        simpa only [sign_twice he] using congrArg (fun z => e * z) heq
      exact hwv ▸ hw
  exact ⟨e, t, he, hu, ho, zero_layer_shift_of_registration hp hX hY he hreg, hreg⟩

end PairLab.Geometry
