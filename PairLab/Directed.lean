module

public import PairLab.TorusChoice

@[expose] public section

/-! Reconstruction from real-space directed counts. The first site anchors
the tuple and the other seven offsets are ordered. Zero offsets and repeated
sites are allowed. No phase or Fourier data are required as input. -/

namespace PairLab.Directed
open Spectrum Correlations Slice TransClass
open scoped Classical
noncomputable section

variable {G U W : Type} [AddCommGroup G] [AddCommGroup U]

/-- Each anchor contributes once if all requested sites are occupied. -/
def count {n : ℕ} (S : Finset U) (d : Fin n → U) : ℕ :=
  (S.filter fun x => ∀ j, x + d j ∈ S).card

def Same (S T : Finset U) : Prop :=
  ∀ n : ℕ, n ≤ 7 → ∀ d : Fin n → U, count S d = count T d

def Translate (S T : Finset U) : Prop :=
  ∃ t : U, ∀ x, x ∈ S ↔ x + t ∈ T

theorem Translate.same {S T : Finset U} (h : Translate S T) : Same S T := by
  obtain ⟨t, ht⟩ := h
  intro n _ d
  unfold count
  refine Finset.card_bij' (fun x _ => x + t) (fun x _ => x - t) ?_ ?_
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _)
  · intro x hx
    obtain ⟨hx, hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(ht x).mp hx, fun j => by
      rw [add_right_comm, ← ht]; exact hz j⟩
  · intro x hx
    obtain ⟨hx, hz⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨by rwa [ht, sub_add_cancel], fun j => by
      rw [ht, add_right_comm, sub_add_cancel]; exact hz j⟩

theorem same_of_eight {S T : Finset U} (h : ∀ d : Fin 7 → U, count S d = count T d) :
    Same S T := by
  intro n hn d
  let e (i : Fin 7) := if hi : i.val < n then d ⟨i.val, hi⟩ else 0
  have eq (A : Finset U) : count A d = count A e := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro x hx
    constructor
    · intro all j
      unfold e
      split
      · exact all _
      · rwa [add_zero]
    · intro all j
      simpa only [e, dite_eq_left j.isLt] using all ⟨j.val, j.isLt.trans_le hn⟩
  rw [eq, eq T, h]

section FiniteGroup
variable [Fintype G]

theorem products {f g : G → ℚ}
    (h : ∀ n : ℕ, n ≤ 7 → ∀ d : Fin n → G, corr f d = corr g d) :
    EqualProducts f g 8 := by
  intro n hn u hu
  have he (d : Fin n → G) : unanchored f d = unanchored g d := by
    cases n with
    | zero => simp [unanchored]
    | succ k => rw [anchor, anchor]; exact h k (by omega) _
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [← fourier_identity f u hu, ← fourier_identity g u hu]
  simp only [he]

/-- Equality of products for all shorter lengths handles the zero
frequency created by an affine change of the signal. -/
private theorem affine_products {f g : G → ℚ} (h : EqualProducts f g 8) (a b : ℚ) :
    EqualProducts (fun x => a * f x + b) (fun x => a * g x + b) 8 := by
  have he : fourier f 0 = fourier g 0 := by
    simpa using h.on (fun _ : Unit => (0 : Dual G)) (by simp) (by simp)
  have eval (q : G → ℚ) (u : Dual G) :
      fourier (fun x => a * q x + b) u = (a : ℂ) * fourier q u + b * (∑ x, u x) := by
    simp only [fourier, hat, Rat.cast_add, Rat.cast_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  intro n hn u hz
  let T := Finset.univ.filter fun i => u i ≠ 0
  have small : Fintype.card T ≤ 8 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hn)
  have hu : (∑ i : T, u i.val) = 0 := by
    rw [Finset.sum_coe_sort]
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ T) ?_) hz
    intro i _ hi
    by_contra ne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)
  have hp : (∏ i ∈ T, fourier f (u i)) = ∏ i ∈ T, fourier g (u i) := by
    rw [← Finset.prod_coe_sort T (fun i => fourier f (u i)),
      ← Finset.prod_coe_sort T (fun i => fourier g (u i))]
    exact h.on _ small hu
  have hnz (q : G → ℚ) :
      (∏ i ∈ T, fourier (fun x => a * q x + b) (u i)) =
      (∏ _i ∈ T, (a : ℂ)) * (∏ i ∈ T, fourier q (u i)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [eval, AddChar.sum_eq_zero_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2,
      mul_zero, add_zero]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => u i ≠ 0)
        (fun i => fourier (fun x => a * f x + b) (u i)),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => u i ≠ 0)
        (fun i => fourier (fun x => a * g x + b) (u i))]
  apply congrArg₂ (· * ·)
  · exact (hnz f).trans ((congrArg ((∏ _i ∈ T, (a : ℂ)) * ·) hp).trans (hnz g).symm)
  · apply Finset.prod_congr rfl
    intro i hi
    have h0 := not_not.mp (Finset.mem_filter.mp hi).2
    rw [eval, eval, h0, he]

theorem binary (thin : Thin (Dual G)) {f g : G → ℚ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1)
    (h : ∀ n : ℕ, n ≤ 7 → ∀ d : Fin n → G, corr f d = corr g d) :
    ∃ t, ∀ x, f x = g (x + t) := by
  have spin (p : G → ℚ) (hp : ∀ x, p x = 0 ∨ p x = 1) :
      Spin (fun x => 2 * p x + -1) := by
    intro x
    rcases hp x with hx | hx <;> norm_num [hx]
  obtain ⟨t, ht⟩ := reconstruct thin (spin f hf) (spin g hg) (affine_products (products h) 2 (-1))
  refine ⟨t, fun x => ?_⟩
  have he : 2 * g (x + t) + -1 = 2 * f x + -1 := congrFun ht x
  linarith

private def indicator (S : Finset G) (x : G) : ℚ := if x ∈ S then 1 else 0

private theorem corr_indicator {n : ℕ} (S : Finset G) (d : Fin n → G) :
    corr (indicator S) d = (count S d : ℚ) := by
  rw [corr, count, Finset.natCast_card_filter, ← Finset.sum_subset (Finset.subset_univ S)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [show indicator S x = 1 from ite_eq_left hx, one_mul]
    split
    · next all => exact Finset.prod_eq_one fun j _ => ite_eq_left (all j)
    · next hn =>
      obtain ⟨j, hj⟩ := not_forall.mp hn
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  · intro x _ hx
    rw [show indicator S x = 0 from ite_eq_right hx, zero_mul]

theorem finite (thin : Thin (Dual G)) {S T : Finset G} (h : Same S T) : Translate S T := by
  have bits (A : Finset G) (x : G) : indicator A x = 0 ∨ indicator A x = 1 := by
    unfold indicator
    split <;> simp
  obtain ⟨t, ht⟩ := binary thin (bits S) (bits T) (fun n hn d => by
    rw [corr_indicator, corr_indicator, h n hn d])
  refine ⟨t, fun x => ?_⟩
  simpa [indicator] using (congrArg (· = (1 : ℚ)) (ht x)).to_iff

theorem generated_by_three (u : Fin 3 → G)
    (gen : ∀ x, ∃ c : Fin 3 → ℤ, (∑ i, c i • u i) = x) (S T : Finset G) :
    (∀ d : Fin 7 → G, count S d = count T d) ↔ Translate S T :=
  ⟨fun h => finite (Extend.dual_rank_three u gen) (same_of_eight h), fun ht => ht.same 7 le_rfl⟩

end FiniteGroup

/-! Transport directed counts by the finite list of ordered differences. -/

def offsets {n : ℕ} (ι : W → U) (w : Fin n → W × W) (j : Fin n) :=
  ι (w j).1 - ι (w j).2

theorem transport_count {ι : W → U} {c : W → G} (inj : Function.Injective ι)
    (faith : Faithful ι c) (S : Finset W) {n : ℕ} (w : Fin n → W × W) :
    count (S.image c) (offsets c w) = count (S.image ι) (offsets ι w) := by
  simp only [count, Finset.filter_image, Finset.card_image_of_injective _ inj,
    Finset.card_image_of_injective _ (TransClass.injective inj faith)]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  apply forall_congr'
  intro j
  rw [Finset.mem_image, Finset.mem_image]
  apply exists_congr
  intro k
  exact and_congr_right fun _ => by
    rw [← sub_eq_iff_eq_add', ← sub_eq_iff_eq_add']
    exact faith k i (w j).1 (w j).2

theorem absent {c : W → G} (S : Finset W) {n : ℕ} {d : Fin n → G} {j : Fin n}
    (miss : ¬ ∃ a : W × W, c a.1 - c a.2 = d j) : count (S.image c) d = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hd j)
  exact miss ⟨(b, a), sub_eq_iff_eq_add'.mpr hb⟩

theorem compressed [Fintype G] (thin : Thin (Dual G)) {ι : W → U} {c : W → G}
    (inj : Function.Injective ι) (faith : Faithful ι c) {S T : Finset W}
    (h : ∀ w : Fin 7 → W × W,
      count (S.image ι) (offsets ι w) = count (T.image ι) (offsets ι w)) :
    Translate (S.image ι) (T.image ι) := by
  apply (key_iff ι S T).mp
  rw [key_iff_compressed faith, key_iff]
  apply finite thin
  apply same_of_eight
  intro d
  by_cases all : ∀ j, ∃ a : W × W, c a.1 - c a.2 = d j
  · choose w hw using all
    have eq : d = offsets c w := funext fun j => (hw j).symm
    rw [eq, transport_count inj faith, transport_count inj faith, h]
  · obtain ⟨j, miss⟩ := not_forall.mp all
    rw [absent S miss, absent T miss]

open Compression
local instance (priority := high) : DecidableEq Torus := fun a b => Classical.propDecidable (a = b)

/-- Finite observation list: for W in the three-torus, only offsets
labelled by W − W are needed to compare two occupancies of W. -/
theorem torus_list (W : Finset Torus) (S T : Finset W) :
    (∀ w : Fin 7 → W × W,
      count (S.image Subtype.val) (offsets Subtype.val w) =
      count (T.image Subtype.val) (offsets Subtype.val w)) ↔
    Translate (S.image Subtype.val) (T.image Subtype.val) := by
  obtain ⟨N, hN, c, hc, _, _⟩ := TransClass.torus W
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨fun h => compressed (S := S) (T := T) (ι := Subtype.val) (c := c)
      (Extend.dual_cube N) Subtype.val_injective hc h,
    fun ht w => ht.same 7 le_rfl _⟩

/-- Arbitrary finite subsets of the three-dimensional real torus.
Neither the cardinality nor a common denominator is assumed. -/
theorem torus (S T : Finset Torus) :
    (∀ d : Fin 7 → Torus, count S d = count T d) ↔ Translate S T := by
  refine ⟨fun h => ?_, fun ht => ht.same 7 le_rfl⟩
  let W := S ∪ T
  have lift (A : Finset Torus) (sub : A ⊆ W) : ∃ U : Finset W, U.image Subtype.val = A := by
    refine ⟨Finset.univ.filter (fun x : W => x.val ∈ A), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      exact Finset.mem_image.mpr
        ⟨⟨x, sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  obtain ⟨S', hS⟩ := lift S Finset.subset_union_left
  obtain ⟨T', hT⟩ := lift T Finset.subset_union_right
  have sing := torus_list W S' T'
  rw [hS, hT] at sing
  exact sing.mp (fun _ => h _)

/-- Counting translates of a set of distinct sites, including the anchor. -/
def placements (S D : Finset U) : ℕ :=
  (S.filter fun x => ∀ v ∈ D, x + v ∈ S).card

theorem count_as_set (S : Finset U) (d : Fin 7 → U) :
    count S d = placements S (insert 0 (Finset.univ.image d)) := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x hx
  simp [hx]

theorem same_of_distinct {S T : Finset U}
    (h : ∀ D : Finset U, 0 ∈ D → D.card ≤ 8 → placements S D = placements T D) :
    Same S T := by
  apply same_of_eight
  intro d
  rw [count_as_set, count_as_set]
  apply h _ (Finset.mem_insert_self ..)
  have le : (Finset.univ.image d).card ≤ 7 := Finset.card_image_le.trans (by simp)
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ le)

/-- Equivalently, no repetitions are needed if all orders up to eight
are available. The empty pattern is also covered. -/
theorem torus_distinct (S T : Finset Torus) :
    (∀ D : Finset Torus, 0 ∈ D → D.card ≤ 8 → placements S D = placements T D) ↔
    Translate S T := by
  refine ⟨fun h => (torus S T).mp (same_of_distinct h 7 le_rfl), ?_⟩
  rintro ⟨t, ht⟩ D _ _
  unfold placements
  refine Finset.card_bij' (fun x _ => x + t) (fun x _ => x - t) ?_ ?_
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _)
  · intro x hx
    obtain ⟨hx, hv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(ht x).mp hx, fun v h => by
      rw [add_right_comm, ← ht]; exact hv _ h⟩
  · intro x hx
    obtain ⟨hx, hv⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨by rwa [ht, sub_add_cancel], fun v h => by
      rw [ht, add_right_comm, sub_add_cancel]; exact hv _ h⟩

end
end PairLab.Directed
