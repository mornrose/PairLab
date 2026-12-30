module

public import PairLab.Layer
public import PairLab.Double
public import PairLab.Characters
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
Ordered spatial correlations of orders one through four. The first
point is the translation variable. The remaining zero to three offsets
are labelled independently, so repetitions and zero offsets are allowed.
Labels need not belong to the finite group used for Fourier analysis.
-/

namespace PairLab.Correlations
open Spectrum Slice Degree MvPolynomial
open scoped Classical
noncomputable section

variable {G D H U α : Type} [AddCommGroup G] [Fintype G]

structure Label (D : Type) where
  n : Fin 4
  offset : Fin n.val → D

instance [Fintype D] : Fintype (Label D) :=
  Fintype.ofEquiv (Σ n : Fin 4, Fin n.val → D)
    ⟨fun d => ⟨d.1, d.2⟩, fun d => ⟨d.n, d.offset⟩, fun _ => rfl, fun _ => rfl⟩

instance [Group H] [MulAction H D] : MulAction H (Label D) where
  smul h v := ⟨v.n, fun i => h • v.offset i⟩
  one_smul v := by change Label.mk v.n (fun i => (1 : H) • v.offset i) = v; simp
  mul_smul h k v := by
    change Label.mk v.n (fun i => (h*k) • v.offset i) =
      Label.mk v.n (fun i => h • k • v.offset i)
    simp only [mul_smul]

def corr {n : ℕ} (f : G → ℚ) (d : Fin n → G) : ℚ :=
  ∑ t, f t * ∏ j, f (t + d j)

def labelled (a : D → G) (f : G → ℚ) (w : Label D) : ℝ :=
  corr f (a ∘ w.offset)

def table (f : G → ℚ) : Label G → ℝ := labelled id f

theorem labelled_eq (a : D → G) (f : G → ℚ) (w : Label D) :
    labelled a f w = ∑ t, (f t : ℝ) * ∏ j, (f (t + a (w.offset j)) : ℝ) := by
  simp only [labelled, corr, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, Function.comp_apply]

theorem translation (a : D → G) (f : G → ℚ) (s : G) :
    labelled a (fun x => f (x+s)) = labelled a f := by
  funext w
  rw [labelled_eq, labelled_eq]
  apply Fintype.sum_equiv (Equiv.addRight s)
  intro t
  simp only [Equiv.coe_addRight, add_right_comm t _ s]

theorem equivariant [Group H] [DistribMulAction H G] (h : H) (f : G → ℚ) :
    table (fun x => f (h⁻¹ • x)) =
      Characters.act h (table f) := by
  funext w
  unfold table
  change labelled id (fun t => f (h⁻¹ • t)) w = labelled id f (h⁻¹ • w)
  rw [labelled_eq, labelled_eq]
  apply Fintype.sum_equiv (MulAction.toPerm h⁻¹)
  intro t
  simp only [id_eq, smul_add]
  rfl

def relabel (σ : D ≃ D) : Label D ≃ Label D where
  toFun w := ⟨w.n, σ ∘ w.offset⟩
  invFun w := ⟨w.n, σ.symm ∘ w.offset⟩
  left_inv w := by simp [Function.comp_def]
  right_inv w := by simp [Function.comp_def]

theorem automorphism (σ : G ≃+ G) (f : G → ℚ) :
    table (f ∘ σ) = table f ∘ relabel σ.toEquiv := by
  funext w
  change labelled id (f ∘ σ) w = labelled id f (relabel σ.toEquiv w)
  rw [labelled_eq, labelled_eq]
  apply Fintype.sum_equiv σ.toEquiv
  intro t
  simp only [Function.comp_apply, id_eq, map_add]
  rfl

/-! ## A real polynomial for every entry -/

def matrix (a : D → G) (P : G → Poly U) (w : Label D) : Poly U :=
  ∑ t, P t * ∏ j, P (t + a (w.offset j))

theorem matrix_degree (a : D → G) {P : G → Poly U} (hp : ∀ t, (P t).totalDegree ≤ 1)
    (w : Label D) : (matrix a P w).totalDegree ≤ 4 := by
  apply totalDegree_finsetSum_le
  intro t _
  refine (totalDegree_mul _ _).trans ?_
  have h : (∏ j, P (t + a (w.offset j))).totalDegree ≤ w.n.val := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hp (t + a (w.offset j))
  have := hp t
  have := w.n.isLt
  omega

theorem polynomials (a : D → G) (p : α → U → ℝ) (f : α → G → ℚ)
    (hr : ∀ x, Read p 1 (fun i => (f i x : ℂ))) :
    ∃ C : Label D → Poly U, (∀ w, (C w).totalDegree ≤ 4) ∧
      ∀ i, GroupLayers.read C (p i) = labelled a (f i) := by
  have each (x : G) : ∃ q : Poly U, q.totalDegree ≤ 1 ∧
      ∀ i, eval (p i) q = (f i x : ℝ) := by
    obtain ⟨q, hq, he⟩ := (hr x).1
    exact ⟨q, hq, fun i => by simpa using he i⟩
  choose P hp he using each
  refine ⟨matrix a P, matrix_degree a hp, ?_⟩
  intro i
  funext w
  simp only [GroupLayers.read, matrix, map_sum, map_mul, map_prod, he, labelled_eq]

/-! ## Fourier products from the real table -/

def unanchored {n : ℕ} (f : G → ℚ) (d : Fin n → G) : ℚ :=
  ∑ t, ∏ j, f (t + d j)

theorem anchor {n : ℕ} (f : G → ℚ) (d : Fin (n+1) → G) :
    unanchored f d = corr f (fun i : Fin n => d i.succ - d 0) := by
  apply Fintype.sum_equiv (Equiv.addRight (d 0))
  intro t
  rw [Fin.prod_univ_succ]
  simp only [Equiv.coe_addRight, add_assoc, add_sub_cancel]

theorem fourier_identity {n : ℕ} (f : G → ℚ) (u : Fin n → Dual G)
    (hz : ∑ i, u i = 0) :
    (∑ d : Fin n → G, (unanchored f d : ℂ) * ∏ i, u i (d i)) =
      (Fintype.card G : ℂ) * ∏ i, fourier f (u i) := by
  have phase (t : G) (d : Fin n → G) : (∏ i, u i (t + d i)) = ∏ i, u i (d i) := by
    simp only [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    rw [← AddChar.sum_apply, hz, AddChar.zero_apply, one_mul]
  simp only [unanchored, Rat.cast_sum, Rat.cast_prod, Finset.sum_mul]
  rw [Finset.sum_comm]
  have each (t : G) :
      (∑ d : Fin n → G, (∏ i, (f (t + d i) : ℂ)) * ∏ i, u i (d i)) =
        ∏ i, fourier f (u i) := by
    unfold fourier hat
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv (Equiv.addLeft (fun _ => t))
    intro d
    simp only [Equiv.coe_addLeft, Pi.add_apply, Finset.prod_mul_distrib, phase]
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem products_of_table {f g : G → ℚ} (h : table f = table g) : EqualProducts f g 4 := by
  intro n hn u hu
  have he (d : Fin n → G) : unanchored f d = unanchored g d := by
    cases n with
    | zero => simp [unanchored]
    | succ k =>
      let w : Label G := ⟨⟨k, by omega⟩, fun i => d i.succ - d 0⟩
      rw [anchor, anchor]
      exact Rat.cast_injective (α := ℝ) (congrFun h w)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [← fourier_identity f u hu, ← fourier_identity g u hu]
  simp only [he]

theorem matches_of_table {f g : G → ℚ} (h : table f = table g) : Matches f g :=
  (products_of_table h).matches4

/-- Equality of products for all shorter lengths handles the zero
frequency created by an affine change of the signal. -/
theorem affine_products {f g : G → ℚ} (h : EqualProducts f g 4) (a b : ℚ) :
    EqualProducts (fun x => a * f x + b) (fun x => a * g x + b) 4 := by
  have he : fourier f 0 = fourier g 0 := by
    simpa using h.on (fun _ : Unit => (0 : Dual G)) (by simp) (by simp)
  have eval (q : G → ℚ) (u : Dual G) :
      fourier (fun x => a * q x + b) u = (a : ℂ) * fourier q u + b * (∑ x, u x) := by
    simp only [fourier, hat, Rat.cast_add, Rat.cast_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  intro n hn u hz
  let T := Finset.univ.filter fun i => u i ≠ 0
  have small : Fintype.card T ≤ 4 := by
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

theorem matches_binary {a b : G → ℚ} (he : table a = table b) :
    Matches (fun t => 2 * a t - 1) (fun t => 2 * b t - 1) := by
  simpa only [sub_eq_add_neg] using (affine_products (products_of_table he) 2 (-1)).matches4

private theorem restrict_read {p : α → U → ℝ} {z : α → ℂ} {β : Type}
    (h : Read p 1 z) (ι : β → α) : Read (p ∘ ι) 1 (z ∘ ι) := by
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := h
  exact ⟨⟨a, ha, fun i => ea (ι i)⟩, ⟨b, hb, fun i => eb (ι i)⟩⟩

/-- Direct spin correlations in the full finite group. The rank hypothesis
is needed only downstream for the splitting argument. -/
theorem spin_table (p : α → U → ℝ) (f : α → G → ℚ) (spin : ∀ i, Spin (f i))
    (hr : ∀ x, Read p 1 (fun i => (f i x : ℂ))) :
    ∃ C : Label G → Poly U, (∀ w, (C w).totalDegree ≤ 4) ∧
      (∀ i, GroupLayers.read C (p i) = table (f i)) ∧
      ∀ b, LayerData (fun i : {i // GroupLayers.read C (p i) = b} => p i.val)
        (fun i => f i.val) := by
  obtain ⟨C, deg, he⟩ := polynomials id p f hr
  refine ⟨C, deg, he, fun b => ⟨fun i => spin i.val,
    fun x => restrict_read (hr x) Subtype.val, ?_⟩⟩
  intro i j
  apply matches_of_table
  exact (he i.val).symm.trans (i.property.trans (j.property.symm.trans (he j.val)))

/-! ## Restricting to physical difference labels -/

def Covered (a : D → G) (f : G → ℚ) : Prop :=
  ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ d, a d = y - x

omit [Fintype G] in
theorem covered_of_support {W : Type} (r : W → G) (f : G → ℚ)
    (hf : ∀ x, f x ≠ 0 → ∃ i, r i = x) :
    Covered (fun q : W × W => r q.1 - r q.2) f := by
  intro x y hx hy
  obtain ⟨i, rfl⟩ := hf x hx
  obtain ⟨j, rfl⟩ := hf y hy
  exact ⟨(j,i), rfl⟩

private theorem no_offset {a : D → G} {f : G → ℚ} (hf : Covered a f)
    {n : ℕ} (v : Fin n → G) (j : Fin n) (bad : ¬ ∃ d, a d = v j) : corr f v = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : f t = 0
  · rw [ht, zero_mul]
  have hz : f (t + v j) = 0 := by
    by_contra h
    apply bad
    simpa using hf _ _ ht h
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]

theorem full_of_labelled {a : D → G} {f g : G → ℚ}
    (hf : Covered a f) (hg : Covered a g) (h : labelled a f = labelled a g) :
    table f = table g := by
  funext w
  change (corr f w.offset : ℝ) = (corr g w.offset : ℝ)
  by_cases all : ∀ j, ∃ d, a d = w.offset j
  · choose d hd using all
    have he : w.offset = a ∘ d := funext fun j => (hd j).symm
    have hl := congrFun h (Label.mk w.n d)
    exact (congrArg (fun v => (corr f v : ℝ)) he).trans
      (hl.trans (congrArg (fun v => (corr g v : ℝ)) he).symm)
  · obtain ⟨j, hj⟩ := not_forall.mp all
    rw [no_offset hf _ j hj, no_offset hg _ j hj]

theorem labelled_spins (a : D → G) (p : α → U → ℝ) (f : α → G → ℚ)
    (cover : ∀ i, Covered a (f i)) (binary : ∀ i x, f i x = 0 ∨ f i x = 1)
    (hr : ∀ x, Read p 1 (fun i => (f i x : ℂ))) :
    ∃ C : Label D → Poly U, (∀ w, (C w).totalDegree ≤ 4) ∧
      (∀ i, GroupLayers.read C (p i) = labelled a (f i)) ∧
      ∀ b, LayerData (fun i : {i // GroupLayers.read C (p i) = b} => p i.val)
        (fun i t => 2 * f i.val t - 1) := by
  obtain ⟨C, deg, he⟩ := polynomials a p f hr
  have hr' (x : G) : Read p 1 (fun i => ((2 * f i x - 1 : ℚ) : ℂ)) := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, mul_comm]
      using ((hr x).scale 2).sub (Read.const 1)
  refine ⟨C, deg, he, fun b => ⟨?_, fun x => restrict_read (hr' x) Subtype.val, ?_⟩⟩
  · intro i t
    rcases binary i.val t with h | h <;> norm_num [h]
  · intro i j
    apply matches_binary
    exact full_of_labelled (cover i.val) (cover j.val)
      ((he i.val).symm.trans (i.property.trans (j.property.symm.trans (he j.val))))

end
end PairLab.Correlations
