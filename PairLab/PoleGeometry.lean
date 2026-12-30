module

public import PairLab.AxisOrders
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
Poles of a faithful finite rotation group in orthonormal coordinates.
Existence of a fixed axis follows from det(A − I) = −det(A − I).
After aligning the axis, a second independent fixed direction would
force the planar rotation to be the identity.
-/
namespace PairLab.PoleGeometry
open Matrix AxisOrders MulAction
open scoped Classical
noncomputable section

theorem unit_mulVec {A : M} (orth : Aᵀ * A = 1) {x : V} (hx : unit x) :
    unit (A *ᵥ x) := by
  unfold unit
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, orth, Matrix.one_mulVec]
  exact hx

theorem unit_ne_neg {x : V} (hx : unit x) : x ≠ -x := by
  intro h
  have hz : x = 0 := by
    funext k
    have he : x k = -(x k) := congrFun h k
    change x k = 0
    linarith
  simp [unit, hz] at hx

theorem singular_difference (A : M) (orth : Aᵀ * A = 1) (det : A.det = 1) :
    (A - 1).det = 0 := by
  have h : (A - 1)ᵀ * A = -(A - 1) := by
    rw [transpose_sub, transpose_one, sub_mul, orth, one_mul, neg_sub]
  have eq := congrArg Matrix.det h
  rw [det_mul, det_transpose, det, mul_one, det_neg, Fintype.card_fin] at eq
  linarith

theorem unit_fixed (A : M) (orth : Aᵀ * A = 1) (det : A.det = 1) :
    ∃ x : V, unit x ∧ A *ᵥ x = x := by
  obtain ⟨v, hn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (singular_difference A orth det)
  rw [sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  have pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹ • v, ?_, by rw [mulVec_smul, hv]⟩
  rw [unit, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']

private theorem plane_fixed {z : ℂ} (ne : plane z ≠ 1) {y : V}
    (hy : unit y) (fix : plane z *ᵥ y = y) : y = north ∨ y = -north := by
  let v : ℂ := ⟨y 0, y 1⟩
  have hv : z * v = v := by
    apply Complex.ext
    · simpa [v, plane, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
        using congrFun fix 0
    · simpa [v, plane, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm]
        using congrFun fix 1
  have zero : v = 0 := by
    by_contra h
    have h1 := mul_right_cancel₀ h (hv.trans (one_mul v).symm)
    apply ne
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [plane]
  have h₀ : y 0 = 0 := congrArg Complex.re zero
  have h₁ : y 1 = 0 := congrArg Complex.im zero
  have h₂ : y 2 ^ 2 = 1 := by
    simpa [unit, dotProduct, Fin.sum_univ_three, h₀, h₁, sq] using hy
  rcases sq_eq_one_iff.mp h₂ with h | h
  · left
    funext i
    fin_cases i <;> simp [north, h₀, h₁, h]
  · right
    funext i
    fin_cases i <;> simp [north, h₀, h₁, h]

theorem antipodes {A : M} (orth : Aᵀ * A = 1) (det : A.det = 1) (ne : A ≠ 1)
    {x y : V} (hx : unit x) (fx : A *ᵥ x = x) (hy : unit y) (fy : A *ᵥ y = y) :
    y = x ∨ y = -x := by
  obtain ⟨H, ht, hh, hn⟩ := align hx
  have form := (aligned_matrix orth det fx ht hh hn).1
  have hne : H * A * H ≠ 1 := by
    intro he
    have undo := congrArg (fun B => H * B * H) he
    rw [← mul_assoc H, ← mul_assoc H H, hh, one_mul, mul_assoc, hh,
      mul_one, mul_one, hh] at undo
    exact ne undo
  have hu := unit_mulVec (A := H) (by rw [ht, hh]) hy
  have hfix : (H * A * H) *ᵥ (H *ᵥ y) = H *ᵥ y := by
    rw [mulVec_mulVec, mul_assoc _ H H, hh, mul_one, ← mulVec_mulVec, fy]
  rw [form] at hne hfix
  have undo : H *ᵥ (H *ᵥ y) = y := by rw [mulVec_mulVec, hh, Matrix.one_mulVec]
  rcases plane_fixed hne hu hfix with h | h
  · left
    rw [← undo, h, hn]
  · right
    rw [← undo, h, mulVec_neg, hn]

theorem unit_fixed_pair (A : M) (orth : Aᵀ * A = 1) (det : A.det = 1) (ne : A ≠ 1) :
    ∃ x : V, x ≠ -x ∧ {y : V | unit y ∧ A *ᵥ y = y} = {x, -x} := by
  obtain ⟨x, hx, fx⟩ := unit_fixed A orth det
  refine ⟨x, unit_ne_neg hx, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact fun ⟨hy, fy⟩ => antipodes orth det ne hx fx hy fy
  · rintro (rfl | rfl)
    · exact ⟨hx, fx⟩
    · exact ⟨by rw [unit, neg_dotProduct_neg]; exact hx, by rw [mulVec_neg, fx]⟩

/-! ## The finite pole action -/

variable {R : Type*} [Group R]

structure Rotation (R : Type*) [Group R] where
  A : R →* M
  faithful : Function.Injective A
  orth : ∀ g, (A g)ᵀ * A g = 1
  det : ∀ g, (A g).det = 1

namespace Rotation
variable (ρ : Rotation R)

def locus : Set V := {x | unit x ∧ ∃ g : R, g ≠ 1 ∧ ρ.A g *ᵥ x = x}

abbrev Pole := ↥ρ.locus

theorem ne_one {g : R} (hg : g ≠ 1) : ρ.A g ≠ 1 :=
  fun h => hg (ρ.faithful (h.trans ρ.A.map_one.symm))

theorem finite_locus [Finite R] : ρ.locus.Finite := by
  let S (g : {g : R // g ≠ 1}) := {x : V | unit x ∧ ρ.A g.val *ᵥ x = x}
  have finite (g : {g : R // g ≠ 1}) : (S g).Finite := by
    obtain ⟨x, _, hp⟩ := unit_fixed_pair _ (ρ.orth g.val) (ρ.det g.val) (ρ.ne_one g.property)
    unfold S
    rw [hp]
    exact Set.finite_singleton _ |>.insert _
  apply (Set.finite_iUnion finite).subset
  rintro x ⟨hx, g, hg, hfix⟩
  exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hx, hfix⟩

noncomputable instance [Finite R] : Fintype ρ.Pole := ρ.finite_locus.fintype

theorem invariant (g : R) {x : V} (hx : x ∈ ρ.locus) : ρ.A g *ᵥ x ∈ ρ.locus := by
  obtain ⟨hu, j, hj, hf⟩ := hx
  refine ⟨unit_mulVec (ρ.orth g) hu, g * j * g⁻¹, ?_, ?_⟩
  · intro he
    have h : g * j = g * 1 := by simpa [mul_assoc] using congrArg (· * g) he
    exact hj (mul_left_cancel h)
  · rw [mulVec_mulVec, ← map_mul, mul_assoc _ g⁻¹ g, inv_mul_cancel, mul_one,
      map_mul, ← mulVec_mulVec, hf]

instance : MulAction R ρ.Pole where
  smul g x := ⟨ρ.A g *ᵥ x.val, ρ.invariant g x.property⟩
  one_smul x := by
    apply Subtype.ext
    change ρ.A 1 *ᵥ x.val = x.val
    rw [map_one, Matrix.one_mulVec]
  mul_smul g h x := by
    apply Subtype.ext
    change ρ.A (g*h) *ᵥ x.val = ρ.A g *ᵥ ρ.A h *ᵥ x.val
    rw [map_mul, mulVec_mulVec]

theorem action (g : R) (x : ρ.Pole) : (g • x : ρ.Pole).val = ρ.A g *ᵥ x.val := rfl

def opposite (x : ρ.Pole) : ρ.Pole := by
  refine ⟨-x.val, ?_⟩
  obtain ⟨hu, g, hg, hf⟩ := x.property
  exact ⟨by rw [unit, neg_dotProduct_neg]; exact hu, g, hg, by rw [mulVec_neg, hf]⟩

theorem opposite_twice : Function.Involutive ρ.opposite := by
  intro x
  exact Subtype.ext (neg_neg x.val)

theorem distinct (x : ρ.Pole) : x ≠ ρ.opposite x :=
  fun h => unit_ne_neg x.property.1 (congrArg Subtype.val h)

theorem opposite_smul (g : R) (x : ρ.Pole) : ρ.opposite (g • x) = g • ρ.opposite x :=
  Subtype.ext (mulVec_neg x.val (ρ.A g)).symm

theorem fixed_pair {g : R} (hg : g ≠ 1) :
    ∃ p : ρ.Pole, fixedBy ρ.Pole g = {p, ρ.opposite p} := by
  obtain ⟨x, hx, fx⟩ := unit_fixed _ (ρ.orth g) (ρ.det g)
  let p : ρ.Pole := ⟨x, hx, g, hg, fx⟩
  refine ⟨p, ?_⟩
  ext q
  rw [mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hq
    have he : ρ.A g *ᵥ q.val = q.val := congrArg Subtype.val hq
    exact (antipodes (ρ.orth g) (ρ.det g) (ρ.ne_one hg) hx fx q.property.1 he).imp
      (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  · have hp : g • p = p := Subtype.ext fx
    rintro (rfl | rfl)
    · exact hp
    · rw [← opposite_smul, hp]

theorem fixed (g : R) (hg : g ≠ 1) : Nat.card (fixedBy ρ.Pole g) = 2 := by
  obtain ⟨p, hp⟩ := ρ.fixed_pair hg
  rw [hp, Nat.card_coe_set_eq, Set.ncard_pair (ρ.distinct p)]

theorem stabilizer_nontrivial (p : ρ.Pole) : Nontrivial (stabilizer R p) := by
  obtain ⟨g, hg, hf⟩ := p.property.2
  exact ⟨⟨⟨g, show g • p = p from Subtype.ext hf⟩, 1,
    fun he => hg (congrArg Subtype.val he)⟩⟩

theorem orders [Finite R] (tr : ∀ g, integral (ρ.A g)) (p : ρ.Pole) :
    Poles.Allowed (Nat.card (stabilizer R p)) := by
  have := ρ.stabilizer_nontrivial p
  exact allowed_axis (ρ.A.comp (stabilizer R p).subtype)
    (ρ.faithful.comp Subtype.val_injective) (fun g => ρ.orth g.val) (fun g => ρ.det g.val)
    (fun g => tr g.val) p.property.1 (fun g => congrArg Subtype.val g.property)

theorem data [Finite R] (tr : ∀ g, integral (ρ.A g)) : Poles.Data R ρ.Pole :=
  ⟨ρ.fixed, ρ.orders tr⟩

end Rotation

/-! ## Consequences for orthogonal representations -/

theorem rotation_group [Fintype R] (A : R →* M) (faith : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * A g = 1) (det : ∀ g, (A g).det = 1)
    (tr : ∀ g, integral (A g)) :
    Nat.card R ≤ 24 ∧ ∃ N : Subgroup R, N.Normal ∧ N.index ≤ 6 ∧
      Nat.card N ≤ 4 ∧ Characters.Elementary N := by
  let ρ : Rotation R := ⟨A, faith, orth, det⟩
  have d := ρ.data tr
  exact ⟨Poles.card_le_24 d, Poles.elementary d⟩

variable {G : Type*} [Group G] [Fintype G]

theorem point_group [Fintype R] (A : R →* M) (faith : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * A g = 1) (det : ∀ g, (A g).det = 1)
    (tr : ∀ g, integral (A g)) (pr : G →* R) (sign : G → Bool)
    (pair : Function.Injective (fun g => (pr g, sign g)))
    (sq : ∀ g, sign (g * g) = sign 1) :
    Fintype.card G ≤ 48 ∧ ∃ N : Subgroup G, N.Normal ∧ N.index ≤ 6 ∧
      Nat.card N ≤ 8 ∧ Characters.Elementary N := by
  let ρ : Rotation R := ⟨A, faith, orth, det⟩
  exact Poles.point_group (ρ.data tr) pr sign pair sq

end
end PairLab.PoleGeometry
