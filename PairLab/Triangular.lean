module

public import PairLab.FiveForm
public import PairLab.Scaled
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Simultaneous triangularization modulo five. The group itself need not
be finite. Only its image on the residue space is a finite 5-group. -/

namespace PairLab.Triangular
open Matrix FiveForm
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev M := Mat F
abbrev V := Fin 3 → F
abbrev Mat2 := Matrix (Fin 2) (Fin 2) F
abbrev V2 := Fin 2 → F

def Upper (A : M) : Prop := (∀ i j, j < i → A i j = 0) ∧ ∀ i, A i i = 1

variable {G : Type*} [Group G]

theorem fixed [Finite G] (pgroup : IsPGroup 5 G) {n : ℕ} (pos : 0 < n)
    (A : G →* Matrix (Fin n) (Fin n) F) :
    ∃ x : Fin n → F, x ≠ 0 ∧ ∀ g, A g *ᵥ x = x := by
  let act : MulAction G (Fin n → F) :=
    { smul g x := A g *ᵥ x
      one_smul x := by
        change A 1 *ᵥ x = x
        rw [map_one, one_mulVec]
      mul_smul g h x := by
        change A (g*h) *ᵥ x = A g *ᵥ (A h *ᵥ x)
        rw [map_mul, mulVec_mulVec] }
  have zero : (0 : Fin n → F) ∈ MulAction.fixedPoints G (Fin n → F) :=
    fun g => Matrix.mulVec_zero (A g)
  have div : 5 ∣ Nat.card (Fin n → F) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact dvd_pow_self _ pos.ne'
  obtain ⟨v, hv, ne⟩ := pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (Fin n → F) div zero
  exact ⟨v, Ne.symm ne, hv⟩

def e₀ : V := Pi.single 0 1
def e₁ : V := Pi.single 1 1

private theorem first_change (v : V) (ne : v ≠ 0) :
    ∃ C : M, IsUnit C.det ∧ C *ᵥ e₀ = v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  change v i ≠ 0 at hi
  fin_cases i
  · refine ⟨!![v 0,0,0; v 1,1,0; v 2,0,1], ?_, ?_⟩
    · simpa [det_fin_three, isUnit_iff_ne_zero] using hi
    · rw [e₀, mulVec_single_one]; funext j; fin_cases j <;> rfl
  · refine ⟨!![v 0,1,0; v 1,0,0; v 2,0,1], ?_, ?_⟩
    · simpa [det_fin_three, isUnit_iff_ne_zero] using hi
    · rw [e₀, mulVec_single_one]; funext j; fin_cases j <;> rfl
  · refine ⟨!![v 0,1,0; v 1,0,1; v 2,0,0], ?_, ?_⟩
    · simpa [det_fin_three, isUnit_iff_ne_zero] using hi
    · rw [e₀, mulVec_single_one]; funext j; fin_cases j <;> rfl

private theorem second_change (w : V2) (ne : w ≠ 0) :
    ∃ C : M, IsUnit C.det ∧ C *ᵥ e₀ = e₀ ∧ C *ᵥ e₁ = ![0,w 0,w 1] := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  change w i ≠ 0 at hi
  fin_cases i
  · refine ⟨!![1,0,0;0,w 0,0;0,w 1,1], ?_, ?_, ?_⟩
    · simpa [det_fin_three, isUnit_iff_ne_zero] using hi
    · rw [e₀, mulVec_single_one]; funext j; fin_cases j <;> rfl
    · rw [e₁, mulVec_single_one]; funext j; fin_cases j <;> rfl
  · refine ⟨!![1,0,0;0,w 0,1;0,w 1,0], ?_, ?_, ?_⟩
    · simpa [det_fin_three, isUnit_iff_ne_zero] using hi
    · rw [e₀, mulVec_single_one]; funext j; fin_cases j <;> rfl
    · rw [e₁, mulVec_single_one]; funext j; fin_cases j <;> rfl

def tail (A : M) : Mat2 := Matrix.of fun i j => A i.succ j.succ

private theorem first_column {A : M} (h : A *ᵥ e₀ = e₀) (i : Fin 3) :
    A i 0 = if i = 0 then 1 else 0 := by
  rw [e₀, mulVec_single_one] at h
  simpa [Matrix.col, Pi.single_apply] using congrFun h i

/-- In coordinates adapted to the first fixed vector, the quotient by
its line is represented by the lower right block. -/
def quotient (A : G →* M) (h : ∀ g, A g *ᵥ e₀ = e₀) : G →* Mat2 where
  toFun g := tail (A g)
  map_one' := by
    rw [map_one]
    ext i j
    simp [tail, Matrix.one_apply]
  map_mul' g k := by
    rw [map_mul]
    ext i j
    simp only [tail, Matrix.of_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_succ]
    simp [first_column (h g)]

private theorem fixed_tail {A : M} {w : V2} (fixed : tail A *ᵥ w = w) :
    ∃ t : F, A *ᵥ ![0, w 0, w 1] = t • e₀ + ![0, w 0, w 1] := by
  have h (i : Fin 2) : A i.succ 1 * w 0 + A i.succ 2 * w 1 = w i := by
    simpa [tail, mulVec, dotProduct, Fin.sum_univ_two] using congrFun fixed i
  refine ⟨A 0 1 * w 0 + A 0 2 * w 1, ?_⟩
  funext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three, e₀]
  · simpa [mulVec, dotProduct, Fin.sum_univ_three, e₀] using h 0
  · simpa [mulVec, dotProduct, Fin.sum_univ_three, e₀] using h 1

private theorem transported {A C D : M} (dc : D * C = 1) {x y : V}
    (e : A *ᵥ C *ᵥ x = C *ᵥ y) : (D * A * C) *ᵥ x = y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_mulVec, dc, one_mulVec]

private theorem finish {A : M} (h₀ : A *ᵥ e₀ = e₀)
    (h₁ : ∃ t : F, A *ᵥ e₁ = t • e₀ + e₁) (det : A.det = 1) : Upper A := by
  obtain ⟨t, ht⟩ := h₁
  rw [e₁, mulVec_single_one] at ht
  have c₁ : A 1 1 = 1 := by simpa [Matrix.col, e₀] using congrFun ht 1
  have c₂ : A 2 1 = 0 := by simpa [Matrix.col, e₀] using congrFun ht 2
  have d : A 2 2 = 1 := by simpa [det_fin_three, first_column h₀, c₁, c₂] using det
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> simp [first_column h₀, c₂]
  · intro i
    fin_cases i <;> simp [first_column h₀, c₁, d]

/-- Choose the first vector, then a fixed vector in the quotient. The
last diagonal entry is forced by the determinant. -/
theorem flag [Finite G] (pgroup : IsPGroup 5 G) (A : G →* M) (det : ∀ g, (A g).det = 1) :
    ∃ C D : M, C * D = 1 ∧ D * C = 1 ∧ ∀ g, Upper (D * A g * C) := by
  obtain ⟨v, hv, fix⟩ := fixed pgroup (by decide : 0 < 3) A
  obtain ⟨C, hc, col⟩ := first_change v hv
  have ic := C.nonsing_inv_mul hc
  have ci := C.mul_nonsing_inv hc
  let B := conjugate A ci ic
  have h₀ (g : G) : B g *ᵥ e₀ = e₀ := by
    apply transported (A := A g) ic
    rw [col, fix]
  obtain ⟨w, hw, fixed'⟩ := fixed pgroup (by decide : 0 < 2) (quotient B h₀)
  obtain ⟨T, ht, zero, one⟩ := second_change w hw
  have it := T.nonsing_inv_mul ht
  have ti := T.mul_nonsing_inv ht
  refine ⟨C * T, T⁻¹ * C⁻¹, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc T, ti, one_mul, ci]
  · rw [mul_assoc, ← mul_assoc C⁻¹, ic, one_mul, it]
  intro g
  have eq : T⁻¹ * C⁻¹ * A g * (C * T) = T⁻¹ * B g * T := by
    change _ = T⁻¹ * (C⁻¹ * A g * C) * T
    simp only [mul_assoc]
  rw [eq]
  apply finish
  · apply transported it
    rw [zero, h₀]
  · obtain ⟨t, e⟩ := fixed_tail (A := B g) (w := w) (fixed' g)
    refine ⟨t, transported it ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, zero, one, e]
  · have bdet : (B g).det = 1 := by
      change (C⁻¹ * A g * C).det = 1
      rw [det_mul, det_mul, det, mul_one, ← det_mul, ic, det_one]
    rw [det_mul, det_mul, bdet, mul_one, ← det_mul, it, det_one]

/-- The faithful image of the reduction is a finite 5-group. This
also covers infinite groups and reductions with nontrivial kernel. -/
theorem simultaneous (A : G →* M) (power : ∀ g, (A g)^25 = 1) :
    ∃ C D : M, C * D = 1 ∧ D * C = 1 ∧ ∀ g, Upper (D * A g * C) := by
  let f := A.toHomUnits
  let B : f.range →* M := (Units.coeHom M).comp f.range.subtype
  have orders (g : f.range) : (B g)^25 = 1 := by
    obtain ⟨h, rfl⟩ := f.rangeRestrict_surjective g
    exact power h
  have group : IsPGroup 5 f.range := by
    intro g
    exact ⟨2, Subtype.ext (Units.ext (orders g))⟩
  have det (g : f.range) : (B g).det = 1 := by
    have h := congrArg Matrix.det (orders g)
    rw [Matrix.det_pow, Matrix.det_one] at h
    exact (show ∀ a : F, a^25 = 1 → a = 1 by decide) _ h
  obtain ⟨C, D, cd, dc, good⟩ := flag group B det
  exact ⟨C, D, cd, dc, fun g => good (f.rangeRestrict g)⟩

/-! Lift the change of basis to the original coefficient ring. -/

abbrev Integral := Mat FiveBasis.R
abbrev red : Integral →+* M := residue.mapMatrix

theorem isUnit_of_residue {x : FiveBasis.R} (h : residue x ≠ 0) : IsUnit x := by
  have hx : x ≠ 0 := fun e => h (by rw [e, map_zero])
  obtain ⟨n,u,hu,he⟩ := local_five.factor x hx
  cases n with
  | zero => simpa only [he, pow_zero, one_mul] using hu
  | succ k =>
    rw [he, map_mul, map_pow, map_ofNat, show (5 : F) = 0 by decide, zero_pow (Nat.succ_ne_zero _),
      zero_mul] at h
    exact (h rfl).elim

def lift (C : M) : Integral := Matrix.of fun i j => ((C i j).val : FiveBasis.R)

theorem red_lift (C : M) : red (lift C) = C := by
  ext i j
  change residue ((C i j).val : FiveBasis.R) = C i j
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem lift_inverse {C D : M} (cd : C * D = 1) (dc : D * C = 1) :
    ∃ P Q : Integral, red P = C ∧ red Q = D ∧ P * Q = 1 ∧ Q * P = 1 := by
  let P := lift C
  have hp : red P = C := red_lift C
  have nonzero : C.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det cd
    rw [det_mul, hz, zero_mul, det_one] at h
    exact zero_ne_one h
  have unit : IsUnit P.det := by
    apply isUnit_of_residue
    rw [RingHom.map_det]
    exact hp.symm ▸ nonzero
  have pq := P.mul_nonsing_inv unit
  have qp := P.nonsing_inv_mul unit
  refine ⟨P, P⁻¹, hp, ?_, pq, qp⟩
  have eq : C * red P⁻¹ = 1 := by rw [← hp, ← map_mul, pq, map_one]
  calc
    red P⁻¹ = (D * C) * red P⁻¹ := by rw [dc, one_mul]
    _ = D := by rw [mul_assoc, eq, mul_one]

theorem conjugate_upper (A : G →* Integral) (power : ∀ g, (red (A g))^25 = 1) :
    ∃ P Q : Integral, P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, Upper (red (Q * A g * P)) := by
  obtain ⟨C, D, cd, dc, good⟩ := simultaneous (red.toMonoidHom.comp A) power
  obtain ⟨P, Q, hp, hq, pq, qp⟩ := lift_inverse cd dc
  refine ⟨P, Q, pq, qp, fun g => ?_⟩
  rw [map_mul, map_mul, hp, hq]
  exact good g

/-- A single integral change of basis works for every element of G.
The resulting representation is faithful before reduction. -/
theorem faithful_upper (A : G →* Integral) (inj : Function.Injective A)
    (power : ∀ g, (red (A g))^25 = 1) :
    ∃ B : G →* Integral, Function.Injective B ∧ (∀ g, Upper (red (B g))) ∧
      ∃ P Q : Integral, P * Q = 1 ∧ Q * P = 1 ∧ ∀ g, B g = Q * A g * P := by
  obtain ⟨P, Q, pq, qp, h⟩ := conjugate_upper A power
  exact ⟨conjugate A pq qp, conjugate_injective inj pq qp, h, P, Q, pq, qp, fun _ => rfl⟩

/-- Convert upper triangular reduction to the divisibility convention
used by the ramified coordinate chart. -/
theorem to_scaled {A : G →* Integral} (upper : ∀ g, Upper (red (A g))) : Scaled.Upper A := by
  intro g i j le
  rw [← Ramified.base_dvd, map_sub, sub_eq_zero, Matrix.one_apply]
  rcases le.eq_or_lt with h | h
  · subst j
    rw [ite_eq_left rfl, map_one]
    exact (upper g).2 i
  · rw [ite_eq_right h.ne', map_zero]
    exact (upper g).1 i j h

theorem scaled (A : G →* Integral) (inj : Function.Injective A)
    (power : ∀ g, (red (A g))^25 = 1) :
    ∃ B : G →* Integral, Function.Injective B ∧ Scaled.Upper B := by
  obtain ⟨B, faith, upper, _⟩ := faithful_upper A inj power
  exact ⟨B, faith, to_scaled upper⟩

theorem scaled_subgroup (A : G →* Integral) (inj : Function.Injective A)
    (H : Subgroup G) (power : ∀ g ∈ H, (residue.mapMatrix (A g))^25 = 1) :
    ∃ B : H →* Scaled.Mat, Function.Injective B ∧ Scaled.Upper B :=
  scaled (A.comp H.subtype) (inj.comp Subtype.val_injective) (fun g => power _ g.property)

end
end PairLab.Triangular
