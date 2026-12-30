module

public import PairLab.Poles
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Crystallographic restriction for finite rotation groups. All matrices
act on column vectors in a real orthonormal coordinate system. -/

namespace PairLab.AxisOrders
open Matrix
open scoped Classical
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def north : V := Pi.single 2 1
def unit (v : V) : Prop := v ⬝ᵥ v = 1
def integral (A : M) : Prop := ∃ n : ℤ, A.trace = (n : ℝ)

variable {G : Type*} [Group G]

/-- The axis contributes 1 to the trace. The remaining quadratic factor
is one of the five possibilities with integral middle coefficient. -/
theorem root_bound (z : ℂ) (hz : Complex.normSq z = 1)
    (trace : ∃ n : ℤ, 1 + 2 * z.re = (n : ℝ)) : z^4 = 1 ∨ z^6 = 1 := by
  obtain ⟨n, hn⟩ := trace
  rw [Complex.normSq_apply] at hz
  have lo : (-1 : ℤ) ≤ n := by
    exact_mod_cast (show (-1 : ℝ) ≤ (n : ℝ) by nlinarith [sq_nonneg z.im, sq_nonneg (z.re+1)])
  have hi : n ≤ 3 := by
    exact_mod_cast (show (n : ℝ) ≤ 3 by nlinarith [sq_nonneg z.im, sq_nonneg (z.re-1)])
  have q : z^2 - ((n : ℂ) - 1)*z + 1 = 0 := by
    apply Complex.ext <;> simp [pow_two] <;> rw [← hn] <;> nlinarith
  interval_cases n <;> norm_num at q
  · left
    have h : (z+1)^2 = 0 := by linear_combination q
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h)]
    norm_num
  · right
    linear_combination (z^4 - z^3 + z - 1) * q
  · left
    linear_combination (z^2 - 1) * q
  · right
    linear_combination (z^4 + z^3 - z - 1) * q
  · left
    have h : (z-1)^2 = 0 := by linear_combination q
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h), one_pow]

theorem allowed_complex [Finite G] [Nontrivial G] (f : G →* ℂ)
    (faith : Function.Injective f) (norm : ∀ g, Complex.normSq (f g) = 1)
    (trace : ∀ g, ∃ n : ℤ, 1 + 2 * (f g).re = (n : ℝ)) :
    Poles.Allowed (Nat.card G) := by
  have cyc := isCyclic_of_injective_ringHom f faith
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyc
  have div : Nat.card G ∣ 4 ∨ Nat.card G ∣ 6 := by
    rw [← hg]
    rcases root_bound _ (norm g) (trace g) with h | h
    · exact Or.inl (orderOf_dvd_of_pow_eq_one (faith (by rw [map_pow, h, map_one])))
    · exact Or.inr (orderOf_dvd_of_pow_eq_one (faith (by rw [map_pow, h, map_one])))
  have big : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have limit : ∀ n : ℕ, 1 < n → n ∣ 4 ∨ n ∣ 6 → Poles.Allowed n := by
    intro n hn hd
    have h : n ≤ 6 := hd.elim (fun h => (Nat.le_of_dvd (by decide) h).trans (by decide))
      (Nat.le_of_dvd (by decide))
    interval_cases n <;> simp [Poles.Allowed]
    norm_num at hd
  exact limit _ big div

/-! A rotation fixing the last coordinate vector acts on the first
two coordinates as multiplication by a unit complex number. -/

def spin (A : M) : ℂ := ⟨A 0 0, A 1 0⟩
def plane (z : ℂ) : M := !![z.re, -z.im, 0; z.im, z.re, 0; 0, 0, 1]

theorem plane_form (A : M) (orth : Aᵀ * A = 1) (det : A.det = 1)
    (fixed : A *ᵥ north = north) :
    A = plane (spin A) ∧ Complex.normSq (spin A) = 1 := by
  have col (i : Fin 3) : A i 2 = if i = 2 then 1 else 0 := by
    rw [north, Matrix.mulVec_single_one] at fixed
    simpa [Matrix.col, Pi.single_apply] using congrFun fixed i
  have gram (i j : Fin 3) :
      A 0 i * A 0 j + A 1 i * A 1 j + A 2 i * A 2 j = if i = j then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
      using congrArg (fun M : M => M i j) orth
  have c₀ : A 2 0 = 0 := by simpa [col] using gram 2 0
  have c₁ : A 2 1 = 0 := by simpa [col] using gram 2 1
  have norm : A 0 0 * A 0 0 + A 1 0 * A 1 0 = 1 := by simpa [c₀] using gram 0 0
  have perp : A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 := by simpa [c₀] using gram 0 1
  have area : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_three, col, c₀, c₁] using det
  have c : A 0 1 = -A 1 0 := by
    linear_combination A 0 0 * perp - A 1 0 * area - A 0 1 * norm
  have d : A 1 1 = A 0 0 := by
    linear_combination A 0 0 * area + A 1 0 * perp - A 1 1 * norm
  refine ⟨?_, norm⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plane, spin, col, c₀, c₁, c, d]

theorem plane_mul (z w : ℂ) : spin (plane z * plane w) = z * w := by
  apply Complex.ext <;> simp [spin, plane, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem unit_trace (z : ℂ) (hz : Complex.normSq z = 1) :
    ((plane z).trace : ℂ) = 1 + z + z⁻¹ := by
  rw [Complex.inv_def, hz]
  apply Complex.ext <;> simp [plane, Matrix.trace_fin_three]
  ring

/-- A reflection taking the last coordinate vector to a prescribed unit
vector. The identity handles the case of a zero normal vector. -/
theorem align {x : V} (hx : unit x) :
    ∃ H : M, Hᵀ = H ∧ H * H = 1 ∧ H *ᵥ north = x := by
  have norm : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    simpa only [unit, dotProduct, Fin.sum_univ_three] using hx
  by_cases h : x 2 = 1
  · refine ⟨1, by simp, by simp, ?_⟩
    have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    rw [Matrix.one_mulVec]
    funext i
    fin_cases i <;> simp [north, h₀, h₁, h]
  let u := north - x
  let c := (1 - x 2)⁻¹
  have cu : c * u 2 = 1 := by
    simp only [u, c, north, Pi.sub_apply, Pi.single_eq_same]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  have normu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 2 * u 2 := by
    simp [u, north]
    nlinarith
  let B : M := Matrix.of fun i j => c * u i * u j
  have idem : B * B = B + B := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Fin.sum_univ_three]
    linear_combination (c^2 * u i * u j) * normu + (2 * c * u i * u j) * cu
  refine ⟨1 - B, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one]
    have hb : Bᵀ = B := by ext i j; simp only [B, Matrix.transpose_apply, Matrix.of_apply]; ring
    rw [hb]
  · rw [sub_mul, one_mul, mul_sub, mul_one, idem]
    abel
  · rw [north, Matrix.mulVec_single_one]
    funext i
    change (1 - B) i 2 = x i
    rw [Matrix.sub_apply]
    have bi : B i 2 = u i := by
      change c * u i * u 2 = _
      rw [mul_right_comm, cu, one_mul]
    rw [bi, Matrix.one_apply]
    simp [u, north, Pi.single_apply]

theorem aligned_matrix {A H : M} {x : V} (orth : Aᵀ * A = 1) (det : A.det = 1)
    (fixed : A *ᵥ x = x) (symm : Hᵀ = H) (sq : H * H = 1) (northx : H *ᵥ north = x) :
    let B := H * A * H
    B = plane (spin B) ∧ Complex.normSq (spin B) = 1 := by
  apply plane_form
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, symm]
    simp only [mul_assoc, ← mul_assoc H H, sq, one_mul, ← mul_assoc Aᵀ A, orth]
  · rw [det_mul, det_mul, det, mul_one, ← det_mul, sq, det_one]
  · rw [← mulVec_mulVec, northx, ← mulVec_mulVec, fixed, ← northx, mulVec_mulVec, sq,
      Matrix.one_mulVec]

theorem complex_representation (A : G →* M) (faith : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * A g = 1) (det : ∀ g, (A g).det = 1)
    {x : V} (hx : unit x) (fixed : ∀ g, A g *ᵥ x = x) :
    ∃ f : G →* ℂ, Function.Injective f ∧ (∀ g, Complex.normSq (f g) = 1) ∧
      (∀ g, (A g).trace = 1 + 2 * (f g).re) ∧
      (∀ g, ((A g).trace : ℂ) = 1 + f g + (f g)⁻¹) := by
  obtain ⟨H, hs, hh, hN⟩ := align hx
  let B : G →* M :=
    { toFun g := H * A g * H
      map_one' := by rw [map_one, mul_one, hh]
      map_mul' := fun g h => by
        rw [map_mul]
        simp only [mul_assoc, ← mul_assoc H H, hh, one_mul] }
  have form (g : G) : B g = plane (spin (B g)) ∧ Complex.normSq (spin (B g)) = 1 :=
    aligned_matrix (orth g) (det g) (fixed g) hs hh hN
  let f : G →* ℂ :=
    { toFun g := spin (B g)
      map_one' := by rw [map_one]; apply Complex.ext <;> simp [spin]
      map_mul' := fun g h => by
        rw [map_mul]
        exact (congrArg spin (congrArg₂ (· * ·) (form g).1 (form h).1)).trans (plane_mul _ _) }
  have norm (g : G) : Complex.normSq (f g) = 1 := (form g).2
  have tr (g : G) : (A g).trace = (plane (f g)).trace := by
    have he : B g = plane (f g) := (form g).1
    rw [← he]
    change _ = (H * A g * H).trace
    rw [Matrix.trace_mul_comm, ← mul_assoc, hh, one_mul]
  refine ⟨f, ?_, norm, ?_, fun g => by rw [tr, unit_trace _ (norm g)]⟩
  · intro g h eq
    have he : B g = B h := (form g).1.trans ((congrArg plane eq).trans (form h).1.symm)
    apply faith
    change H * A g * H = H * A h * H at he
    have undo (C : M) : H * (H * C * H) * H = C := by
      rw [← mul_assoc H, ← mul_assoc H H, hh, one_mul, mul_assoc, hh, mul_one]
    exact (undo _).symm.trans ((congrArg (fun C => H * C * H) he).trans (undo _))
  · intro g
    rw [tr]
    simp [Matrix.trace_fin_three, plane]
    ring

theorem allowed_axis [Finite G] [Nontrivial G] (A : G →* M) (faith : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * A g = 1) (det : ∀ g, (A g).det = 1)
    (tr : ∀ g, integral (A g)) {x : V} (hx : unit x) (fixed : ∀ g, A g *ᵥ x = x) :
    Poles.Allowed (Nat.card G) := by
  obtain ⟨f, hf, hn, ht, _⟩ := complex_representation A faith orth det hx fixed
  apply allowed_complex f hf hn
  intro g
  rw [← ht g]
  exact tr g

/-! Recover trace integrality from a lattice in a possibly nonorthogonal
basis. The real orthonormal basis used for rotations is independent of it. -/

theorem integral_of_conjugate {A L B : M} (lb : L * B = 1) (bl : B * L = 1)
    (Z : Matrix (Fin 3) (Fin 3) ℤ) (h : A * L = L * Z.map (Int.castRingHom ℝ)) :
    integral A := by
  refine ⟨Z.trace, ?_⟩
  calc
    A.trace = (A * L * B).trace := by rw [mul_assoc, lb, mul_one]
    _ = (Z.map (Int.castRingHom ℝ)).trace := by rw [h, trace_mul_cycle, bl, one_mul]
    _ = _ := (AddMonoidHom.map_trace (Int.castRingHom ℝ) Z).symm

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lattice (b : Module.Basis (Fin 3) ℝ E) := Submodule.span ℤ (Set.range b)

theorem lattice_coordinate (b : Module.Basis (Fin 3) ℝ E) {x : E}
    (hx : x ∈ lattice b) (i : Fin 3) : ∃ z : ℤ, b.repr x i = (z : ℝ) := by
  unfold lattice at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r+s, by simp [hr, hs]⟩
  | smul c x _ hx =>
    obtain ⟨r, hr⟩ := hx
    exact ⟨c*r, by rw [map_zsmul, smul_apply, hr, zsmul_eq_mul, Int.cast_mul]⟩

theorem integral_of_lattice (b : Module.Basis (Fin 3) ℝ E) (f : E →ₗ[ℝ] E)
    (pres : ∀ x ∈ lattice b, f x ∈ lattice b) :
    ∃ n : ℤ, LinearMap.trace ℝ E f = (n : ℝ) := by
  have diagonal (i : Fin 3) : ∃ n : ℤ, (LinearMap.toMatrix b b f) i i = (n : ℝ) := by
    rw [LinearMap.toMatrix_apply]
    exact lattice_coordinate b (pres (b i) (Submodule.subset_span (Set.mem_range_self i))) i
  choose n hn using diagonal
  refine ⟨∑ i, n i, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Int.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => hn i)

def matrices (b : OrthonormalBasis (Fin 3) ℝ E) (ρ : G →* (E ≃ₗᵢ[ℝ] E)) : G →* M where
  toFun g := LinearMap.toMatrix b.toBasis b.toBasis (ρ g).toLinearEquiv.toLinearMap
  map_one' := by
    rw [map_one]
    exact LinearMap.toMatrix_one b.toBasis
  map_mul' g h := by
    rw [map_mul]
    exact LinearMap.toMatrix_mul b.toBasis (ρ g).toLinearEquiv.toLinearMap
      (ρ h).toLinearEquiv.toLinearMap

theorem matrices_faithful (b : OrthonormalBasis (Fin 3) ℝ E)
    {ρ : G →* (E ≃ₗᵢ[ℝ] E)} (faith : Function.Injective ρ) :
    Function.Injective (matrices b ρ) := by
  intro g h he
  apply faith
  have eq : (ρ g).toLinearEquiv.toLinearMap = (ρ h).toLinearEquiv.toLinearMap :=
    (LinearMap.toMatrix b.toBasis b.toBasis).injective he
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun eq x

theorem matrices_orthogonal (b : OrthonormalBasis (Fin 3) ℝ E)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) : (matrices b ρ g)ᵀ * matrices b ρ g = 1 := by
  have h : matrices b ρ g ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
    (ρ g).toMatrix_mem_unitaryGroup b b
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using (Matrix.mem_unitaryGroup_iff'.mp h)

theorem matrices_integral (b : OrthonormalBasis (Fin 3) ℝ E)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (L : Module.Basis (Fin 3) ℝ E)
    (pres : ∀ g x, x ∈ lattice L → ρ g x ∈ lattice L) (g : G) :
    integral (matrices b ρ g) := by
  obtain ⟨n, hn⟩ := integral_of_lattice L (ρ g).toLinearEquiv.toLinearMap (pres g)
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at hn
  exact ⟨n, hn⟩

theorem matrices_det (b : OrthonormalBasis (Fin 3) ℝ E)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) :
    (matrices b ρ g).det = LinearMap.det (ρ g).toLinearEquiv.toLinearMap :=
  LinearMap.det_toMatrix b.toBasis _

theorem matrices_apply (b : OrthonormalBasis (Fin 3) ℝ E)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (x : E) :
    matrices b ρ g *ᵥ b.toBasis.repr x = b.toBasis.repr (ρ g x) :=
  LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (ρ g).toLinearEquiv.toLinearMap x

theorem of_lattice [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (proper : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (L : Module.Basis (Fin 3) ℝ E) (pres : ∀ g x, x ∈ lattice L → ρ g x ∈ lattice L) :
    ∃ A : G →* M, Function.Injective A ∧ (∀ g, (A g)ᵀ * A g = 1) ∧
      (∀ g, (A g).det = 1) ∧ ∀ g, integral (A g) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  exact ⟨matrices b ρ, matrices_faithful b faith, matrices_orthogonal b ρ,
    fun g => (matrices_det b ρ g).trans (proper g), matrices_integral b ρ L pres⟩

end Coordinates

/-! Multiplication by the determinant turns an improper symmetry into
a proper one. Its original determinant sign recovers the symmetry. -/

theorem det_sign (A : M) (orth : Aᵀ * A = 1) : A.det = 1 ∨ A.det = -1 := by
  have h := congrArg Matrix.det orth
  rw [det_mul, det_transpose, det_one] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, h, one_pow])

def twist (A : G →* M) : G →* M where
  toFun g := (A g).det • A g
  map_one' := by rw [map_one, det_one, one_smul]
  map_mul' g h := by
    rw [map_mul, det_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem twist_properties (A : G →* M) (g : G) (orth : (A g)ᵀ * A g = 1)
    (tr : integral (A g)) :
    (twist A g)ᵀ * twist A g = 1 ∧ (twist A g).det = 1 ∧ integral (twist A g) := by
  obtain ⟨n, hn⟩ := tr
  have defn : twist A g = (A g).det • A g := rfl
  rcases det_sign _ orth with h | h
  · rw [defn, h, one_smul]
    exact ⟨orth, h, n, hn⟩
  · rw [defn, h, neg_one_smul]
    refine ⟨by rw [Matrix.transpose_neg, neg_mul_neg, orth], ?_, -n, ?_⟩
    · rw [det_neg, h]
      norm_num
    · rw [Matrix.trace_neg, hn, Int.cast_neg]

theorem matrix_point_group_input [Finite G] (A : G →* M) (faith : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * A g = 1) (tr : ∀ g, integral (A g)) :
    ∃ (R : Type) (_grp : Group R) (_fin : Fintype R) (B : R →* M)
      (pr : G →* R) (sign : G → Bool),
      Function.Injective B ∧ (∀ r, (B r)ᵀ * B r = 1) ∧ (∀ r, (B r).det = 1) ∧
      (∀ r, integral (B r)) ∧ Function.Injective (fun g => (pr g, sign g)) ∧
      ∀ g, sign (g * g) = sign 1 := by
  let f := (twist A).toHomUnits
  let B : f.range →* M := (Units.coeHom M).comp f.range.subtype
  let sign : G → Bool := fun g => decide ((A g).det = 1)
  have fin : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have props (r : f.range) : (B r)ᵀ * B r = 1 ∧ (B r).det = 1 ∧ integral (B r) := by
    obtain ⟨g, rfl⟩ := f.rangeRestrict_surjective r
    exact twist_properties A g (orth g) (tr g)
  refine ⟨f.range, inferInstance, Fintype.ofFinite _, B, f.rangeRestrict, sign,
    fun _ _ h => Subtype.ext (Units.ext h), fun r => (props r).1,
    fun r => (props r).2.1, fun r => (props r).2.2, ?_, ?_⟩
  · intro g h eq
    obtain ⟨ef, es⟩ := Prod.mk.inj eq
    have e : (A g).det • A g = (A h).det • A h := congrArg B ef
    apply faith
    rcases det_sign _ (orth g) with hg | hg <;> rcases det_sign _ (orth h) with hh | hh <;>
      norm_num [sign, hg, hh] at e es <;> assumption
  · intro g
    rcases det_sign _ (orth g) with h | h <;> simp [sign, map_mul, det_mul, h]

/-- The lattice basis supplies the dimension. Its integer span is
preserved by the action, which may include reflections. -/
theorem point_group_input [Finite G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E) (pres : ∀ g x, x ∈ lattice L → ρ g x ∈ lattice L) :
    ∃ (R : Type) (_grp : Group R) (_fin : Fintype R) (B : R →* M)
      (pr : G →* R) (sign : G → Bool),
      Function.Injective B ∧ (∀ r, (B r)ᵀ * B r = 1) ∧ (∀ r, (B r).det = 1) ∧
      (∀ r, integral (B r)) ∧ Function.Injective (fun g => (pr g, sign g)) ∧
      ∀ g, sign (g * g) = sign 1 := by
  have finite : FiniteDimensional ℝ E := Module.Finite.of_basis L
  have dim : Module.finrank ℝ E = 3 := by rw [Module.finrank_eq_card_basis L, Fintype.card_fin]
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  exact matrix_point_group_input (matrices b ρ) (matrices_faithful b faith)
    (matrices_orthogonal b ρ) (matrices_integral b ρ L pres)

end
end PairLab.AxisOrders
