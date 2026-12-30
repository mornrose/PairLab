module

public import PairLab.Centre
public import PairLab.TorusChoice
public import PairLab.LatticePoint

@[expose] public section

/-! The stabilizer of the two-point counts acts on the finite difference
set in the period quotient. Only the occupied points need lifts to X.
The quotient itself may be infinite. -/

namespace PairLab.PairStabilizer
open Orientation
open scoped Classical
noncomputable section

variable {X Y B G : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype B]
    [Group G] [DistribMulAction G X]

/-- The finite occupied subset in the translation quotient. -/
def Occupied (b : B → Y) : Finset Y := Finset.univ.image b

def Full (b : B → Y) : Prop :=
  ∀ t : Y, (∀ y, y ∈ Occupied b ↔ y + t ∈ Occupied b) → t = 0

def displacements (q : X →+ Y) (b : B → Y) (i : B) : Set X :=
  {x | ∃ j, b i + q x = b j}

def differences (b : B → Y) : Finset Y :=
  Finset.univ.image fun ij : B × B => b ij.2 - b ij.1

def symmetry (G : Type) [Group G] [DistribMulAction G X] (D : B → Set X) : Subgroup G where
  carrier := {g | Agree D g 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g k hg hk
    apply (Centre.agree_iff _).mpr
    intro x
    rw [mul_smul, (Centre.agree_iff _).mp hg, (Centre.agree_iff _).mp hk]
  inv_mem' := by
    intro g hg
    apply (Centre.agree_iff _).mpr
    intro x
    simpa only [smul_inv_smul] using ((Centre.agree_iff _).mp hg (g⁻¹ • x)).symm

theorem mem_symmetry {D : B → Set X} (g : G) :
    g ∈ symmetry G D ↔ ∀ x, pair D (g • x) = pair D x :=
  Centre.agree_iff g

theorem symmetry_card (G : Type) [Group G] [DistribMulAction G X] (D : B → Set X) :
    Nat.card (symmetry G D) = Nat.card (Sym G D) := rfl

abbrev J (G : Type) [Group G] [DistribMulAction G X] (q : X →+ Y) (b : B → Y) :=
  symmetry G (displacements q b)

variable {q : X →+ Y} {b : B → Y}

theorem mem_differences (t : Y) : t ∈ differences b ↔ ∃ i j, b i + t = b j := by
  rw [differences, Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩, _, rfl⟩
    exact ⟨i, j, add_sub_cancel _ _⟩
  · rintro ⟨i, j, h⟩
    exact ⟨(i, j), Finset.mem_univ _, by change b j - b i = t; rw [← h, add_sub_cancel_left]⟩

theorem mem_iff_pair_ne (q : X →+ Y) (b : B → Y) (x : X) :
    q x ∈ differences b ↔ pair (displacements q b) x ≠ 0 := by
  rw [mem_differences, PairSeed.pair_ne_zero_iff]
  rfl

private theorem shift_iff {A : Finset Y} {t : Y} (maps : ∀ y ∈ A, y + t ∈ A) (y : Y) :
    y ∈ A ↔ y + t ∈ A := by
  have eq : A.image (fun z => z + t) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact maps _ hx
    · rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  refine ⟨maps y, ?_⟩
  intro hy
  rw [← eq] at hy
  obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hy
  exact add_right_cancel h ▸ hz

/-- A maximal pair reading detects a period relative to the complete
period quotient. This step does not require the point labels to be distinct. -/
theorem pair_max (q : X →+ Y) (full : Full b) (x : X) :
    pair (displacements q b) x = (Fintype.card B : ℚ) ↔ q x = 0 := by
  unfold pair
  rw [Nat.cast_inj, ← Finset.card_univ, Finset.card_filter_eq_iff]
  constructor
  · intro h
    apply full (q x)
    apply shift_iff
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj⟩ := h i (Finset.mem_univ _)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩
  · intro h i _
    exact ⟨i, by rw [h, add_zero]⟩

theorem ker_iff (full : Full b) (g : J G q b) (x : X) :
    g.val • x ∈ q.ker ↔ x ∈ q.ker := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← pair_max q full, ← pair_max q full,
    (mem_symmetry g.val).mp g.property]

theorem quotient_eq (full : Full b) (g : J G q b) (x y : X) :
    q (g.val • x) = q (g.val • y) ↔ q x = q y := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := q x), ← map_sub, ← map_sub, ← smul_sub]
  exact ker_iff full g _

theorem moves_difference (g : J G q b) (x : X) :
    q (g.val • x) ∈ differences b ↔ q x ∈ differences b := by
  rw [mem_iff_pair_ne, mem_iff_pair_ne, (mem_symmetry g.val).mp g.property]

/-- Lifts are required only for the original occupied sites. -/
def Liftable (q : X →+ Y) (b : B → Y) : Prop := ∀ i, ∃ x : X, q x = b i

omit [Fintype B] in
theorem liftable_of_surjective (onto : Function.Surjective q) (b : B → Y) :
    Liftable q b := fun i => onto (b i)

omit [Fintype B] in
def representative (hl : Liftable q b) (i : B) := (hl i).choose

omit [Fintype B] in
theorem representative_eq (hl : Liftable q b) (i : B) : q (representative hl i) = b i :=
  (hl i).choose_spec

theorem lift_exists (hl : Liftable q b) (x : differences b) : ∃ v, q v = x.val := by
  obtain ⟨i, j, h⟩ := (mem_differences x.val).mp x.property
  exact ⟨representative hl j - representative hl i,
    by rw [map_sub, representative_eq, representative_eq, ← h, add_sub_cancel_left]⟩

def lift (hl : Liftable q b) (x : differences b) := (lift_exists hl x).choose

theorem lift_eq (hl : Liftable q b) (x : differences b) : q (lift hl x) = x.val :=
  (lift_exists hl x).choose_spec

def move (hl : Liftable q b) (g : J G q b) (x : differences b) : differences b :=
  ⟨q (g.val • lift hl x), (moves_difference g _).mpr (by rw [lift_eq]; exact x.property)⟩

theorem move_of_lift (full : Full b) (hl : Liftable q b) (g : J G q b)
    {x : differences b} {v : X} (hv : q v = x.val) :
    (move hl g x).val = q (g.val • v) :=
  (quotient_eq full g _ _).mpr ((lift_eq hl x).trans hv.symm)

/-- The action is defined on the actual subset of the quotient. No
compatibility of a subsequent finite compression with this action is used. -/
@[instance_reducible] def action (G : Type) [Group G] [DistribMulAction G X]
    (full : Full b) (hl : Liftable q b) :
    MulAction (J G q b) (differences b) where
  smul := move hl
  one_smul x := by
    apply Subtype.ext
    change q ((1 : G) • lift hl x) = x.val
    rw [one_smul, lift_eq]
  mul_smul g h x := by
    apply Subtype.ext
    change q ((g.val * h.val) • lift hl x) = (move hl g (move hl h x)).val
    rw [mul_smul]
    exact (move_of_lift full hl g (x := move hl h x) (v := h.val • lift hl x) rfl).symm

theorem preserves (G : Type) [Group G] [DistribMulAction G X] (full : Full b)
    (hl : Liftable q b) :
    letI := action G full hl
    TorusChoice.Preserves (J G q b) (fun x : differences b => x.val) := by
  let inst := action G full hl
  intro g w x y z
  have eq := quotient_eq full g (lift hl w - lift hl x) (lift hl y - lift hl z)
  simp only [smul_sub, map_sub, lift_eq] at eq
  exact eq

/-- The original occupancy, rooted at any one of its own points. -/
def delta (b : B → Y) (i j : B) : differences b :=
  ⟨b j - b i, Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩⟩

def target (b : B → Y) (i : B) := Finset.univ.image (delta b i)

theorem card_target (inj : Function.Injective b) (i : B) :
    (target b i).card = Fintype.card B := by
  have f : Function.Injective (delta b i) := by
    intro j k h
    exact inj (sub_left_inj.mp (show b j - b i = b k - b i from congrArg Subtype.val h))
  rw [target, Finset.card_image_of_injective _ f, Finset.card_univ]

theorem target_contains_zero (b : B → Y) (i : B) :
    (0 : Y) ∈ (target b i).image Subtype.val :=
  Finset.mem_image.mpr ⟨delta b i i, Finset.mem_image_of_mem _ (Finset.mem_univ _), sub_self _⟩

/-- A pair-preserving orientation and a translation in the original
quotient, expressed using any representatives of the occupied sites. -/
def Selected (G : Type) [Group G] [DistribMulAction G X] (q : X →+ Y)
    (b : B → Y) (r : B → X) (T : Finset (differences b)) : Prop :=
  ∃ (g : G) (_ : Agree (displacements q b) g 1) (t : Y), ∀ x : Y,
    x ∈ T.image Subtype.val ↔ ∃ j, q (g • r j) = x + t

theorem moved_target (full : Full b) (hl : Liftable q b)
    (r : B → X) (hr : ∀ i, q (r i) = b i) (g : J G q b) (i : B) (x : Y) :
    letI := action G full hl
    x ∈ (TargetSize.image g (target b i)).image Subtype.val ↔
      ∃ j, q (g.val • r j) = x + q (g.val • r i) := by
  let inst := action G full hl
  have val (j : B) : (g • delta b i j : differences b).val =
      q (g.val • r j) - q (g.val • r i) := by
    rw [← map_sub, ← smul_sub]
    exact move_of_lift full hl g (x := delta b i j) (by rw [map_sub, hr, hr]; rfl)
  simp only [TargetSize.image, target, Finset.image_image, Function.comp_apply,
    Finset.mem_image, Finset.mem_univ, true_and, val, sub_eq_iff_eq_add]

theorem correct_iff (G : Type) [Group G] [DistribMulAction G X] (full : Full b)
    (hl : Liftable q b) (r : B → X) (hr : ∀ i, q (r i) = b i) (i : B)
    (T : Finset (differences b)) :
    letI := action G full hl
    TorusChoice.correct (J G q b) Subtype.val (target b i) T ↔ Selected G q b r T := by
  let inst := action G full hl
  constructor
  · rintro ⟨g, t, h⟩
    refine ⟨g.val, g.property, t + q (g.val • r i), ?_⟩
    intro x
    rw [h, moved_target full hl r hr g i, add_assoc]
  · rintro ⟨g, hg, t, h⟩
    let a : J G q b := ⟨g, hg⟩
    refine ⟨a, t - q (g • r i), ?_⟩
    intro x
    rw [h, moved_target full hl r hr a i, add_assoc]
    change _ ↔ ∃ j, q (g • r j) = x + (t - q (g • r i) + q (g • r i))
    rw [sub_add_cancel]

def Rooted (G : Type) [Group G] [DistribMulAction G X] (q : X →+ Y)
    (b : B → Y) (r : B → X) (T : Finset (differences b)) : Prop :=
  ∃ (g : G) (_ : Agree (displacements q b) g 1) (i : B), ∀ x : Y,
    x ∈ T.image Subtype.val ↔ ∃ j, q (g • (r j - r i)) = x

theorem rooted_iff (G : Type) [Group G] [DistribMulAction G X] (q : X →+ Y)
    (b : B → Y) (r : B → X) (T : Finset (differences b)) :
    Rooted G q b r T ↔ Selected G q b r T ∧ 0 ∈ T.image Subtype.val := by
  constructor
  · rintro ⟨g, hg, i, h⟩
    refine ⟨⟨g, hg, q (g • r i), fun x => ?_⟩, (h 0).mpr ⟨i, ?_⟩⟩
    · simp only [h, smul_sub, map_sub, sub_eq_iff_eq_add]
    · rw [sub_self, smul_zero, map_zero]
  · rintro ⟨⟨g, hg, t, h⟩, zero⟩
    obtain ⟨i, hi⟩ := (h 0).mp zero
    rw [zero_add] at hi
    exact ⟨g, hg, i, fun x => by simp only [h, smul_sub, map_sub, hi, sub_eq_iff_eq_add]⟩

theorem origin_mem (b : B → Y) (i : B) (T : Finset (differences b)) :
    0 ∈ T.image Subtype.val ↔ delta b i i ∈ T := by
  have ov : (delta b i i).val = 0 := sub_self _
  constructor
  · intro ht
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp ht
    have eq : a = delta b i i := Subtype.ext (he.trans ov.symm)
    exact eq ▸ ha
  · exact fun ht => Finset.mem_image.mpr ⟨_, ht, ov⟩

theorem inversion [FaithfulSMul G X] (q : X →+ Y) (inj : Function.Injective b)
    (z : G) (hz : z ≠ 1) (neg : ∀ x : X, z • x = -x)
    (fin : Finite (J G q b)) :
    0 < Nat.card (Sym G (displacements q b)) ∧ Even (Nat.card (Sym G (displacements q b))) ∧
      (Nat.card (Sym G (displacements q b)) = 2 → Low G (displacements q b)) :=
  Centre.inversion z hz neg (Centre.pair_even q b inj (fun _ _ => Iff.rfl)) fin

section Lattice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DistribMulAction G E] {q : E →+ Y}

/-- The physical action need only be given on the ambient space. Its
restriction to the pair stabilizer preserves the full period lattice,
so even if G is infinite, this stabilizer is a crystallographic point group. -/
theorem point_group (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (compat : ∀ g x, ρ g x = g • x) (L : Module.Basis (Fin 3) ℝ E)
    (periods : ∀ x, x ∈ q.ker ↔ x ∈ AxisOrders.lattice L) (full : Full b) :
    Finite (J G q b) ∧ Nat.card (Sym G (displacements q b)) ≤ 48 ∧
      ∃ N : Subgroup (J G q b), N.Normal ∧ N.index ≤ 6 ∧
        Nat.card N ≤ 8 ∧ Characters.Elementary N := by
  let f := ρ.comp (J G q b).subtype
  have inj : Function.Injective f := faith.comp Subtype.val_injective
  have hg (g : J G q b) (x : E) (hx : x ∈ AxisOrders.lattice L) :
      f g x ∈ AxisOrders.lattice L := by
    change ρ g.val x ∈ _
    rw [compat, ← periods, ker_iff full g]
    exact (periods _).mpr hx
  exact LatticePoint.classification f inj L hg

end Lattice

open Compression Degree

theorem torus_selector {q : X →+ Torus} {b : B → Torus}
    (full : Full b) (r : B → X) (hr : ∀ i, q (r i) = b i) (i : B)
    [Fintype (J G q b)] {N : Subgroup (J G q b)} [N.Normal]
    (elementary : Characters.Elementary N) (idx : N.index ≤ 6)
    (size : Nat.card (Sym G (displacements q b)) ≤ 48) :
    ∃ p : Poly (differences b), p.totalDegree ≤ selectorCost (Nat.card (Sym G (displacements q b))) ∧
      (∀ T, Selected G q b r T → MvPolynomial.eval (available T) p = 0) ∧
      ∀ T, ¬ Selected G q b r T → 1 ≤ MvPolynomial.eval (available T) p := by
  have hl : Liftable q b := fun j => ⟨r j, hr j⟩
  let inst := action G full hl
  have eq : Nat.card (Sym G (displacements q b)) = Fintype.card (J G q b) :=
    Nat.card_eq_fintype_card (α := J G q b)
  rw [eq] at size ⊢
  obtain ⟨p, hp, hz, ho⟩ := TorusChoice.torus_selector (differences b)
    elementary idx size (preserves G full hl) (target b i)
  exact ⟨p, hp, fun T h => hz T ((correct_iff G full hl r hr i T).mpr h),
    fun T h => ho T (fun he => h ((correct_iff G full hl r hr i T).mp he))⟩

/-- Include the origin test without increasing the degree. Both the
occupancy selector and the origin penalty are nonnegative on all assignments. -/
theorem rooted_selector {q : X →+ Torus} {b : B → Torus}
    (full : Full b) (r : B → X) (hr : ∀ i, q (r i) = b i) (i : B)
    [Fintype (J G q b)] {N : Subgroup (J G q b)} [N.Normal]
    (elementary : Characters.Elementary N) (idx : N.index ≤ 6)
    (size : Nat.card (Sym G (displacements q b)) ≤ 48) :
    ∃ p : Poly (differences b), p.totalDegree ≤ selectorCost (Nat.card (Sym G (displacements q b))) ∧
      (∀ T, Rooted G q b r T → MvPolynomial.eval (available T) p = 0) ∧
      ∀ T, ¬ Rooted G q b r T → 1 ≤ MvPolynomial.eval (available T) p := by
  obtain ⟨p, hp, hz, ho⟩ := torus_selector full r hr i elementary idx size
  let o := delta b i i
  have root := origin_mem b i
  let fee : Poly (differences b) := 1 + MvPolynomial.C (-1) * MvPolynomial.X o
  have fee_degree : fee.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((scale_le _ _).trans (MvPolynomial.totalDegree_X _).le))
  have positive : 0 < Nat.card (Sym G (displacements q b)) :=
    Nat.card_pos (α := J G q b)
  have fee_value (T : Finset (differences b)) :
      MvPolynomial.eval (available T) fee = if o ∈ T then 0 else 1 := by
    by_cases h : o ∈ T <;> simp [fee, available, h]
  refine ⟨p + fee, (MvPolynomial.totalDegree_add _ _).trans
    (max_le hp (fee_degree.trans (by unfold selectorCost; omega))), ?_, ?_⟩
  · intro T h
    obtain ⟨sel, mem⟩ := (rooted_iff G q b r T).mp h
    rw [map_add, hz T sel, fee_value, ite_eq_left ((root T).mp mem), add_zero]
  · intro T h
    rw [map_add, fee_value]
    by_cases sel : Selected G q b r T
    · have hn : o ∉ T := fun mem => h ((rooted_iff G q b r T).mpr ⟨sel, (root T).mpr mem⟩)
      rw [hz T sel, zero_add, ite_eq_right hn]
    · exact (ho T sel).trans (le_add_of_nonneg_right (by split <;> norm_num))

/-- End-to-end selector for the displacement quotient. No point-group order,
normal subgroup, induced finite action, or a priori finiteness of G is supplied. -/
theorem lattice_selector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DistribMulAction G E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (compat : ∀ g x, ρ g x = g • x) (L : Module.Basis (Fin 3) ℝ E)
    {q : E →+ Torus} (periods : ∀ x, x ∈ q.ker ↔ x ∈ AxisOrders.lattice L)
    {b : B → Torus} (full : Full b) (r : B → E) (hr : ∀ i, q (r i) = b i) (i : B) :
    ∃ p : Poly (differences b), p.totalDegree ≤ selectorCost (Nat.card (Sym G (displacements q b))) ∧
      (∀ T, Rooted G q b r T → MvPolynomial.eval (available T) p = 0) ∧
      ∀ T, ¬ Rooted G q b r T → 1 ≤ MvPolynomial.eval (available T) p := by
  obtain ⟨fin, size, N, normal, idx, _, elementary⟩ := point_group ρ faith compat L periods full
  let inst : Fintype (J G q b) := Fintype.ofFinite _
  exact rooted_selector full r hr i elementary idx size

end
end PairLab.PairStabilizer
