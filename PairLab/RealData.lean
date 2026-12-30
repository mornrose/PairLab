module

public import PairLab.CommonRead
public import PairLab.LocalModel

@[expose] public section

/-!
Period-basis coordinates for real periodic point sets. Reduction modulo
one supplies the common quotient used by the finite selector and the
physical root counts. The basis need not be orthogonal.
-/
namespace PairLab.RealData
open Geometry PairStabilizer Compression
open scoped Classical Matrix
noncomputable section

def q : Space →+ Torus :=
  axes (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))

theorem q_apply (x : Space) (i : Fin 3) : q x i = (x i : UnitAddCircle) := rfl

theorem onto : Function.Surjective q := by
  intro t
  choose x hx using fun i => QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (1 : ℝ)) (t i)
  exact ⟨x, funext hx⟩

theorem ker (x : Space) : x ∈ q.ker ↔ ∃ r : Lattice, embed r = x := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have hi (i : Fin 3) : ∃ z : ℤ, z • (1 : ℝ) = x i :=
      (AddCircle.coe_eq_zero_iff _).mp (congrFun h i)
    choose r hr using hi
    exact ⟨r, funext fun i => by simpa only [embed, zsmul_eq_mul, mul_one] using hr i⟩
  · rintro ⟨r, rfl⟩
    funext i
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨r i, by simp [embed]⟩

theorem q_zero_iff (x : Space) : q x = 0 ↔ ∃ r : Lattice, embed r = x := ker x

theorem q_eq (x y : Space) : q x = q y ↔ ∃ r : Lattice, x = y + embed r := by
  rw [← sub_eq_zero, ← map_sub, q_zero_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr, add_sub_cancel]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr, add_sub_cancel_left]⟩

variable {B G I : Type} (a : B → Space)

def b (a : B → Space) : B → Torus := q ∘ a

theorem b_apply (i : B) : b a i = q (a i) := rfl

theorem liftable : Liftable q (b a) := fun i => ⟨a i, rfl⟩

theorem injective (sep : ∀ i j r, a i - a j = embed r → i = j) :
    Function.Injective (b a) := by
  intro i j h
  obtain ⟨r, hr⟩ := (q_eq (a i) (a j)).mp h
  exact sep i j r (by rw [hr, add_sub_cancel_left])

theorem injective_iff :
    Function.Injective (b a) ↔ ∀ i j r, a i - a j = embed r → i = j := by
  refine ⟨fun h i j r hr => h ?_, injective a⟩
  exact (q_eq _ _).mpr ⟨r, by rw [← hr, add_sub_cancel]⟩

theorem point_iff (y : Space) : y ∈ CommonRead.points a ↔ ∃ j, q y = b a j := by
  simp only [CommonRead.points, Set.mem_ofPred_eq, b_apply, q_eq]

theorem offsets : CommonRead.offsets a = displacements q (b a) := by
  funext i
  ext u
  change a i + u ∈ CommonRead.points a ↔ ∃ j, b a i + q u = b a j
  rw [point_iff, map_add]
  rfl

section View
variable [Group G] [DistribMulAction G Space] (p : I → G) (x : I → Space)

/-- Pull back the observation before reducing its coordinates modulo one. -/
theorem view (i : I) (y : Space) :
    CommonRead.view a p x i y =
      if ∃ j, q ((p i)⁻¹ • y) + q (x i) = b a j then 1 else 0 := by
  unfold CommonRead.view
  exact ite_congr (propext (by rw [point_iff, map_add])) (fun _ => rfl) (fun _ => rfl)

theorem view_one (i : I) (y : Space) :
    CommonRead.view a p x i y = 1 ↔ ∃ j, q ((p i)⁻¹ • y) + q (x i) = b a j := by
  rw [view]
  split <;> simp_all

theorem view_zero (i : I) (y : Space) :
    CommonRead.view a p x i y = 0 ↔ ¬ ∃ j, q ((p i)⁻¹ • y) + q (x i) = b a j := by
  rw [view]
  split <;> simp_all

theorem common [Fintype B] [Fintype I]
    (sep : ∀ i j r, a i - a j = embed r → i = j)
    (A : I → FifthPoint.Transform) (mat : ∀ i y, (p i)⁻¹ • y = A i *ᵥ y)
    (rat : ∀ i, FifthPoint.RationalMatrix (A i)) (det : ∀ i, |(A i).det| = 1) :
    ∃ (n : ℕ) (_ : 0 < n)
      (C : Readings.CommonCell (displacements q (b a)) p (CommonRead.view a p x)),
      C.k = n ^ 3 := by
  rw [← offsets]
  exact CommonRead.common a p x sep A mat rat det

end View

section Periods
variable [Fintype B]

theorem occupied_iff (y : Space) : y ∈ CommonRead.points a ↔ q y ∈ Occupied (b a) := by
  rw [point_iff]
  simp only [Occupied, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem period_iff (v : Space) :
    (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) ↔
      ∀ t, t ∈ Occupied (b a) ↔ t + q v ∈ Occupied (b a) := by
  simp only [occupied_iff, map_add]
  exact ⟨fun h t => by obtain ⟨y, rfl⟩ := onto t; exact h y, fun h y => h (q y)⟩

/-- Trivial stabilizer of the occupied torus set is equivalent to using
the full period lattice of the given physical point set. -/
theorem full_iff : Full (b a) ↔ ∀ v : Space,
    (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
    ∃ r : Lattice, embed r = v := by
  constructor
  · intro h v hv
    exact (q_zero_iff v).mp (h _ ((period_iff a v).mp hv))
  · intro h t ht
    obtain ⟨v, rfl⟩ := onto t
    exact (q_zero_iff v).mpr (h v ((period_iff a v).mpr ht))

theorem full_periods : Full (b a) ↔ ∀ v : Space,
    (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) ↔
    ∃ r : Lattice, embed r = v := by
  rw [full_iff]
  exact ⟨fun h v => ⟨h v, fun ⟨r, hr⟩ => hr ▸ fun y => (CommonRead.periodic a y r).symm⟩,
    fun h v => (h v).mp⟩

end Periods

section Basis
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a possibly oblique physical basis, the kernel is exactly the
integer span of the three period vectors. -/
theorem lattice (L : Module.Basis (Fin 3) ℝ E) (y : Space) :
    y ∈ q.ker ↔ L.equivFun.symm y ∈ AxisOrders.lattice L := by
  rw [ker]
  constructor
  · rintro ⟨r, rfl⟩
    rw [Module.Basis.equivFun_symm_apply]
    apply Submodule.sum_mem
    intro i _
    change (r i : ℝ) • L i ∈ AxisOrders.lattice L
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ (r i) (Submodule.subset_span (Set.mem_range_self i))
  · intro hy
    choose r hr using AxisOrders.lattice_coordinate L hy
    have hh := L.equivFun.apply_symm_apply y
    rw [Module.Basis.equivFun_apply] at hh
    exact ⟨r, funext fun i => (hr i).symm.trans (congrFun hh i)⟩

variable [Group G] [DistribMulAction G Space]

def spatial (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E)
    (compat : ∀ (g : G) y, L.equivFun.symm (g • y) = ρ g (L.equivFun.symm y)) :
    LocalModel.Spatial G q E where
  ρ := ρ
  faithful := faith
  e := L.equivFun.symm.toAddEquiv
  equivariant := compat
  L := L
  lattice := lattice L

/-- The local selector now takes a physical period condition directly. -/
theorem select [Fintype B] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E)
    (compat : ∀ (g : G) y, L.equivFun.symm (g • y) = ρ g (L.equivFun.symm y))
    (complete : ∀ v : Space, (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
      ∃ r : Lattice, embed r = v) (i : B)
    (A : Rooted.Layout (differences (b a)) Space) :
    ∃ P : Degree.Poly Space,
      P.totalDegree ≤ Degree.selectorCost (Nat.card (Orientation.Sym G (CommonRead.offsets a))) ∧
      ∀ v, Rooted.Boolean v → 0 ≤ MvPolynomial.eval v P ∧
        (MvPolynomial.eval v P = 0 ↔ Selected G q (b a) a (A.occupied v) ∧ A.consistent v) := by
  rw [offsets]
  exact LocalModel.select (spatial ρ faith L compat) ((full_iff a).mpr complete) a
    (fun _ => rfl) i A

end Basis

end
end PairLab.RealData
