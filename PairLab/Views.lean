module

public import PairLab.SpatialBounds
public import PairLab.RealData

@[expose] public section

/-! Retained exact views are obtained with every origin and every element
of the actual two-point stabilizer. We may enlarge any finite query list
by these views before doing interpolation. -/
namespace PairLab.Periodic
open Geometry RealData PairStabilizer LocalModel Orientation
open scoped Classical Matrix
noncomputable section

variable {B I G : Type} [Fintype B] [Group G] [DistribMulAction G Space]
    (a : B → Space)

abbrev D := displacements q (b a)
abbrev J₀ (G : Type) [Group G] [DistribMulAction G Space] := J G q (b a)
abbrev Extra (G : Type) [Group G] [DistribMulAction G Space] (I : Type) :=
  I ⊕ (J₀ a G × B)

def directions (p : I → G) : Extra a G I → G := Sum.elim p (fun z => z.1.val)
def centers (G : Type) [Group G] [DistribMulAction G Space] (x : I → Space) :
    Extra a G I → Space := Sum.elim x (fun z => a z.2)

def listView (p : I → G) (x : I → Space) :=
  CommonRead.view a (directions a p) (centers a G x)

theorem boolean (p : I → G) (x : I → Space) (i : Extra a G I) :
    Rooted.Boolean (listView a p x i) := by
  intro y
  unfold listView
  rw [RealData.view]
  split <;> simp

theorem exact_one (full : Full (b a)) (p : I → G) (x : I → Space) (j : Extra a G I)
    (g : J₀ a G) (hg : directions a p j = g.val) (i : B)
    (hi : q (centers a G x j) = b a i) (y : Space) :
    listView a p x j y = 1 ↔ matchesAt a q g.val i y := by
  rw [listView,view_one,hg,hi]
  exact exists_congr fun k => by
    rw [b_apply,b_apply,← eq_sub_iff_add_eq,← map_sub,
      ← quotient_eq full g,smul_inv_smul]

theorem actual_root (_p : I → G) (x : I → Space)
    (roots : ∀ i, x i ∈ CommonRead.points a) (j : Extra a G I) :
    ∃ i, q (centers a G x j) = b a i := by
  cases j with
  | inl i => exact (point_iff a _).mp (roots i)
  | inr k => exact ⟨k.2,rfl⟩

theorem on_target (full : Full (b a)) (p : I → G) (x : I → Space)
    (roots : ∀ i, x i ∈ CommonRead.points a) (j : Extra a G I)
    (hj : Agree (D a) (directions a p j) 1) (F : Finset Space) :
    View G q (b a) a F (listView a p x j) := by
  obtain ⟨i,hi⟩ := actual_root a p x roots j
  let g : J₀ a G := ⟨_,hj⟩
  exact ⟨g,i,fun y _ => exact_one a full p x j g rfl i hi y⟩

theorem back_to_table (full : Full (b a)) (p : I → G) (x : I → Space)
    (F : Finset Space) (v : Space → ℝ) (hv : Rooted.Boolean v)
    (correct : View G q (b a) a F v) :
    ∃ j : Extra a G I, Agree (D a) (directions a p j) 1 ∧
      ∀ y ∈ F, v y = listView a p x j y := by
  obtain ⟨g,i,c⟩ := correct
  let j : Extra a G I := Sum.inr (g,i)
  refine ⟨j,g.property,?_⟩
  intro y hy
  have h : v y = 1 ↔ listView a p x j y = 1 :=
    (c y hy).trans (exact_one a full p x j g rfl i rfl y).symm
  rcases hv y with hz | hz <;> rcases boolean a p x j y with he | he <;>
    simp [hz,he] at h ⊢

variable {W : Type} {n h : ℕ}

abbrev Prepared (p : I → G) (x : I → Space) (n h : ℕ)
    (o : Degree.Orientation Space Space W) :=
  Assembled.Ready (D a) (directions a p) (listView a p x) n h o

/-- If all queried locations are in the inspected patch then a correct
view has filter value one. Even a view not supplied by the original list
is covered by the supplementary rows. -/
theorem retained {p : I → G} {x : I → Space} (full : Full (b a))
    {o : Degree.Orientation Space Space W} (r : Prepared a p x n h o)
    (F : Finset Space) (locality : ∀ v w, (∀ y ∈ F, v y = w y) →
      MvPolynomial.eval v (o.poly o.pair) = MvPolynomial.eval w (o.poly o.pair))
    (v : Space → ℝ) (hv : Rooted.Boolean v) (correct : View G q (b a) a F v) :
    MvPolynomial.eval v (o.poly o.pair) = 1 := by
  obtain ⟨j,hj,eq⟩ := back_to_table a full p x F v hv correct
  rw [locality v (listView a p x j) eq, r.correct j, selected,ite_eq_left hj,Rat.cast_one]

variable [Fintype I]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem all_readings (sp : Spatial G q E) (full : Full (b a)) (p : I → G) (x : I → Space)
    (sep : ∀ i j r, a i - a j = embed r → i = j)
    (M : G → FifthPoint.Transform) (mat : ∀ g y, g⁻¹ • y = M g *ᵥ y)
    (rat : ∀ g, FifthPoint.RationalMatrix (M g)) (det : ∀ g, |(M g).det| = 1) :
    Nonempty (Readings.CommonCell (D a) (directions a p) (listView a p x)) := by
  let _ : Finite (J G q (b a)) :=
    (SpatialBounds.symmetry_structure sp.e sp.ρ sp.faithful sp.equivariant q sp.L sp.lattice full).1
  let _ := Fintype.ofFinite (J G q (b a))
  obtain ⟨_,_,C,_⟩ := RealData.common a (directions a p) (centers a G x) sep
    (fun i => M (directions a p i)) (fun i => mat _) (fun i => rat _) (fun i => det _)
  exact ⟨C⟩

end
end PairLab.Periodic
