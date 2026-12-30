module
public import PairLab.Views

@[expose] public section

/-! From an integral orientation group and a finite table of rational
motions to actual root readings. No separate cell, common-index, orbit
size, reconstruction, or interpolation hypothesis is used. -/
namespace PairLab.Periodic
open Geometry RealData LocalModel PairStabilizer Orientation
open scoped Matrix Classical
noncomputable section

variable {B I G E R : Type} [Fintype B] [Group G] [DistribMulAction G Space]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CommRing R] [IsDomain R] [CharZero R]

/-- The group is allowed to be infinite. It acts orthogonally in the
ambient metric and by rational matrices in period coordinates. -/
structure System (G E R : Type) [Group G] [DistribMulAction G Space]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CommRing R] where
  s : Spatial G q E
  M : G → FifthPoint.Transform
  mat : ∀ g y, g⁻¹ • y = M g *ᵥ y
  rat : ∀ g, FifthPoint.RationalMatrix (M g)
  det : ∀ g, |(M g).det| = 1
  z : G
  central : ∀ x : Space, z • x = -x
  A : G →* Torsion.Mat R
  faithful : Function.Injective A
  l : Graded.Levels
  c : Fin 3 → R
  orth : ∀ g, (A g)ᵀ * Graded.weighted l 5 c * A g = Graded.weighted l 5 c
  residue : R →+* ZMod 5
  unit : ∀ i, residue (c i) ≠ 0
  integral : R →+* ℚ
  inj : Function.Injective integral

section
variable (sp : Spatial G q E)
include sp
theorem faithful_action : FaithfulSMul G Space := by
  constructor
  intro g h eq
  apply sp.faithful
  ext y
  obtain ⟨x,rfl⟩ := sp.e.surjective y
  rw [← sp.equivariant, ← sp.equivariant,eq]
end

theorem central_ne (z : G) (hz : ∀ x : Space, z • x = -x) : z ≠ 1 := by
  intro h
  have he := congrFun (hz (fun _ => 1)) 0
  rw [h,one_smul] at he
  exact absurd (show (1:ℝ) = -1 from he) (by norm_num)

variable [Fintype I] [Nonempty B] (sys : System G E R) (a : B → Space)
    (p : I → G) (x : I → Space)

abbrev order (G : Type) [Group G] [DistribMulAction G Space] (a : B → Space) :=
  Nat.card (Sym G (D a))

theorem arithmetic (sep : ∀ i j r, a i - a j = embed r → i = j) (full : Full (b a)) :
    let h := order G a
    0 < h ∧ Even h ∧ h ≤ 48 ∧
    ∃ (H : Subgroup G) (n : ℕ) (tag : G → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      (∀ g ∈ H, (sys.residue.mapMatrix (sys.A g))^25 = 1) ∧ Upper.Free H ∧
      ∀ (L : Type) [DivisionRing L] (e : MonoidAlgebra ℚ H →+* L), Function.Injective e →
      ∃ (W : Type) (o : Degree.Orientation Space Space W), Prepared a p x n h o := by
  let s := sys.s
  let _ : FaithfulSMul G Space := faithful_action s
  obtain ⟨fin,sz,_⟩ := SpatialBounds.symmetry_structure s.e s.ρ s.faithful s.equivariant
    q s.L s.lattice full
  let _ := Fintype.ofFinite (J G q (b a))
  obtain ⟨hit,hf,stab⟩ := SpatialBounds.inputs s.e s.ρ s.faithful s.equivariant q s.L
    s.lattice (b a)
  obtain ⟨pool⟩ := all_readings a s full p x sep sys.M sys.mat sys.rat sys.det
  obtain ⟨pos,even,H,n,tag,hn,sur,lab,pow,free,make⟩ :=
    Upper.from_periodic_data sys.residue sys.unit sys.A sys.faithful sys.orth sys.integral
      sys.inj q (b a) (RealData.injective a sep) (fun _ _ => Iff.rfl) sys.z
      (central_ne _ sys.central) sys.central hit hf stab pool
  refine ⟨pos,even,sz,H,n,tag,hn,sur,lab,pow,free,?_⟩
  intro L inst e he
  obtain ⟨W,o,r,_⟩ := make L e he
  exact ⟨W,o,r⟩

end
end PairLab.Periodic
