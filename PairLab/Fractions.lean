module

public import PairLab.Operators
public import PairLab.FiveSystem
public import PairLab.Verified
@[expose] public section

/-! An embedding for the arithmetic subgroup that is actually returned
by the orientation construction, including rings presented abstractly. -/
namespace PairLab.Fractions
open Geometry Matrix
open scoped Classical
noncomputable section

variable {R G : Type} [CommRing R] [Group G] (ρ : R →+* ZMod 5)
  (ι : R →+* ℚ) (inj : Function.Injective ι)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

include inj in
theorem numerator (x : R) : x * ((ι x).den : R) = ((ι x).num : R) := by
  apply inj
  rw [map_mul,map_natCast,map_intCast,Rat.mul_den_eq_num]

include inj ρ in
theorem integral (x : R) : ι x ∈ FiveBasis.R := by
  rw [FiveBasis.mem_R]
  intro hd
  have e := congrArg ρ (numerator ι inj x)
  rw [map_mul,map_natCast,map_intCast,(ZMod.natCast_eq_zero_iff _ 5).mpr hd,mul_zero] at e
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp e.symm
  have hnum : 5 ∣ (ι x).num.natAbs := by
    obtain ⟨z,hz⟩ := hn
    rw [hz, Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact (by decide : ¬ 5 ∣ 1) ((ι x).reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum hd)

def localize (ρ : R →+* ZMod 5) (ι : R →+* ℚ) (inj : Function.Injective ι) :
    R →+* FiveBasis.R := ι.codRestrict FiveBasis.R (integral ρ ι inj)

theorem localize_inj : Function.Injective (localize ρ ι inj) :=
  fun _ _ h => inj (congrArg Subtype.val h)

theorem residue (x : R) :
    FiveForm.residue (localize ρ ι inj x) = ρ x := by
  have hn : (((ι x).den : ℕ) : ZMod 5) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp ((FiveBasis.mem_R _).mp (integral ρ ι inj x))
  apply mul_right_cancel₀ hn
  have e (f : R →+* ZMod 5) : f x * ((ι x).den : ZMod 5) = ((ι x).num : ZMod 5) := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg f (numerator ι inj x)
  exact (e (FiveForm.residue.comp (localize ρ ι inj))).trans (e ρ).symm

include inj in
theorem embedding (A : G →* Torsion.Mat R) (faith : Function.Injective A)
    (H : Subgroup G) (power : ∀ g ∈ H, (ρ.mapMatrix (A g))^25 = 1) :
    ∃ (L : Type) (_ : DivisionRing L) (e : MonoidAlgebra ℚ H →+* L), Function.Injective e := by
  let B := (localize ρ ι inj).mapMatrix.toMonoidHom.comp A
  have hi : Function.Injective B := by
    intro g h he
    apply faith
    exact Matrix.ext fun i j => localize_inj ρ ι inj
      (congrArg (fun M => M i j) he)
  apply Operators.subgroup B hi H
  intro g hg
  have eq : FiveForm.residue.mapMatrix (B g) = ρ.mapMatrix (A g) :=
    Matrix.ext fun i j => residue ρ ι inj (A g i j)
  rw [eq]
  exact power g hg

section
variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype B]
    (L : Module.Basis (Fin 3) ℝ E) (a : B → Space) (i : B)
open Periodic Assembled Certificate Verified WindowInputs

/-- The group, action and placement table below come from a genuine
five-point frame. No given integral representation and no input division
ring are used. The conclusion concerns finite windows and observation systems. -/
def Certified (s : FiveSystem.Setup L a i) : Prop :=
  letI := s.coordinateAction
  letI := s.enumeration
  let h := Periodic.order s.group a
  0 < h ∧ Even h ∧ h ≤ 48 ∧
    ∃ (H : Subgroup s.group) (n : ℕ) (tag : s.group → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      Upper.Free H ∧
      (∃ (K : Type) (_ : DivisionRing K) (e : MonoidAlgebra ℚ H →+* K), Function.Injective e) ∧
      ∃ (W : Type) (o : Degree.Orientation Space Space W)
        (r : Prepared a s.direction s.root n h o),
      ∀ V : Finset Space, ∃ Q : Finset Space, V ∪ anchors a ⊆ Q ∧
      ∃ P : Degree.Poly Space, P.totalDegree ≤ min (8*h) 48 ∧
      ∀ ε : ℝ, 0 < ε → ∃ inp : Inputs Space h,
        inp.ε = ε ∧ inp.P = P ∧ inp.g = retainedCount a s.direction ∧
        inp.table = table Q ∧ inp.compactSet = cube Q ∧
        SelectedTable a s.direction s.root (V ∪ anchors a) n o r inp ∧
        ∃ w : Coeff, Calibrated (plan r inp) w ∧
          ExactTotal a s.direction s.root (plan r inp) w Q = 0 ∧ Order105 (plan r inp) w ∧
          LocalSelection (plan r inp) w

theorem from_frame (s : FiveSystem.Setup L a i)
    (sep : ∀ j k r, a j - a k = embed r → j = k)
    (full : ∀ v : Space, (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
      ∃ r : Lattice, embed r = v) : Certified L a i s := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  obtain ⟨pos,even,sz,H,n,tag,hi,sur,lab,pow,free,use⟩ :=
    finite_reduction s.periodicSystem a i sep full s.direction s.root s.identity s.root_mem
  have emb := embedding s.periodicSystem.residue s.periodicSystem.integral s.periodicSystem.inj
    s.periodicSystem.A s.periodicSystem.faithful H pow
  refine ⟨pos,even,sz,H,n,tag,hi,sur,lab,free,emb,?_⟩
  obtain ⟨K,inst,e,he⟩ := emb
  exact use K e he

theorem finite105 (sep : ∀ j k r, a j - a k = embed r → j = k)
    (full : ∀ v : Space, (∀ y, y ∈ CommonRead.points a ↔ y + v ∈ CommonRead.points a) →
      ∃ r : Lattice, embed r = v) (N : ℤ) :
    ∃ s : FiveSystem.Setup L a i, N < s.t ∧ Certified L a i s := by
  obtain ⟨s,ht⟩ := FiveSystem.construct L a i N
  exact ⟨s,ht,from_frame L a i s sep full⟩
end

end
end PairLab.Fractions
