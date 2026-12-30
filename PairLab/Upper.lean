module

public import PairLab.Assembled
public import PairLab.Index
public import PairLab.Torsion
public import PairLab.NoFive
public import PairLab.Centre

@[expose] public section

namespace PairLab.Upper
open Matrix Orientation
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {G : Type} [Group G]
    {l : Graded.Levels} {c : Fin 3 → R}

def Free (H : Subgroup G) : Prop :=
  ∀ t : H, ∀ m : ℕ, 0 < m → (H.subtype t)^m = 1 → t = 1

/-- The subgroup is constructed from the integral representation. An embedding
of its rational group algebra is a further hypothesis, not a consequence
of this assertion. -/
theorem finite_index (ρ : R →+* ZMod 5) (hc : ∀ i, ρ (c i) ≠ 0)
    (A : G →* Torsion.Mat R) (faithful : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * Graded.weighted l 5 c * A g = Graded.weighted l 5 c)
    (ι : R →+* ℚ) (hι : Function.Injective ι) :
    ∃ (H : Subgroup G) (n : ℕ) (tag : G → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      (∀ g ∈ H, (ρ.mapMatrix (A g))^25 = 1) ∧ Free H := by
  obtain ⟨H,n,tag,hi,onto,labels,hpow⟩ := Index.index48 ρ hc A orth
  refine ⟨H,n,tag,hi,onto,labels,hpow,?_⟩
  intro t m hm ht
  apply Subtype.ext
  apply faithful
  have e : (A t.val)^m = 1 := by
    change t.val ^ m = 1 at ht
    rw [← map_pow,ht,map_one]
  exact (Torsion.finite_order ρ (Torsion.noFive_of_embedding ι hι NoFive.no_five) _ (hpow t.val t.property) hm e).trans (map_one A).symm

variable {X B I : Type} [AddCommGroup X] [DistribMulAction G X] [FaithfulSMul G X]
    [Fintype B] [Fintype I] {D : B → Set X} {p : I → G} {v : I → X → ℝ}
    {u w : X} {h : ℕ}

def Calibrates (s : Certificate.Scheme X X B) (o : Degree.Orientation X X B) : Prop :=
  ∃ z : Certificate.Coeff, Certificate.Calibrated s z ∧
    ∀ (a : ℝ) (A : Degree.Poly X), A.totalDegree ≤ 1 →
      5 + (Degree.frame o s.h ⟨a,z.M,z.b,z.l,z.c,Certificate.reward s⟩ A s.P).totalDegree ≤ 105

/-- For each choice of orientation and view data, the subgroup and the
index are fixed *before* asking for the division-ring embedding. The resulting
frame coefficient choice is independent of the competitor. -/
theorem reduction (ρ : R →+* ZMod 5) (hc : ∀ i, ρ (c i) ≠ 0)
    (A : G →* Torsion.Mat R) (faithful : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * Graded.weighted l 5 c * A g = Graded.weighted l 5 c)
    (ι : R →+* ℚ) (hι : Function.Injective ι)
    (pos : 0 < h) (even : Even h) (low : h = 2 → Low G D) (order : Nat.card (Sym G D) = h)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hf : ∀ a, (shell G D a).Finite)
    (stab : (stabilizer G u w).Finite) (pool : Readings.CommonCell D p v) :
    ∃ (H : Subgroup G) (n : ℕ) (tag : G → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      (∀ g ∈ H, (ρ.mapMatrix (A g))^25 = 1) ∧ Free H ∧
      ∀ (L : Type) [DivisionRing L] (e : MonoidAlgebra ℚ H →+* L), Function.Injective e →
      ∃ (W : Type) (o : Degree.Orientation X X W) (r : Assembled.Ready D p v n h o),
        ∀ b : Assembled.Inputs X h, Calibrates (Assembled.plan r b) o := by
  obtain ⟨H,n,tag,hi,onto,hlabel,hpow,hfree⟩ := finite_index ρ hc A faithful orth ι hι
  refine ⟨H,n,tag,hi,onto,hlabel,hpow,hfree,?_⟩
  intro L inst e he
  have idx : Fintype.card (Fin n) ≤ 48 := by simpa
  obtain ⟨W,o,r⟩ := Assembled.orientation e he tag onto idx hlabel hfree pos even low order
    hit hf stab pool
  rw [Fintype.card_fin] at r
  exact ⟨W,o,r,fun b => Assembled.calibrated105 r b pos even hi⟩

theorem from_periodic_data {Y : Type} [AddCommGroup Y] (ρ : R →+* ZMod 5) (hc : ∀ i, ρ (c i) ≠ 0)
    (A : G →* Torsion.Mat R) (faithful : Function.Injective A)
    (orth : ∀ g, (A g)ᵀ * Graded.weighted l 5 c * A g = Graded.weighted l 5 c)
    (ι : R →+* ℚ) (hι : Function.Injective ι)
    (q : X →+ Y) (b : B → Y) (inj : Function.Injective b)
    (hd : ∀ i a, a ∈ D i ↔ ∃ j, b i + q a = b j)
    (z : G) (hz : z ≠ 1) (neg : ∀ a : X, z • a = -a)
    (hit : ∃ i, u ∈ D i ∧ w ∈ D i) (hf : ∀ a, (shell G D a).Finite)
    (stab : (stabilizer G u w).Finite) (pool : Readings.CommonCell D p v) :
    let h := Nat.card (Sym G D)
    0 < h ∧ Even h ∧
    ∃ (H : Subgroup G) (n : ℕ) (tag : G → Fin n),
      n ≤ 48 ∧ Function.Surjective tag ∧
      (∀ g k, tag g = tag k ↔ ∃ t : H, H.subtype t * g = k) ∧
      (∀ g ∈ H, (ρ.mapMatrix (A g))^25 = 1) ∧ Free H ∧
      ∀ (L : Type) [DivisionRing L] (e : MonoidAlgebra ℚ H →+* L), Function.Injective e →
      ∃ (W : Type) (o : Degree.Orientation X X W) (r : Assembled.Ready D p v n h o),
        ∀ b : Assembled.Inputs X h, Calibrates (Assembled.plan r b) o := by
  obtain ⟨pos,even,low⟩ := Centre.inversion z hz neg (Centre.pair_even q b inj hd)
    (Centre.finite_sym hit hf stab)
  exact ⟨pos,even,reduction ρ hc A faithful orth ι hι pos even low rfl hit hf stab pool⟩

end
end PairLab.Upper
