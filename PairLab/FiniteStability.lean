module

public import PairLab.Candidate
public import Mathlib.Algebra.Group.PUnit

@[expose] public section

/-!
Finite-cloud stability for the very same canonical arity kernels as in
the cell law. The trivial translation group contributes no extra images.
No separation scale or bounding box is imposed on the finite cloud.
-/
namespace PairLab.FiniteStability
open Geometry Packing Certificate Template
open scoped Classical
noncomputable section

variable {E I B W : Type} [NormedAddCommGroup E]

def cloud (x : I → E) (hx : Function.Injective x) : Cell I PUnit E where
  site := x
  shift := 0
  finite _ := Set.toFinite _
  distinct := by
    intro i j h
    exact Prod.ext (hx (by simpa using h)) (Subsingleton.elim _ _)

theorem cloud_y (x : I → E) (hx : Function.Injective x) :
    (cloud x hx).y = x ∘ Equiv.prodPUnit I := by
  funext z
  change x z.1 + (0 : PUnit →+ E) z.2 = x z.1
  simp

variable [InnerProductSpace ℝ E] {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
  {v : Fin 3 → Space} {t : ℤ} (p : Plan L a v t) (sch : Scheme Space Space W)
  (w : Coeff) (c : ℝ)

/-- Sum all finite rooted contributions first. Restricting each root
to its own observation ball changes none of the fees. -/
theorem total_eq [Fintype I] (x : I → E) (hx : Function.Injective x) :
    Candidate.total p (cloud x hx) sch w c =
      (Fintype.card I : ℝ) + (p.params.law sch w c).family.value I x := by
  let D := p.params.law sch w c
  let C := cloud x hx
  have h : D.family.value I x = D.family.restrict C.y Finset.univ := by
    rw [D.family.restrict_univ, cloud_y]
    exact (D.family.reindex (Equiv.prodPUnit I) x).symm
  unfold Candidate.total
  apply congrArg (_ + ·)
  change _ = D.family.value I x
  rw [h, OrbitLaw.decomp]
  symm
  apply Fintype.sum_equiv (Equiv.prodPUnit I)
  rintro ⟨i, u⟩
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [OrbitLaw.e_eq _ _ _ (Finset.mem_univ _)]
  apply OrbitLaw.fee_restrict D (OrbitLaw.physical_radius sch w c p.sound) _ _
    (Finset.subset_univ _)
  intro z _ hz
  exact (C.mem_ball p.params.reach i z).mpr ((Candidate.point_dist C z i) ▸ hz)

theorem lower
    (H : ∀ (I Λ : Type) [Fintype I] [AddCommGroup Λ] [IsAddTorsionFree Λ]
      (C : Cell I Λ E), 0 ≤ Candidate.total p C sch w c)
    (I : Type) [Fintype I] (x : I → E) (hx : Function.Injective x) :
    -(Fintype.card I : ℝ) ≤ (p.params.law sch w c).family.value I x := by
  have h := H I PUnit (cloud x hx)
  rw [total_eq] at h
  rwa [neg_le_iff_add_nonneg, add_comm]

/-- All unordered supports of size 2 through 105 together have energy
at least minus the particle count, including for empty and singleton clouds. -/
theorem arity_lower (ord : Verified.Order105 sch w)
    (H : ∀ (I Λ : Type) [Fintype I] [AddCommGroup Λ] [IsAddTorsionFree Λ]
      (C : Cell I Λ E), 0 ≤ Candidate.total p C sch w c)
    (I : Type) [Fintype I] (x : I → E) (hx : Function.Injective x) :
    -(Fintype.card I : ℝ) ≤
      ∑ T ∈ (Finset.univ : Finset I).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
        (p.params.law sch w c).family.arity T.card (fun j => x (T.equivFin.symm j).val) := by
  have h := lower p sch w c H I x hx
  rwa [(p.params.law sch w c).family.arity_total x ((p.params.law sch w c).order x ord)] at h

end
end PairLab.FiniteStability
