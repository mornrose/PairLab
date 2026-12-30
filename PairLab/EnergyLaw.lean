module
public import PairLab.SmoothAssembly
public import PairLab.Verified
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.Calculus
@[expose] public section

/-! One local energy law works for every finite label type. A frame is an
ordered embedding, not an unordered 5-element set. The label set varies
while the local functions and coefficients stay fixed. -/
namespace PairLab.EnergyLaw
open Degree Certificate SmoothAssembly MvPolynomial
open scoped Classical ContDiff
noncomputable section

abbrev Frame (E : Type) := Fin 5 → E
structure Law (E I J B : Type) where
  s : Scheme I J B
  w : Coeff
  gate : Frame E → ℝ
  weight : Frame E → E → I → ℝ
  fixed : Frame E → ℝ
  error : Frame E → E → ℝ
  near : E → E → ℝ
  pressure : ℝ

namespace Law
variable {E I J B P T : Type} (D : Law E I J B)

def cost (u : Frame E) (a : I → ℝ) (g : ℝ) :=
  price D.s D.w (D.gate u) (C g) a

def localPrice (x : P → E) (u : Frame E) (S : Finset P) : ℝ :=
  D.cost u (fun i => ∑ p ∈ S, D.weight u (x p) i)
    (D.fixed u + ∑ p ∈ S, D.error u (x p))

def localCrowd (x : P → E) (i : P) (S : Finset P) : ℝ :=
  (∑ p ∈ S, if p = i then 0 else D.near (x i) (x p)) ^ 104

def value (P : Type) [Fintype P] (x : P → E) :=
  (∑ a : Fin 5 ↪ P, D.localPrice x (x ∘ a) Finset.univ) +
    D.pressure * ∑ i, D.localCrowd x i Finset.univ

theorem reindex [Fintype P] [Fintype T] (e : P ≃ T) (x : T → E) :
    D.value P (x ∘ e) = D.value T x := by
  have sum (f : T → ℝ) : ∑ i, f (e i) = ∑ i, f i := e.sum_comp f
  unfold value
  congr 1
  · apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin 5)) e)
    intro a
    change D.localPrice (x ∘ e) (x ∘ (e ∘ a)) _ = D.localPrice x (x ∘ (e ∘ a)) _
    unfold localPrice
    simp only [Function.comp_apply]
    congr 1
    · funext i
      exact sum (fun j => D.weight _ (x j) i)
    · exact congrArg (_ + ·) (sum (fun j => D.error _ (x j)))
  · congr 1
    apply Fintype.sum_equiv e
    intro i
    unfold localCrowd
    congr 1
    apply Fintype.sum_equiv e
    intro j
    simp only [Function.comp_apply,e.injective.eq_iff]

def family : Family E where
  value := D.value
  reindex := D.reindex

def frameData [Fintype P] (x : P → E) (a : Fin 5 ↪ P) : Evaluation.Frame P I where
  vertices := Finset.univ.map a
  five := by simp
  vicinity := Finset.univ
  region := Finset.univ
  gate := D.gate (x ∘ a)
  window i p := D.weight (x ∘ a) (x p) i
  fixed := D.fixed (x ∘ a)
  error p := D.error (x ∘ a) (x p)

theorem restrict_frame [Fintype P] (x : P → E) (S : Finset P) :
    (∑ a : Fin 5 ↪ S, D.localPrice (fun i : S => x i.val) (fun j => x (a j).val) Finset.univ) =
    ∑ a : Fin 5 ↪ P, (D.frameData x a).value D.s D.w S := by
  simp only [Evaluation.Frame.value, ← Finset.sum_filter]
  let j : S ↪ P := Function.Embedding.subtype _
  refine Finset.sum_bij (fun (a : Fin 5 ↪ S) _ => a.trans j) ?_ ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact (a i).property
  · intro a _ b _ h
    exact Function.Embedding.ext fun i => j.injective (DFunLike.congr_fun h i)
  · intro a ha
    have h : ∀ i, a i ∈ S := fun i => (Finset.mem_filter.mp ha).2
      (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    let b : Fin 5 ↪ S := ⟨fun i => ⟨a i,h i⟩, fun _ _ he =>
      a.injective (congrArg Subtype.val he)⟩
    exact ⟨b,Finset.mem_univ _,rfl⟩
  · intro a _
    have filt : Finset.univ.filter (fun i : P => i ∈ S) = S := by ext; simp
    simp only [localPrice,cost,Evaluation.Frame.charge,
      Evaluation.Frame.geometry, frameData, filt]
    congr 2
    · exact congrArg (D.fixed (x ∘ (a.trans j)) + ·)
        (Finset.sum_coe_sort S (fun p => D.error (x ∘ (a.trans j)) (x p)))
    · funext i
      simp only [Evaluation.Frame.readings,filt]
      exact Finset.sum_coe_sort S (fun p => D.weight (x ∘ (a.trans j)) (x p) i)

theorem restrict_crowd [Fintype P] (x : P → E) (S : Finset P) :
    (∑ i : S, D.localCrowd (fun j : S => x j.val) i Finset.univ) =
      ∑ i, crowd i Finset.univ (fun j => D.near (x i) (x j)) S := by
  simp only [crowd, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i : P => i ∈ S) = S by ext; simp,
    ← Finset.sum_coe_sort S (fun i =>
      (∑ j ∈ Finset.univ.erase i with j ∈ S, D.near (x i) (x j)) ^ 104)]
  apply Finset.sum_congr rfl
  intro i _
  unfold localCrowd
  congr 1
  have hite (p : S) : (if p = i then 0 else D.near (x i.val) (x p.val)) =
      (if p ≠ i then D.near (x i.val) (x p.val) else 0) := by split <;> simp_all
  simp only [hite, ← Finset.sum_filter]
  exact Finset.sum_bij (fun (j : S) _ => j.val)
    (by intro j hj; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
        simp [j.property, show j.val ≠ i.val from fun h => hj (Subtype.ext h)])
    (fun _ _ _ _ h => Subtype.ext h)
    (by intro j hj; simp only [Finset.mem_filter, Finset.mem_erase] at hj
        refine ⟨⟨j,hj.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
        exact fun h => hj.1.1 (congrArg Subtype.val h))
    (fun _ _ => rfl)

theorem formula [Fintype P] (x : P → E) (S : Finset P) :
    D.family.restrict x S =
      (∑ a : Fin 5 ↪ P, (D.frameData x a).value D.s D.w S) +
      D.pressure * ∑ i, crowd i Finset.univ (fun j => D.near (x i) (x j)) S :=
  congrArg₂ (· + ·) (D.restrict_frame x S) (congrArg (D.pressure * ·) (D.restrict_crowd x S))

section
variable (D : Law E Geometry.Space Geometry.Space B)

theorem order [Fintype P] (x : P → E) (h : Verified.Order105 D.s D.w) :
    SmoothAssembly.Order105 (D.family.restrict x) := by
  obtain ⟨c,hc⟩ := h P (Fin 5 ↪ P) Finset.univ (D.frameData x) Finset.univ
    (fun _ => Finset.univ) (fun i j => D.near (x i) (x j)) D.pressure
  exact ⟨c, fun S => (D.formula x S).trans (hc S)⟩

theorem expand [Fintype P] (x : P → E) (h : Verified.Order105 D.s D.w) :
    D.value P x = ∑ T ∈ (Finset.univ : Finset P).powerset with 2 ≤ T.card ∧ T.card ≤ 105,
      D.family.kernel T (fun i => x i.val) :=
  D.family.total x (D.order x h)

end

structure Preserves (g : E → E) : Prop where
  gate : ∀ u, D.gate (g ∘ u) = D.gate u
  weight : ∀ u y i, D.weight (g ∘ u) (g y) i = D.weight u y i
  fixed : ∀ u, D.fixed (g ∘ u) = D.fixed u
  error : ∀ u y, D.error (g ∘ u) (g y) = D.error u y
  near : ∀ x y, D.near (g x) (g y) = D.near x y

theorem invariant {g : E → E} (h : D.Preserves g) : D.family.Invariant g := by
  intro I _ x
  change D.value I (g ∘ x) = D.value I x
  simp only [value,Function.comp_assoc,localPrice,cost,Function.comp_apply,h.gate,h.weight,h.fixed,
    h.error,localCrowd,h.near]

end Law
end
end PairLab.EnergyLaw
