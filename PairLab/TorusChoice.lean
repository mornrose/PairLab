module
public import PairLab.Choice
@[expose] public section

/-! A single polynomial on every binary assignment on an arbitrary finite
subset of the three-torus. A symmetry acts on the original list only.
The finite compression need not intertwine that action. -/
namespace PairLab.TorusChoice
open LocalChoice Correlations LocalTable Degree TransClass
open scoped Classical
noncomputable section

variable {U G W H : Type} [AddCommGroup U] [AddCommGroup G] [Fintype G] [Fintype W]
    {ι : W → U} {c : W → G}

def tableOf (c : W → G) (S : Finset W) := labelled (offset c) (occ c S)

omit [Fintype W] in
theorem table_stable (hc : Faithful ι c) (S T : Finset W) (he : key ι S = key ι T) :
    tableOf c S = tableOf c T := by
  obtain ⟨t,ht⟩ := (key_iff c S T).mp ((key_iff_compressed hc S T).mp he)
  have h : occ c S = fun x => occ c T (x+t) := by
    funext x
    simp only [occ,ht]
  unfold tableOf
  rw [h]
  exact translation _ _ _

omit [Fintype W] in
theorem table_data (hc : Faithful ι c) (inj : Function.Injective c)
    (thin : Slice.Thin (Spectrum.Dual G)) :
    ∃ V : Label (W × W) → Poly W,
      Data available (spin c) (key ι) V ∧
      ∀ S : Finset W, GroupLayers.read V (available S) = tableOf c S := by
  obtain ⟨V,hv,eq,layer⟩ := table_on_sets c inj (fun s : Finset W => s)
  refine ⟨V,⟨thin,hv,key_iff_shift hc,?_,layer⟩,eq⟩
  intro S T he
  exact (eq S).trans ((table_stable hc S T he).trans (eq T).symm)

variable [Group H] [Fintype H] [MulAction H W]

def Preserves (H : Type) [Group H] [MulAction H W] (ι : W → U) : Prop :=
  ∀ h : H, ∀ w x y z : W,
    ι (h • w) - ι (h • x) = ι (h • y) - ι (h • z) ↔ ι w - ι x = ι y - ι z

def correct (H : Type) [Group H] [MulAction H W] (ι : W → U) (S T : Finset W) : Prop :=
  ∃ (h : H) (t : U), ∀ x : U, x ∈ T.image ι ↔ x + t ∈ (TargetSize.image h S).image ι

omit [Fintype W] [Fintype H] in
theorem correct_key (S T : Finset W) : correct H ι S T ↔
    ∃ h : H, key ι T = key ι (TargetSize.image h S) :=
  exists_congr fun _ => (key_iff ι _ _).symm

theorem from_table {N : Subgroup H} [N.Normal] (el : Characters.Elementary N)
    (idx : N.index ≤ 6) (size : Fintype.card H ≤ 48)
    (pres : Preserves H ι) (hc : Faithful ι c) (inj : Function.Injective c)
    (thin : Slice.Thin (Spectrum.Dual G)) (S : Finset W) :
    Good available (selectorCost (Fintype.card H)) (correct H ι S) := by
  obtain ⟨V,D,eq⟩ := table_data hc inj thin
  have same : correct H ι S =
      fun T => ∃ h : H, key ι T = key ι (TargetSize.image h S) :=
    funext fun T => propext (correct_key S T)
  rw [same]
  refine combined D el idx size (tableOf c S) (fun h : H => TargetSize.image h S) ?_
  intro h
  rw [eq]
  refine LocalTable.equivariant c inj h ?_ S
  intro i j k l
  exact (hc _ _ _ _).trans ((pres h i j k l).trans (hc _ _ _ _).symm)

open Compression
variable {D : Finset Torus}

theorem torus_selector (D : Finset Torus) [MulAction H D]
    {N : Subgroup H} [N.Normal] (el : Characters.Elementary N)
    (idx : N.index ≤ 6) (size : Fintype.card H ≤ 48)
    (pres : Preserves H (fun x : D => x.val)) (S : Finset D) :
    ∃ q : Poly D, q.totalDegree ≤ min (8 * Fintype.card H) 48 ∧
      (∀ T : Finset D, correct H Subtype.val S T → MvPolynomial.eval (available T) q = 0) ∧
      ∀ T : Finset D, ¬ correct H Subtype.val S T → 1 ≤ MvPolynomial.eval (available T) q := by
  obtain ⟨n,hn,c,hc,inj,_⟩ := TransClass.torus D
  let _ : NeZero n := ⟨hn.ne'⟩
  exact from_table el idx size pres hc inj (Extend.dual_cube n) S

/-- Even for an arbitrary finite group of permutations of D one obtains
the product bound, as long as all its images are explicitly listed. -/
theorem product_bound (D : Finset Torus) [MulAction H D] (S : Finset D) :
    Good available (8 * Fintype.card H) (correct H Subtype.val S) := by
  obtain ⟨n,hn,c,hc,inj,_⟩ := TransClass.torus D
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨V,d,_⟩ := table_data hc inj (Extend.dual_cube n)
  rw [show correct H (fun x : D => x.val) S =
      fun T => ∃ h : H, key Subtype.val T = key Subtype.val (TargetSize.image h S) from
    funext fun T => propext (correct_key S T)]
  exact product_selector d (fun h : H => TargetSize.image h S)

end
end PairLab.TorusChoice
