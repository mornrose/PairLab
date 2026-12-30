module

public import PairLab.MatchPair

@[expose] public section

/-!
Realize each nonzero primitive cluster inside any cell presenting the
crystal, and locate its unique representative in the periodized sum.
-/
namespace PairLab.MatchPair
open EuclideanPair Geometry Cluster Packing Periodize
open scoped Classical
noncomputable section

variable {I Λ : Type} [AddCommGroup Λ] (C : Cell I Λ E) {n : ℕ}

private theorem reindex_value (K : KernelLaw.Kernels E) {R M : ℝ}
    (reg : KernelLaw.Regular K R M) (S : Support I Λ) (e : Fin n ≃ ↥S) :
    KernelLaw.value K C.y S = K n (fun j => C.y (e j).val) := by
  have hn : n = S.card := by simpa using Fintype.card_congr e
  subst n
  simpa only [KernelLaw.value, Function.comp_def, Equiv.trans_apply, Equiv.symm_apply_apply]
    using (reg.symmetric S.card (e.trans S.equivFin)
      (fun j => C.y (S.equivFin.symm j).val)).symm

private theorem related_iff (S : Support I Λ) (e : Fin n ≃ ↥S) (y : Positions n)
    (he : ∀ j, C.y (e j).val = pos (embed (y j))) (T : Support I Λ) :
    Related S T ↔ Links C T y := by
  constructor
  · rintro ⟨t, rfl⟩
    let q : ↥S ≃ ↥(translate t S) :=
      (shift t).subtypeEquiv fun z => (mem_translate t S z).symm
    refine ⟨-t, e.trans q, fun j => ?_⟩
    change _ = C.y (shift t (e j).val) + C.shift (-t)
    rw [OrbitLaw.site_move, map_neg, add_neg_cancel_right, he]
  · rintro ⟨t, g, hg⟩
    have eq (j : Fin n) : shift t (g j).val = (e j).val := by
      apply C.distinct
      change C.y (shift t (g j).val) = C.y (e j).val
      rw [OrbitLaw.site_move, he, hg]
    have ht : translate t T = S := by
      ext z
      constructor
      · intro hz
        obtain ⟨w, rfl⟩ := (shift t).surjective z
        have hw := (mem_translate t T w).mp hz
        obtain ⟨j, hj⟩ := g.surjective ⟨w, hw⟩
        have h := eq j
        rw [hj] at h
        change shift t w = (e j).val at h
        rw [h]
        exact (e j).property
      · intro hz
        obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
        have h := eq j
        rw [hj] at h
        change shift t (g j).val = z at h
        rw [← h]
        exact (mem_translate t T _).mpr (g j).property
    exact ⟨-t, by rw [← ht, translate_add, add_neg_cancel, translate_zero]⟩

theorem right (δ : Bool) (range : Set.range C.y = X δ) (K : KernelLaw.Kernels E)
    {R M : ℝ} (reg : KernelLaw.Regular K R M) (A : Finset (Support I Λ))
    (rep : KernelLaw.Reps K C A) (n : ℕ) [NeZero n] (y : Positions n)
    (hy : y ∈ Primitive.base δ (tuples n δ reps (R ^ 2)))
    (nz : lift K n (embed ∘ y) ≠ 0) :
    ∃! T, T ∈ A.filter (fun T => T.card = n) ∧ Links C T y := by
  have h := (mem_tuples δ reps_ok _ y).mp (Primitive.choose_id hy).1
  have inside (j : Fin n) : pos (embed (y j)) ∈ Set.range C.y := by
    rw [range, mem_X, PhysicalSpace.mem_crystal]
    exact h.2.2.2 j
  choose f hf using inside
  have hi : Function.Injective f := by
    intro i j he
    exact h.1 (PhysicalSpace.embed_inj (pos.injective
      ((hf i).symm.trans ((congrArg C.y he).trans (hf j)))))
  let S : Support I Λ := Finset.univ.image f
  let g : Fin n → ↥S := fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have bg : Function.Bijective g := by
    refine ⟨fun _ _ he => hi (congrArg Subtype.val he), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨j, rfl⟩
  let e := Equiv.ofBijective g bg
  have he : ∀ j, C.y (e j).val = pos (embed (y j)) := hf
  have nonzero : KernelLaw.value K C.y S ≠ 0 := by
    rw [reindex_value C K reg S e]
    simp_rw [he]
    exact nz
  have iffT (T : Support I Λ) := related_iff C S e y he T
  obtain ⟨T, ⟨ha, ht⟩, hu⟩ := rep.2 S nonzero
  have link := (iffT T).mp ht
  have card : T.card = n := by
    obtain ⟨_, q, _⟩ := link
    simpa using (Fintype.card_congr q).symm
  refine ⟨T, ⟨Finset.mem_filter.mpr ⟨ha, card⟩, link⟩, ?_⟩
  exact fun U hU => hu U ⟨(Finset.mem_filter.mp hU.1).1, (iffT U).mpr hU.2⟩

end
end PairLab.MatchPair
