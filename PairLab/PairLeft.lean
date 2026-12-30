module

public import PairLab.MatchPair

@[expose] public section

/-!
From a nonzero unordered support in a full cell to the unique primitive
representative of the lower-bound crystal. A permutation of the labels
is recovered from equality of the shifted supports.
-/
namespace PairLab.MatchPair
open EuclideanPair Geometry Cluster Packing Periodize
open scoped Classical
noncomputable section

variable {I Λ : Type} [AddCommGroup Λ] (C : Cell I Λ E) {δ : Bool} {n : ℕ}
    {T : Support I Λ} {y : Positions n}

private theorem periods_iff (full : Full C δ) (v : Space) :
    PhysicalSpace.RealPeriod δ v ↔ ∃ t, C.shift t = pos v := by
  rw [← full]
  constructor
  · intro h z
    obtain ⟨p, rfl⟩ := pos.surjective z
    rw [← map_add, mem_X, mem_X]
    exact h p
  · intro h p
    simpa only [← map_add, mem_X] using h (pos p)

private theorem to_links (full : Full C δ) (x : Shape n) (e : Fin n ≃ ↥T)
    (xe : ∀ i, pos (x i) = C.y (e i).val) (hy : Function.Injective y)
    (same : PhysicalSpace.SameSupport δ x (embed ∘ y)) : Links C T y := by
  obtain ⟨v, hv, moves⟩ := same
  obtain ⟨t, ht⟩ := (periods_iff C full v).mp hv
  have back (j : Fin n) : ∃ i, x i = embed (y j) - v :=
    (moves _).mpr ⟨j, (sub_add_cancel _ v).symm⟩
  choose k hk using back
  have inj : Function.Injective k := by
    intro i j h
    apply hy
    apply PhysicalSpace.embed_inj
    exact sub_left_inj.mp ((hk i).symm.trans ((congrArg x h).trans (hk j)))
  refine ⟨t, (Equiv.ofBijective k inj.bijective_of_finite).trans e, ?_⟩
  intro j
  change pos (embed (y j)) = C.y (e (k j)).val + C.shift t
  rw [← xe, ht, ← map_add, hk, sub_add_cancel]

private theorem from_links (full : Full C δ) (x : Shape n) (e : Fin n ≃ ↥T)
    (xe : ∀ i, pos (x i) = C.y (e i).val) (links : Links C T y) :
    PhysicalSpace.SameSupport δ x (embed ∘ y) := by
  obtain ⟨t, σ, hσ⟩ := links
  let v := pos.symm (C.shift t)
  have hv : pos v = C.shift t := pos.apply_symm_apply _
  refine ⟨v, (periods_iff C full v).mpr ⟨t, hv.symm⟩, ?_⟩
  intro p
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨σ.symm (e i), pos.injective ?_⟩
    rw [Function.comp_apply, hσ, Equiv.apply_symm_apply, map_add, xe, hv]
  · rintro ⟨j, hj⟩
    change embed (y j) = p + v at hj
    refine ⟨e.symm (σ j), pos.injective ?_⟩
    have h := hσ j
    rw [hj, map_add, hv] at h
    rw [xe, Equiv.apply_symm_apply]
    exact add_right_cancel h.symm

theorem left (δ : Bool) (range : Set.range C.y = X δ) (full : Full C δ)
    (K : KernelLaw.Kernels E) {R M : ℝ} (reg : KernelLaw.Regular K R M)
    (n : ℕ) [NeZero n] (T : Support I Λ) (card : T.card = n)
    (nz : KernelLaw.value K C.y T ≠ 0) :
    ∃! y, y ∈ Primitive.base δ (Cluster.tuples n δ Cluster.reps (R^2)) ∧ Links C T y := by
  subst n
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let x : Shape T.card := fun i => pos.symm (C.y (e i).val)
  have xe (i) : pos (x i) = C.y (e i).val := pos.apply_symm_apply _
  have inj : Function.Injective x := by
    intro i j h
    exact e.injective (Subtype.ext (C.distinct
      ((xe i).symm.trans ((congrArg pos h).trans (xe j)))))
  have inside (i) : x i ∈ PhysicalSpace.crystal δ := by
    rw [← mem_X, xe, ← range]
    exact ⟨_, rfl⟩
  have diameter (i j : Fin T.card) : dist2 x i j ≤ R^2 := by
    rw [dist2, ← pos_dist, xe, xe]
    apply pow_le_pow_left₀ dist_nonneg
    by_cases he : i = j
    · rw [he, dist_self]
      exact reg.range_nonneg
    · exact le_of_not_gt fun bad =>
        nz (reg.range T.card (fun k => C.y (e k).val) i j he bad)
  obtain ⟨y, ⟨hy, same⟩, uniq⟩ :=
    PhysicalSpace.representative Cluster.reps_ok inj inside diameter
  have hyi := ((Cluster.mem_tuples δ Cluster.reps_ok (R^2) y).mp
    (Primitive.choose_id hy).1).1
  refine ⟨y, ⟨hy, to_links C full x e xe hyi same⟩, ?_⟩
  rintro z ⟨hz, link⟩
  exact uniq z ⟨hz, from_links C full x e xe link⟩

end
end PairLab.MatchPair
