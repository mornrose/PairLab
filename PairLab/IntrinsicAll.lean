module

public import PairLab.Intrinsic

@[expose] public section

/-! Cell independence by double counting. Two cell residues are incident
if some translated images represent the same particle under the rigid
motion. The number of neighbours is constant on each side, even when
neither group of translations is contained in the other. -/

namespace PairLab.IntrinsicAll
open Geometry Packing Candidate OrbitLaw Certificate Template
open scoped Classical
noncomputable section

variable {E I J Λ Γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Λ] [AddCommGroup Γ]
    {C : Cell I Λ E} {D : Cell J Γ E} {O : E ≃ₗᵢ[ℝ] E} {x : E}
    (σ : (J × Γ) ≃ (I × Λ)) (move : ∀ z, C.y (σ z) = x + O (D.y z))

def incident (j : J) (i : I) := ∃ r, (σ (j,r)).1 = i

omit [AddCommGroup Λ] [AddCommGroup Γ] in
theorem transpose (j : J) (i : I) : incident σ j i ↔ incident σ.symm i j := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(σ (j,r)).2, by rw [Prod.mk.eta, Equiv.symm_apply_apply]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨(σ.symm (i,l)).2, by rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩

include move in
theorem inverse_motion (z : I × Λ) :
    D.y (σ.symm z) = -O.symm x + O.symm (C.y z) := by
  have h := move (σ.symm z)
  rw [Equiv.apply_symm_apply] at h
  rw [h, map_add, LinearIsometryEquiv.symm_apply_apply, neg_add_cancel_left]

include move in
private theorem same_period (a b : J) (r s : Γ)
    (h : (σ (a,r)).1 = (σ (a,s)).1) : (σ (b,r)).1 = (σ (b,s)).1 := by
  obtain ⟨l, hl⟩ := (Intrinsic.same_site C _ _).mp h
  apply (Intrinsic.same_site C _ _).mpr
  refine ⟨l, ?_⟩
  rw [move, move] at hl ⊢
  simp only [Cell.y, map_add, add_assoc] at hl ⊢
  exact congrArg (x + ·) (congrArg (O (D.site b) + ·) (add_left_cancel (add_left_cancel hl)))

variable [Fintype I] [Fintype J]

def degree (j : J) := Fintype.card {i // incident σ j i}

omit [Fintype J] in
include move in
theorem degree_le (a b : J) : degree σ a ≤ degree σ b := by
  choose r hr using fun i : {i // incident σ a i} => i.property
  let f (i : {i // incident σ a i}) : {i // incident σ b i} :=
    ⟨(σ (b, r i)).1, r i, rfl⟩
  apply Fintype.card_le_of_injective f
  intro i k h
  exact Subtype.ext ((hr i).symm.trans
    ((same_period σ move b a _ _ (congrArg Subtype.val h)).trans (hr k)))

omit [Fintype J] in
include move in
theorem degrees [Nonempty J] :
    ∃ n : ℝ, 0 < n ∧ ∀ j, (degree σ j : ℝ) = n := by
  let a := Classical.arbitrary J
  refine ⟨degree σ a, Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ?_), fun j =>
    congrArg Nat.cast (le_antisymm (degree_le σ move j a) (degree_le σ move a j))⟩
  exact ⟨⟨(σ (a,0)).1, 0, rfl⟩⟩

omit [AddCommGroup Λ] [AddCommGroup Γ] in
theorem row_sum {n : ℝ} (deg : ∀ j, (degree σ j : ℝ) = n) (f : J → ℝ) :
    (∑ j, ∑ i, if incident σ j i then f j else 0) = n * ∑ j, f j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← deg j, degree,
    Fintype.card_subtype]

omit [AddCommGroup Λ] [AddCommGroup Γ] in
theorem balance {m n : ℝ} (rows : ∀ j, (degree σ j : ℝ) = n)
    (cols : ∀ i, (degree σ.symm i : ℝ) = m) (f : J → ℝ) (g : I → ℝ)
    (agree : ∀ j i, incident σ j i → f j = g i) :
    n * ∑ j, f j = m * ∑ i, g i := by
  rw [← row_sum σ rows, ← row_sum σ.symm cols, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : incident σ j i
  · rw [ite_eq_left h, ite_eq_left ((transpose σ j i).mp h), agree j i h]
  · rw [ite_eq_right h, ite_eq_right (mt (transpose σ j i).mpr h)]

include move in
theorem fee_match {W : Type} (d : PhysicalLaw.Params E)
    (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) {j : J} {i : I}
    (h : incident σ j i) :
    fee (d.law sch w c) D.y (j,0) (D.ball d.reach j) =
      fee (d.law sch w c) C.y (i,0) (C.ball d.reach i) := by
  obtain ⟨r, rfl⟩ := h
  let l := -(σ (j,r)).2
  let e := σ.trans (Periodize.shift l)
  have root : e (j,r) = ((σ (j,r)).1,0) := by
    simp only [e, Equiv.trans_apply, Periodize.shift_apply, l, add_neg_cancel]
  have key : Intrinsic.key e (σ (j,r)).1 = j := by
    unfold Intrinsic.key
    rw [← root, Equiv.symm_apply_apply]
  have act (z : J × Γ) : C.y (e z) = (x + C.shift l) + O (D.y z) := by
    rw [Equiv.trans_apply, site_move, move, add_right_comm]
  rw [Intrinsic.fee_key e act d sch w c, key]

variable [Nonempty I] [Nonempty J]

include move in
theorem mean (f : J → ℝ) (g : I → ℝ) (agree : ∀ j i, incident σ j i → f j = g i) :
    (∑ i, g i) / Fintype.card I = (∑ j, f j) / Fintype.card J := by
  obtain ⟨n, hn, rows⟩ := degrees σ move
  obtain ⟨m, hm, cols⟩ := degrees σ.symm (inverse_motion σ move)
  have count : n * Fintype.card J = m * Fintype.card I := by
    simpa using balance σ rows cols (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  rw [← mul_div_mul_left _ _ hm.ne', ← balance σ rows cols f g agree, ← count,
    mul_div_mul_left _ _ hn.ne']

variable {B W : Type} {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
    {v : Fin 3 → Space} {t : ℤ}
    (p : Plan L a v t) (C : Cell I Λ E) (D : Cell J Γ E)
    (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) (O : E ≃ₗᵢ[ℝ] E) (x : E)

/-- The same physical law has the same mean energy on any two congruent
cells. The external plan is independent of both period groups. Neither
period group is required to have full rank, or even to be infinite. -/
theorem per_particle (h : ∀ y, x + O y ∈ cloud C ↔ y ∈ cloud D) :
    total p C sch w c / Fintype.card I = total p D sch w c / Fintype.card J := by
  obtain ⟨σ, move⟩ := Intrinsic.labels D C O x h
  let d := p.params
  let f (j : J) := 1 + fee (d.law sch w c) D.y (j,0) (D.ball d.reach j)
  let g (i : I) := 1 + fee (d.law sch w c) C.y (i,0) (C.ball d.reach i)
  have eq := mean σ move f g (fun _ _ inc =>
    congrArg (1 + ·) (fee_match σ move d sch w c inc))
  simpa only [f, g, d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, total, region] using eq

end
end PairLab.IntrinsicAll

