module

public import PairLab.Recenter

@[expose] public section

/-! Changing the period cell and applying a rigid motion multiply both
the particle count and the total energy by the same positive integer
when the reference cell uses the full lattice of periods. -/

namespace PairLab.Intrinsic
open Geometry FrameMatrix Packing Candidate OrbitLaw Certificate Template
open scoped Classical
noncomputable section

section Relabel

variable {P Q E M N W : Type} (D : EnergyLaw.Law E M N W)

def rename (σ : P ≃ Q) : Frame P ≃ Frame Q :=
  Equiv.embeddingCongr (Equiv.refl _) σ

private theorem rename_apply (σ : P ≃ Q) (a : Frame P) (i : Fin 5) :
    rename σ a i = σ (a i) := rfl

theorem headed_map (σ : P ≃ Q) (z : P) (S : Finset P) :
    headed (σ z) (S.map σ.toEmbedding) = (headed z S).map (rename σ).toEmbedding := by
  ext a
  obtain ⟨b, rfl⟩ := (rename σ).surjective a
  rw [mem_headed, Finset.mem_map]
  simp [rename_apply, mem_headed]

/-- A change of labels between two different physical cells. -/
theorem fee_map (x : P → E) (y : Q → E) (σ : P ≃ Q) {g : E → E} (pres : D.Preserves g)
    (move : ∀ i, y (σ i) = g (x i)) (z : P) (S : Finset P) :
    fee D y (σ z) (S.map σ.toEmbedding) = fee D x z S := by
  rw [fee, fee, headed_map, Finset.sum_map]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    have pos : y ∘ rename σ a = g ∘ (x ∘ a) := funext fun i => move (a i)
    simp only [Equiv.coe_toEmbedding, pos, EnergyLaw.Law.localPrice, EnergyLaw.Law.cost,
      Finset.sum_map, move, pres.gate, pres.weight, pres.fixed, pres.error]
  · simp only [EnergyLaw.Law.localCrowd, Finset.sum_map, Equiv.coe_toEmbedding,
      σ.injective.eq_iff, move, pres.near]

end Relabel

variable {E B I Λ Γ W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Λ] [AddCommGroup Γ] {L : Module.Basis (Fin 3) ℝ E} {a : B → Space}
    {v : Fin 3 → Space} {t : ℤ}

section Cells

variable (T : Cell B Γ E) (C : Cell I Λ E) (O : E ≃ₗᵢ[ℝ] E) (x : E)

theorem labels (match_set : ∀ y : E, x + O y ∈ cloud C ↔ y ∈ cloud T) :
    ∃ σ : (B × Γ) ≃ (I × Λ), ∀ z, C.y (σ z) = x + O (T.y z) := by
  choose f hf using (show ∀ z, ∃ u, C.y u = x + O (T.y z) from
    fun z => (match_set _).mpr ⟨z, rfl⟩)
  have inj : Function.Injective f := by
    intro z w h
    apply T.distinct
    exact O.injective (add_left_cancel ((hf z).symm.trans ((congrArg C.y h).trans (hf w))))
  have sur : Function.Surjective f := by
    intro u
    obtain ⟨y, hy⟩ := O.surjective (C.y u - x)
    have eq : x + O y = C.y u := by rw [hy, add_sub_cancel]
    obtain ⟨z, rfl⟩ := (match_set y).mp (by rw [eq]; exact ⟨u,rfl⟩)
    exact ⟨z, C.distinct ((hf z).trans eq)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, hf⟩

omit [InnerProductSpace ℝ E] in
theorem same_site (z w : I × Λ) :
    z.1 = w.1 ↔ ∃ r, C.y z = C.y w + C.shift r := by
  constructor
  · intro h
    refine ⟨z.2 - w.2, ?_⟩
    simp only [Cell.y, h, map_sub, add_assoc, add_sub_cancel]
  · rintro ⟨r, hr⟩
    rw [← site_move] at hr
    have eq : z = (Periodize.shift r) w := C.distinct hr
    rw [eq]
    rfl

variable {T C O x} (σ : (B × Γ) ≃ (I × Λ))
    (move : ∀ z, C.y (σ z) = x + O (T.y z))
    (period : ∀ l, ∃ r, C.shift l = O (T.shift r))

def key (i : I) : B := (σ.symm (i,0)).1

include move period in
theorem key_image (z : B × Γ) : key σ (σ z).1 = z.1 := by
  let w := σ.symm ((σ z).1,0)
  have same : (σ w).1 = (σ z).1 := by simp only [w, Equiv.apply_symm_apply]
  obtain ⟨l, hl⟩ := (same_site C _ _).mp same
  obtain ⟨r, hr⟩ := period l
  rw [move, move, hr, add_assoc, ← map_add] at hl
  exact (same_site T w z).mpr ⟨r, O.injective (add_left_cancel hl)⟩

include move in
private theorem change_site (b b' : B) (r s : Γ)
    (h : (σ (b',r)).1 = (σ (b',s)).1) : (σ (b,r)).1 = (σ (b,s)).1 := by
  obtain ⟨l, hl⟩ := (same_site C _ _).mp h
  apply (same_site C _ _).mpr
  refine ⟨l, ?_⟩
  rw [move, move] at hl ⊢
  simp only [Cell.y, map_add, add_assoc] at hl ⊢
  exact congrArg (x + ·) (congrArg (O (T.site b) + ·) (add_left_cancel (add_left_cancel hl)))

include move period in
theorem fiber_le [Fintype I] (b b' : B) :
    Fintype.card {i // key σ i = b} ≤ Fintype.card {i // key σ i = b'} := by
  let f (i : {i // key σ i = b}) : {i // key σ i = b'} :=
    ⟨(σ (b',(σ.symm (i.val,0)).2)).1, key_image σ move period _⟩
  apply Fintype.card_le_of_injective f
  intro i j h
  have hi (u : {i // key σ i = b}) :
      (σ (b, (σ.symm (u.val,0)).2)).1 = u.val := by
    have hpair : (b, (σ.symm (u.val,0)).2) = σ.symm (u.val,0) := Prod.ext u.property.symm rfl
    rw [hpair, Equiv.apply_symm_apply]
  exact Subtype.ext ((hi i).symm.trans
    ((change_site σ move b b' _ _ (congrArg Subtype.val h)).trans (hi j)))

include move period in
theorem uniform [Fintype I] [Fintype B] [Nonempty B] :
    ∃ k : ℕ, 0 < k ∧ ∀ f : B → ℝ, (∑ i, f (key σ i)) = (k : ℝ) * ∑ b, f b := by
  let b₀ := Classical.arbitrary B
  let k := Fintype.card {i // key σ i = b₀}
  have pos : 0 < k := Fintype.card_pos_iff.mpr
    ⟨⟨(σ (b₀,0)).1, key_image σ move period _⟩⟩
  refine ⟨k, pos, ?_⟩
  intro f
  rw [← Fintype.sum_fiberwise (key σ) (fun i => f (key σ i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have card : Fintype.card {i // key σ i = b} = k :=
    le_antisymm (fiber_le σ move period b b₀) (fiber_le σ move period b₀ b)
  calc
    _ = ∑ _ : {i // key σ i = b}, f b := Finset.sum_congr rfl (fun i _ => congrArg f i.property)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]

include move in
theorem ball_map [Fintype B] [Fintype I] {i : I} {j : B}
    (root : σ (j,0) = (i,0)) (R : ℝ) :
    C.ball R i = (T.ball R j).map σ.toEmbedding := by
  ext u
  obtain ⟨z, rfl⟩ := σ.surjective u
  rw [C.mem_ball, ← point_dist, ← root, move, move, dist_add_left, O.isometry.dist_eq,
    point_dist, ← T.mem_ball]
  simp

include move in
theorem fee_key [Fintype I] [Fintype B] (d : PhysicalLaw.Params E)
    (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) (i : I) :
    fee (d.law sch w c) C.y (i,0) (C.ball d.reach i) =
      fee (d.law sch w c) T.y (key σ i,0) (T.ball d.reach (key σ i)) := by
  let r := (σ.symm (i,0)).2
  let e := (Periodize.shift r).trans σ
  have root : e (key σ i, 0) = (i,0) := by
    simp only [e, Equiv.trans_apply, Periodize.shift_apply, key, r, zero_add, Prod.mk.eta,
      Equiv.apply_symm_apply]
  let b := x + O (T.shift r)
  have act (z : B × Γ) : C.y (e z) = b + O (T.y z) := by
    rw [Equiv.trans_apply, move, site_move, map_add]
    unfold b
    rw [add_assoc, add_comm (O (T.shift r))]
  rw [ball_map e act root d.reach]
  have cost := fee_map (d.law sch w c) T.y C.y e (d.covariant sch w c O b) act
    (key σ i,0) (T.ball d.reach (key σ i))
  rwa [root] at cost

end Cells

variable [Fintype B] [Fintype I]

omit [Fintype I] in
theorem periods (C : Cell I Λ E) (sep : TargetCell.Separated a)
    (full : PairStabilizer.Full (RealData.b a)) (O : E ≃ₗᵢ[ℝ] E) (x : E)
    (match_set : ∀ y : E, x + O y ∈ cloud C ↔ y ∈ FrameMatrix.physical L a) (l : Λ) :
    ∃ r, C.shift l = O ((TargetCell.cell L a sep).shift r) := by
  let d := O.symm (C.shift l)
  have hv : ∀ y : Space, y ∈ CommonRead.points a ↔
      y + L.equivFun d ∈ CommonRead.points a := by
    intro y
    have eq := (match_set (L.equivFun.symm y)).symm
    have eq' := match_set (L.equivFun.symm y + d)
    rw [map_add, ← add_assoc, show O d = C.shift l from O.apply_symm_apply _, Recenter.mem_shift] at eq'
    have h := eq.trans eq'
    unfold FrameMatrix.physical at h
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, map_add, LinearEquiv.apply_symm_apply] using h
  obtain ⟨r, hr⟩ := (RealData.full_iff a).mp full (L.equivFun d) hv
  refine ⟨r, ?_⟩
  change C.shift l = O (L.equivFun.symm (embed r))
  rw [hr, LinearEquiv.symm_apply_apply]
  exact (O.apply_symm_apply _).symm

variable (p : Plan L a v t) (C : Cell I Λ E)
  (sch : Scheme Space Space W) (w : Coeff) (c : ℝ) (sep : TargetCell.Separated a)
  (full : PairStabilizer.Full (RealData.b a))
  (congr : ∃ (O : E ≃ₗᵢ[ℝ] E) (x : E), ∀ y : E, x + O y ∈ cloud C ↔ y ∈ FrameMatrix.physical L a)

include full congr in
theorem scaling [Nonempty B] :
    ∃ k : ℕ, 0 < k ∧ Fintype.card I = k * Fintype.card B ∧
      total p C sch w c = (k : ℝ) * total p (TargetCell.cell L a sep) sch w c := by
  obtain ⟨O, x, h⟩ := congr
  let T := TargetCell.cell L a sep
  have hT : cloud T = FrameMatrix.physical L a := TargetCell.cell_range sep L
  obtain ⟨σ, move⟩ := labels T C O x (by rw [hT]; exact h)
  obtain ⟨k, pos, sum⟩ := uniform σ move (periods C sep full O x h)
  have card : (Fintype.card I : ℝ) = (k : ℝ) * Fintype.card B := by
    simpa using sum (fun _ => 1)
  refine ⟨k, pos, by exact_mod_cast card, ?_⟩
  unfold total region
  rw [card, mul_add]
  refine congrArg ((k : ℝ) * Fintype.card B + ·) ?_
  refine Eq.trans ?_ (sum (fun j => fee (p.params.law sch w c) T.y (j,0) (T.ball p.params.reach j)))
  exact Finset.sum_congr rfl fun i _ => fee_key σ move p.params sch w c i

include full congr in
theorem total_zero [Nonempty B]
    (zero : total p (TargetCell.cell L a sep) sch w c = 0) :
    total p C sch w c = 0 := by
  obtain ⟨k, _, _, eq⟩ := scaling p C sch w c sep full congr
  rw [eq, zero, mul_zero]

include full congr in
theorem total_zero_iff [Nonempty B] :
    total p C sch w c = 0 ↔ total p (TargetCell.cell L a sep) sch w c = 0 := by
  obtain ⟨k, hk, _, eq⟩ := scaling p C sch w c sep full congr
  have nz : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [eq, mul_eq_zero, or_iff_right nz]

include full congr in
theorem per_particle [Nonempty B] :
    total p C sch w c / Fintype.card I =
      total p (TargetCell.cell L a sep) sch w c / Fintype.card B := by
  obtain ⟨k, hk, card, eq⟩ := scaling p C sch w c sep full congr
  have nz : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [eq, card, Nat.cast_mul, mul_div_mul_left _ _ nz]

end
end PairLab.Intrinsic

