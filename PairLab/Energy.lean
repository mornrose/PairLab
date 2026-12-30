module

public import PairLab.Translation
public import PairLab.Reflection
public import PairLab.Registration

@[expose] public section

/-! Finite tables of lattice clusters with real coefficients and axis sign symmetry. -/
namespace PairLab.Physical
open Geometry
noncomputable section

theorem spatial_action : SpatialAction := by
  intro δ x y z s r
  rw [translation, pattern, active_flip]
  exact atOrigin_flip δ x y z (Probe.activeAt (r+s))

def signedMoment (δ x y z : Bool) (L : List Lattice) : ℚ :=
  ∑ t : CRT.Cell, (L.map (Lower.obs δ (x,y,z,t))).prod

def cellMoment (δ : Bool) (L : List Lattice) : ℚ :=
  signedMoment δ false false false L

theorem identity_row (δ : Bool) (s r : Lattice) :
    Lower.obs δ (false,false,false,CRT.reducePoint s) r = pattern δ (r+s) := by
  rw [spatial_action δ false false false s r]
  have h : flip false false false (r+s) = r+s := by
    funext i
    fin_cases i <;> rfl
  rw [h]

theorem physical_cell (δ : Bool) (L : List Lattice) (rep : CRT.Cell → Lattice)
    (right : ∀ t, CRT.reducePoint (rep t) = t) :
    cellMoment δ L = ∑ t, (L.map fun r => pattern δ (r + rep t)).prod := by
  unfold cellMoment signedMoment
  apply Finset.sum_congr rfl
  intro t _
  have h : Lower.obs δ (false,false,false,t) = fun r => pattern δ (r + rep t) := by
    funext r
    exact (congrArg (fun w => Lower.obs δ (false,false,false,w) r) (right t).symm).trans
      (identity_row δ (rep t) r)
  rw [h]

private def flipCell (x y z : Bool) (t : CRT.Cell) : CRT.Cell :=
  (negIf x t.1, negIf y t.2.1, negIf z t.2.2)

private theorem flipCell_twice (x y z : Bool) : Function.Involutive (flipCell x y z) := by
  have cancel {A : Type} [AddCommGroup A] (s : Bool) (a : A) :
      negIf s (negIf s a) = a := by cases s <;> simp [negIf]
  intro t
  simp only [flipCell, cancel]

private theorem flip_reduce (x y z : Bool) (s : Lattice) :
    flipCell x y z (CRT.reducePoint s) = CRT.reducePoint (flip x y z s) := by
  have cast (b : Bool) (m : ℕ) (i : ℤ) :
      negIf b (i : ZMod m) = ((negIf b i : ℤ) : ZMod m) := by cases b <;> simp [negIf]
  simp only [flipCell, CRT.reducePoint, cast]
  rfl

private theorem flip_add (x y z : Bool) (r s : Lattice) :
    flip x y z (r+s) = flip x y z r + flip x y z s := by
  have h (a : Bool) (i j : ℤ) : negIf a (i+j) = negIf a i + negIf a j := by
    cases a <;> simp [negIf, add_comm]
  funext i
  fin_cases i
  · exact h x (r 0) (s 0)
  · exact h y (r 1) (s 1)
  · exact h z (r 2) (s 2)

theorem signed_eq (δ x y z : Bool) (L : List Lattice) :
    signedMoment δ x y z L = cellMoment δ (L.map (flip x y z)) := by
  unfold cellMoment signedMoment
  apply Fintype.sum_equiv (flipCell_twice x y z).toPerm
  intro t
  obtain ⟨s,rfl⟩ := CRT.reduce_surjective t
  rw [List.map_map]
  have h : Lower.obs δ (x,y,z,CRT.reducePoint s) =
      (Lower.obs δ (false,false,false,flipCell x y z (CRT.reducePoint s))) ∘ flip x y z := by
    funext r
    simp only [Function.comp_apply, flip_reduce, identity_row, spatial_action δ x y z s r,
      flip_add]
  rw [h]
  rfl

private theorem group_samples {T : Type} [Fintype T] (f : Bool × Bool × Bool × T → ℚ) :
    (∑ w, f w) = ∑ x, ∑ y, ∑ z, ∑ t, f (x,y,z,t) := by
  simp only [Fintype.sum_prod_type]

theorem by_signs (δ : Bool) (L : List Lattice) :
    Orbit.moment Lower.obs δ L =
    ∑ x, ∑ y, ∑ z, cellMoment δ (L.map (flip x y z)) := by
  rw [Orbit.moment, group_samples]
  simp only [← signed_eq, signedMoment]

def particles (δ : Bool) : ℚ := cellMoment δ [0]

theorem same_particles : particles false = particles true := by
  have h := Lower.low [0] (by decide)
  have zero (x y z : Bool) : flip x y z 0 = 0 := by
    funext i
    fin_cases i <;> simp [flip, negIf]
  rw [by_signs, by_signs] at h
  simp only [List.map_cons, List.map_nil, zero, Fintype.sum_bool] at h
  unfold particles
  linarith only [h]

private theorem positive_sum {T : Type} [Fintype T] (f : T → ℚ)
    (t : T) (hn : ∀ s, 0 ≤ f s) (ht : 0 < f t) : 0 < ∑ s, f s :=
  Finset.sum_pos' (fun s _ => hn s) ⟨t, Finset.mem_univ t, ht⟩

theorem positive_particles (δ : Bool) : 0 < particles δ := by
  have hnot : (0 : Shift) ∉ selector 53 := by
    intro h
    obtain ⟨s,hs⟩ := (Probe.mem_selector_iff _).mp h
    have nz : ∀ a b : Fin 4, ∀ c : Bool, Probe.layer (a,b,c) ≠ 0 := by decide
    exact nz s.1 s.2.1 s.2.2 hs
  have ho : pattern δ 0 = 1 := by
    unfold pattern atOrigin
    have h : (Probe.activeAt 0).1 + 0 ∉ selector 53 := by
      have zero : reduce 53 0 = 0 := by funext k; simp [reduce]
      rw [Probe.activeAt_layer, zero, add_zero]
      exact hnot
    rw [Probe.readSite_off h]
    rfl
  unfold particles cellMoment signedMoment
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine positive_sum _ (CRT.reducePoint 0) ?_ ?_
  · intro t
    rcases Lower.binary δ (false,false,false,t) 0 with h | h <;> simp [h]
  · rw [identity_row, add_zero, ho]
    exact zero_lt_one

variable {I : Type*} [Fintype I]

def Stable (a : I → ℝ) (L : I → List Lattice) : Prop :=
  ∀ x y z : Bool, ∃ e : I ≃ I, ∀ i, a (e i) = a i ∧ L (e i) = (L i).map (flip x y z)

def total (a : I → ℝ) (L : I → List Lattice) (δ : Bool) : ℝ :=
  ∑ i, a i * (Rat.castHom ℝ) (cellMoment δ (L i))

def perParticle (a : I → ℝ) (L : I → List Lattice) (δ : Bool) : ℝ :=
  total a L δ / (particles δ : ℝ)

theorem total_by_signs (a : I → ℝ) (L : I → List Lattice) (h : Stable a L) (δ : Bool) :
    (∑ i, a i * (Rat.castHom ℝ) (Orbit.moment Lower.obs δ (L i))) = 8 * total a L δ := by
  have perm (x y z : Bool) :
      (∑ i, a i * (Rat.castHom ℝ) (cellMoment δ ((L i).map (flip x y z)))) = total a L δ := by
    obtain ⟨e,he⟩ := h x y z
    unfold total
    apply Fintype.sum_equiv e
    intro i
    rw [(he i).1, (he i).2]
  simp only [by_signs, Fintype.sum_bool, map_add, mul_add, Finset.sum_add_distrib, perm]
  ring

theorem total_equal (a : I → ℝ) (L : I → List Lattice) (h : Stable a L)
    (k : ∀ i, (L i).length ≤ 31) : total a L false = total a L true := by
  apply mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)
  rw [← total_by_signs a L h, ← total_by_signs a L h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lower.low _ (k i)]

theorem perParticle_equal (a : I → ℝ) (L : I → List Lattice) (h : Stable a L)
    (k : ∀ i, (L i).length ≤ 31) : perParticle a L false = perParticle a L true := by
  rw [perParticle, perParticle, total_equal a L h k, same_particles]

theorem lattice_obstruction :
    (¬ ∃ f : Occupied false ≃ Occupied true, ∀ u v,
      sqLength crystalGram (embed (u.val - v.val)) =
        sqLength crystalGram (embed ((f u).val - (f v).val))) ∧
    (0 < particles false ∧ particles false = particles true) ∧
    (∀ (J : Type) [Fintype J] (a : J → ℝ) (L : J → List Lattice),
      Stable a L → (∀ i, (L i).length ≤ 31) → perParticle a L false = perParticle a L true) :=
  ⟨not_congruent spatial_action, ⟨positive_particles false, same_particles⟩,
    fun _ _ a L h k => perParticle_equal a L h k⟩

end
end PairLab.Physical
