module
public import PairLab.TorusChoice
public import PairLab.Certificate
public import PairLab.LatticePoint

@[expose] public section

namespace PairLab.Rooted
open MvPolynomial Degree TorusChoice Compression
open scoped Classical
noncomputable section

variable {W X : Type}
def Boolean (x : X → ℝ) := ∀ i, x i = 0 ∨ x i = 1

structure Layout (W X : Type) where
  root : W
  site : W → X
  repeated : Finset X
  label : X → W
  extra : Finset X

namespace Layout
variable [Fintype W] (L : Layout W X)

def occupied (x : X → ℝ) : Finset W :=
  Finset.univ.filter fun i => x (L.site i) = 1

theorem mem (x : X → ℝ) (i : W) : i ∈ L.occupied x ↔ x (L.site i) = 1 := by
  simp [occupied]

theorem restriction {x : X → ℝ} (b : Boolean x) :
    (fun i => x (L.site i)) = available (L.occupied x) := by
  funext i
  rcases b (L.site i) with h | h <;> simp [available,mem,h]

def cost (p : Poly W) : Poly X :=
  substReads (fun i => MvPolynomial.X (L.site i)) p +
    ((1 - MvPolynomial.X (L.site L.root))^2 +
    (∑ y ∈ L.repeated, (MvPolynomial.X y - MvPolynomial.X (L.site (L.label y)))^2) +
    ∑ y ∈ L.extra, MvPolynomial.X y)

omit [Fintype W] in
theorem degree {p : Poly W} {k : ℕ} (hk : 2 ≤ k) (hp : p.totalDegree ≤ k) :
    (L.cost p).totalDegree ≤ k := by
  unfold cost
  apply (totalDegree_add _ _).trans
  refine max_le ((subst_le _ _ 1 (fun _ => (totalDegree_X _).le)).trans ?_) ?_
  · simpa
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun i _ =>
    (totalDegree_X i).le.trans (by omega)))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le ?_))
  · exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left 2
      ((totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X _).le))).trans hk)
  · intro y _
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left 2
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le))).trans hk)

def consistent (x : X → ℝ) : Prop :=
  x (L.site L.root) = 1 ∧ (∀ y ∈ L.repeated, x y = x (L.site (L.label y))) ∧
    ∀ y ∈ L.extra, x y = 0

theorem evaluate {p : Poly W} {x : X → ℝ} (b : Boolean x) :
    eval x (L.cost p) = eval (available (L.occupied x)) p +
      ((1 - x (L.site L.root))^2 + (∑ y ∈ L.repeated, (x y - x (L.site (L.label y)))^2) +
      ∑ y ∈ L.extra, x y) := by
  simp only [cost,eval_subst,map_add,map_sub,map_one,map_sum,map_pow,eval_X,L.restriction b]

theorem specification {p : Poly W} {x : X → ℝ} (b : Boolean x)
    {goal : Finset W → Prop} (hz : ∀ S, goal S → eval (available S) p = 0)
    (hp : ∀ S, ¬goal S → 1 ≤ eval (available S) p) :
    0 ≤ eval x (L.cost p) ∧
    (eval x (L.cost p) = 0 ↔ goal (L.occupied x) ∧ L.consistent x) := by
  have nr (i : X) : 0 ≤ x i := by rcases b i with e | e <;> simp [e]
  have hr (i : X) (_ : i ∈ L.repeated) : 0 ≤ (x i - x (L.site (L.label i)))^2 := sq_nonneg _
  have he (i : X) (_ : i ∈ L.extra) : 0 ≤ x i := nr i
  have ss := Finset.sum_nonneg hr
  have st := Finset.sum_nonneg he
  have a : 0 ≤ eval (available (L.occupied x)) p ∧
      (eval (available (L.occupied x)) p = 0 ↔ goal (L.occupied x)) := by
    by_cases hg : goal (L.occupied x)
    · simp [hg, hz _ hg]
    · have h := hp _ hg
      exact ⟨zero_le_one.trans h, iff_of_false (ne_of_gt (zero_lt_one.trans_le h)) hg⟩
  rw [L.evaluate b]
  have hroot := sq_nonneg (1 - x (L.site L.root))
  refine ⟨add_nonneg a.1 (add_nonneg (add_nonneg hroot ss) st),?_⟩
  rw [add_eq_zero_iff_of_nonneg a.1 (add_nonneg (add_nonneg hroot ss) st),a.2,
    add_eq_zero_iff_of_nonneg (add_nonneg hroot ss) st,add_eq_zero_iff_of_nonneg hroot ss,
    Finset.sum_eq_zero_iff_of_nonneg hr,Finset.sum_eq_zero_iff_of_nonneg he]
  simp only [consistent, sq_eq_zero_iff, sub_eq_zero, eq_comm (a := (1:ℝ)), and_assoc]
end Layout

variable {H E : Type} [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- There is no separate order, orbit, pole, or eighth-order split hypothesis.
The ambient lattice basis need not be orthogonal. -/
theorem point_selector (ρ : H →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E)
    (pres : ∀ g x, x ∈ AxisOrders.lattice L → ρ g x ∈ AxisOrders.lattice L)
    (D : Finset Torus) [MulAction H D] (diff : Preserves H (fun x : D => x.val))
    (S : Finset D) :
    ∃ p : Poly D, p.totalDegree ≤ selectorCost (Nat.card H) ∧
      (∀ T : Finset D, correct H Subtype.val S T → eval (available T) p = 0) ∧
      ∀ T : Finset D, ¬ correct H Subtype.val S T → 1 ≤ eval (available T) p := by
  obtain ⟨fin,sz,N,normal,idx,_,el⟩ := LatticePoint.classification ρ faith L pres
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at sz ⊢
  exact torus_selector D el idx sz diff S

theorem patch_selector (ρ : H →* (E ≃ₗᵢ[ℝ] E)) (faith : Function.Injective ρ)
    (L : Module.Basis (Fin 3) ℝ E)
    (pres : ∀ g x, x ∈ AxisOrders.lattice L → ρ g x ∈ AxisOrders.lattice L)
    (D : Finset Torus) [MulAction H D] (diff : Preserves H (fun x : D => x.val))
    (S : Finset D) (A : Layout D X) :
    ∃ p : Poly X, p.totalDegree ≤ selectorCost (Nat.card H) ∧
      ∀ v : X → ℝ, Boolean v → 0 ≤ eval v p ∧
        (eval v p = 0 ↔ correct H Subtype.val S (A.occupied v) ∧ A.consistent v) := by
  obtain ⟨q,hq,hz,ho⟩ := point_selector ρ faith L pres D diff S
  have fin := LatticePoint.finite_of_lattice ρ faith L pres
  have pos : 0 < Nat.card H := Nat.card_pos
  have hk : 2 ≤ selectorCost (Nat.card H) := by unfold selectorCost; omega
  exact ⟨_,A.degree hk hq,fun _ hv => A.specification hv hz ho⟩

end
end PairLab.Rooted
