module

public import PairLab.GroupLayers
public import PairLab.Penalty

@[expose] public section

/-!
Separation on a finite candidate set. On a fixed quadratic fiber every
coordinate has only two possible signs. The number of target points, not
the number of candidates, controls the cost of selecting that fiber.
No affine-independence hypothesis on a quartic character table is needed.
-/

namespace PairLab.FiberGate
open MvPolynomial Degree GroupLayers Splitting
open scoped Classical
noncomputable section

variable {I J U α : Type*} [Fintype I] [Fintype J]
variable {S : Finset (I → ℝ)} {Q : J → Poly I}

/-- If there are six quadratic fibers then a fiber may have eight targets.
Strict inequality in the splitting lemma requires four tests in that case. -/
theorem budget {b s : ℕ} (pos : 0 < b) (six : b ≤ 6) (size : b * s ≤ 48) :
    ∃ d : ℕ, s < 2 ^ d ∧ 2 * (b / 2) + d ≤ if b ≤ 5 then 8 else 10 := by
  have bound (m : ℕ) (h : m ≤ b) : m * s ≤ 48 := (Nat.mul_le_mul_right _ h).trans size
  by_cases h₂ : b < 2
  · have := bound 1 pos
    exact ⟨6, by omega, by split <;> omega⟩
  by_cases h₄ : b < 4
  · have := bound 2 (by omega)
    exact ⟨5, by omega, by split <;> omega⟩
  have := bound 4 (by omega)
  exact ⟨4, by omega, by split <;> omega⟩

def signCost (b : ℕ) := if b ≤ 5 then 8 else 10

/-- A term for one selected quadratic value. On all other selected
quadratic values the spherical indicator is zero. -/
theorem fiber_term (h : Layers S Q) (Z : Finset (I → ℝ))
    (b : J → ℝ) (hb : b ∈ S.image (read Q)) :
    ∃ p : Poly I, p.totalDegree ≤ signCost (S.image (read Q)).card ∧
      (∀ y ∈ S, eval y p = 0) ∧
      ∀ y ∈ Z, y ∉ S → read Q y ∈ S.image (read Q) →
        (if read Q y = b then 1 else 0) ≤ eval y p := by
  let B := S.image (read Q)
  have norm : ∀ a ∈ B, ∀ c ∈ B, norm2 a = norm2 c := by
    intro a ha c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact h.normQ x hx y hy
  obtain ⟨q, hq, eq⟩ := sphere_interpolation norm b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  let A := fiber (Z ∪ S) Q x
  let T : Finset A := Finset.univ.filter fun z => z.val ∈ S
  have size : T.card ≤ (fiber S Q x).card := by
    apply Finset.card_le_card_of_injOn (fun z : A => z.val) _ Subtype.val_injective.injOn
    intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp z.property).2⟩
  have sq : ∀ a ∈ A, ∀ c ∈ A, ∀ i, (a i)^2 = (c i)^2 := by
    intro a ha c hc
    exact h.squares a c ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
  have pos : 0 < B.card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hx⟩
  obtain ⟨d, small, lim⟩ := budget pos h.six ((h.size x hx).trans h.small)
  obtain ⟨p, hp, hz, ho⟩ := polynomial_selector (sign_splits A sq) (size.trans_lt small)
  have bound : (substReads Q q).totalDegree + p.totalDegree ≤ signCost B.card := by
    have hd := subst_le Q q 2 h.degree
    unfold signCost
    omega
  refine ⟨substReads Q q * p, (totalDegree_mul _ _).trans bound, ?_, ?_⟩
  · intro y hy
    rw [map_mul, eval_subst]
    change eval (read Q y) q * _ = 0
    rw [eq _ (Finset.mem_image_of_mem _ hy)]
    by_cases e : read Q y = read Q x
    · have mem : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hy, e⟩
      have zero : eval y p = 0 := hz ⟨y, mem⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      rw [zero, mul_zero]
    · rw [ite_eq_right e, zero_mul]
  · intro y hy hn hyB
    rw [map_mul, eval_subst]
    change _ ≤ eval (read Q y) q * _
    rw [eq _ hyB]
    by_cases e : read Q y = read Q x
    · simp only [e, ite_true, one_mul]
      have mem : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hy, e⟩
      exact ho ⟨y, mem⟩ (fun ht => hn (Finset.mem_filter.mp ht).2)
    · simp [e]

theorem inside (h : Layers S Q) (Z : Finset (I → ℝ)) :
    ∃ p : Poly I, p.totalDegree ≤ signCost (S.image (read Q)).card ∧
      (∀ y ∈ S, eval y p = 0) ∧
      ∀ y ∈ Z, y ∉ S → read Q y ∈ S.image (read Q) → 1 ≤ eval y p := by
  choose! p deg zero pos using fiber_term h Z
  refine ⟨∑ b ∈ S.image (read Q), p b, totalDegree_finsetSum_le deg, ?_, ?_⟩
  · intro y hy
    rw [map_sum]
    exact Finset.sum_eq_zero fun b hb => zero b hb y hy
  · intro y hy hn hyB
    rw [map_sum]
    have he := Finset.sum_le_sum (s := S.image (read Q)) (fun b hb => pos b hb y hy hn hyB)
    simpa [hyB] using he

/-- Quadratic values outside the orbit can be excluded one at a time.
Each equation vanishes on all targets. -/
theorem outside (h : Layers S Q) (Z : Finset (I → ℝ)) :
    ∃ p : Poly I, p.totalDegree ≤ 12 ∧ (∀ y ∈ S, eval y p = 0) ∧
      (∀ y, 0 ≤ eval y p) ∧ ∀ y ∈ Z, read Q y ∉ S.image (read Q) → 0 < eval y p := by
  let W := Z.filter fun y => read Q y ∉ S.image (read Q)
  have ex (y : I → ℝ) (hy : y ∈ W) :
      ∃ p : Poly I, p.totalDegree ≤ 6 ∧ (∀ z ∈ S, eval z p = 0) ∧ eval y p ≠ 0 :=
    quadratic_exclusion h (Finset.mem_filter.mp hy).2
  choose! p deg zero pos using ex
  refine ⟨∑ y ∈ W, (p y)^2, ?_, ?_, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro y hy
    exact (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (deg y hy))
  · intro z hz
    rw [map_sum]
    exact Finset.sum_eq_zero fun y hy => by rw [map_pow, zero y hy z hz]; norm_num
  · intro z
    simp only [map_sum, map_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro y hy hout
    have mem : y ∈ W := Finset.mem_filter.mpr ⟨hy, hout⟩
    simp only [map_sum, map_pow]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨y, mem, sq_pos_of_ne_zero (pos y mem)⟩

theorem gate12 (h : Layers S Q) (Z : Finset (I → ℝ)) :
    ∃ F : Poly I, F.totalDegree ≤ 12 ∧ (∀ y ∈ S, eval y F = 0) ∧
      ∀ y ∈ Z, y ∉ S → 1 ≤ eval y F := by
  obtain ⟨p, hp, pz, pin⟩ := inside h Z
  obtain ⟨q, hq, qz, nn, qout⟩ := outside h Z
  obtain ⟨c, hc, large⟩ := Penalty.dominate Z (fun y => eval y q) (fun y => eval y p - 1)
  refine ⟨C c * q + p, (totalDegree_add _ _).trans
    (max_le ((scale_le _ _).trans hq) (hp.trans (by unfold signCost; split <;> decide))), ?_, ?_⟩
  · intro y hy
    rw [map_add, map_mul, pz y hy, qz y hy, mul_zero, add_zero]
  · intro y hy hn
    rw [map_add, map_mul, eval_C]
    by_cases mem : read Q y ∈ S.image (read Q)
    · exact (pin y hy hn mem).trans (le_add_of_nonneg_left (mul_nonneg hc.le (nn y)))
    · linarith only [large y hy (qout y hy mem)]

/-- The only splitting assumption now concerns the original candidates in
each fourth-order layer. The intermediate sign-fiber gate is constructed. -/
theorem selector48 [Fintype α] (points : α → U → ℝ) (T : Finset α)
    (V : I → Poly U) (deg : ∀ i, (V i).totalDegree ≤ 4)
    (layers : Layers S Q)
    (targets : ∀ i ∈ T, read V (points i) ∈ S)
    (size : ∀ b ∈ S, S.card * (fiberTargets (read V ∘ points) b T).card ≤ 48)
    (split : ∀ b ∈ S, Splits (polynomials (fun i : {i // read V (points i) = b} =>
      points i.val)) 8) :
    ∃ p : Poly U, p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  obtain ⟨F, hd, hz, ho⟩ := gate12 layers (Finset.univ.image (read V ∘ points))
  refine GroupLayers.selector48 points T V deg layers targets size split F hd hz ?_
  intro i hi
  exact zero_lt_one.trans_le (ho _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi)

end
end PairLab.FiberGate
