module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Power moments for the particles removed in the separation step. The finite indices are
period-cell representatives, while multiplicities count physical images.
Only the outer sum is taken over a single period. No geometric bound on
the number of images in a box or on the cell size is assumed.
-/
namespace PairLab.Crowding
open scoped Classical
noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]

/-- Integer-exponent Young inequality. The induction step adds a nonnegative
multiple of the square of the difference. -/
theorem young (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n : ℝ) + 1) * x * y ^ n ≤ x ^ (n + 1) + (n : ℝ) * y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← sub_nonneg]
    calc
      _ = x * (x ^ (n + 1) + n * y ^ (n + 1) - (n + 1) * x * y ^ n) +
          (n + 1) * y ^ n * (x - y) ^ 2 := by
        simp only [pow_succ]
        ring
      _ ≥ 0 := add_nonneg (mul_nonneg hx (sub_nonneg.mpr ih))
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hy n)) (sq_nonneg _))

theorem box_power [Nonempty B] (n : ℕ) (m : B → ℝ) (hm : ∀ b, 0 ≤ m b) :
    (∑ b, m b) ^ (n + 1) ≤ (Fintype.card B : ℝ) ^ n * ∑ b, m b ^ (n + 1) := by
  let T : ℝ := Fintype.card B
  let M := ∑ b, m b
  have ht : 0 < T := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 ≤ M := Finset.sum_nonneg fun b _ => hm b
  have h : ((n : ℝ) + 1) * (T * M) * M ^ n ≤
      T ^ (n + 1) * (∑ b, m b ^ (n + 1)) + T * ((n : ℝ) * M ^ (n + 1)) := by
    calc
      _ = ∑ b, ((n : ℝ) + 1) * (T * m b) * M ^ n := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ b, ((T * m b) ^ (n + 1) + n * M ^ (n + 1)) :=
        Finset.sum_le_sum fun b _ => young n (mul_nonneg ht.le (hm b)) hM
      _ = _ := by
        simp only [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, T]
        rw [mul_left_comm (n : ℝ) (Fintype.card B : ℝ)]
  change M ^ (n + 1) ≤ T ^ n * ∑ b, m b ^ (n + 1)
  apply le_of_mul_le_mul_left _ ht
  rw [pow_succ T, pow_succ M] at h
  rw [pow_succ M]
  linarith only [h]

/-- `count i b j` counts the images of j in box b of the large ball
centered at i. `near j k` counts images of k at distance strictly less
than the short cutoff from j, including j itself. A box meeting j can
be recentered at the chosen image of j without losing any of its points. -/
structure Network (I B : Type*) [Fintype I] [Fintype B] where
  count : I → B → I → ℕ
  near : I → I → ℕ
  reverse : ∀ i j, (∑ b, count i b j) = ∑ b, count j b i
  fits : ∀ i b j, count i b j ≠ 0 → ∀ k, count i b k ≤ near j k

namespace Network
variable (N : Network I B)

def box (i : I) (b : B) : ℝ := ∑ j, (N.count i b j : ℝ)
def M (i : I) : ℝ := ∑ b, N.box i b
def s (i : I) : ℝ := ∑ j, (N.near i j : ℝ)

theorem box_nonneg (i : I) (b : B) : 0 ≤ N.box i b :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem M_nonneg (i : I) : 0 ≤ N.M i :=
  Finset.sum_nonneg fun b _ => N.box_nonneg i b

theorem s_nonneg (i : I) : 0 ≤ N.s i :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem box_le (i : I) (b : B) (j : I) (hj : N.count i b j ≠ 0) :
    N.box i b ≤ N.s j :=
  Finset.sum_le_sum fun k _ => Nat.cast_le.mpr (N.fits i b j hj k)

theorem box_moment (n : ℕ) (i : I) (b : B) :
    N.box i b ^ (n + 1) ≤ ∑ j, (N.count i b j : ℝ) * N.s j ^ n := by
  calc
    _ = ∑ j, (N.count i b j : ℝ) * N.box i b ^ n := by
      rw [← Finset.sum_mul, pow_succ']
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : N.count i b j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (N.box_nonneg i b) (N.box_le i b j hj) n) (Nat.cast_nonneg _)

theorem reverse_sum (f : I → ℝ) :
    (∑ i, ∑ b, ∑ j, (N.count i b j : ℝ) * f j) = ∑ j, N.M j * f j := by
  have row (i j : I) : (∑ b, (N.count i b j : ℝ)) = ∑ b, (N.count j b i : ℝ) := by
    exact_mod_cast N.reverse i j
  calc
    _ = ∑ i, ∑ j, (∑ b, (N.count j b i : ℝ)) * f j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, row i j]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, Finset.sum_comm]
      rfl

theorem mixed [Nonempty B] (n : ℕ) :
    (∑ i, N.M i ^ (n + 1)) ≤ ∑ i, N.M i * ((Fintype.card B : ℝ) * N.s i) ^ n := by
  calc
    _ ≤ ∑ i, (Fintype.card B : ℝ) ^ n * (∑ b, ∑ j, (N.count i b j : ℝ) * N.s j ^ n) := by
      apply Finset.sum_le_sum
      intro i _
      exact (box_power n (N.box i) (N.box_nonneg i)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => N.box_moment n i b)
          (by positivity))
    _ = _ := by
      rw [← Finset.mul_sum, N.reverse_sum (fun j => N.s j ^ n), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, mul_left_comm]

theorem moment_succ [Nonempty B] (n : ℕ) (hn : 0 < n) :
    (∑ i, N.M i ^ (n + 1)) ≤ (Fintype.card B : ℝ) ^ (n + 1) * ∑ i, N.s i ^ (n + 1) := by
  let T : ℝ := Fintype.card B
  have h : ((n : ℝ) + 1) * (∑ i, N.M i ^ (n + 1)) ≤
      (∑ i, N.M i ^ (n + 1)) + (n : ℝ) * (T ^ (n + 1) * ∑ i, N.s i ^ (n + 1)) := by
    calc
      _ ≤ ((n : ℝ) + 1) * ∑ i, N.M i * (T * N.s i) ^ n :=
        mul_le_mul_of_nonneg_left (N.mixed n) (by positivity)
      _ = ∑ i, ((n : ℝ) + 1) * N.M i * (T * N.s i) ^ n := by
        simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, (N.M i ^ (n + 1) + (n : ℝ) * (T * N.s i) ^ (n + 1)) :=
        Finset.sum_le_sum fun i _ =>
          young n (N.M_nonneg i) (mul_nonneg (Nat.cast_nonneg _) (N.s_nonneg i))
      _ = _ := by simp only [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  rw [add_mul, one_mul, add_comm] at h
  exact le_of_add_le_add_left h

theorem moment [Nonempty B] (a : ℕ) (ha : 2 ≤ a) :
    (∑ i, N.M i ^ a) ≤ (Fintype.card B : ℝ) ^ a * ∑ i, N.s i ^ a := by
  cases a with
  | zero => omega
  | succ n => exact N.moment_succ n (by omega)

/-! ## Charging new clusters and absorbing the loss -/

/-- A code consists of a kernel type and a slots array. With the deleted
anchor fixed, at most a further particle labels are used. Shorter arrays
may be padded, provided the code still distinguishes the charged terms. -/
theorem charged_loss {J : Type*} [Fintype J] {A P : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (P i)] (a : ℕ)
    (code : ∀ i, A i ↪ J × (Fin a → P i)) {C K : ℝ} (hC : 0 ≤ C)
    (cap : ∀ i, (Fintype.card (P i) : ℝ) ≤ K * (1 + N.M i))
    (cost : ∀ i, A i → ℝ) (lower : ∀ i t, -C ≤ cost i t) :
    -(C * Fintype.card J * K ^ a) * (∑ i, (1 + N.M i) ^ a) ≤ ∑ i, ∑ t, cost i t := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have card : (Fintype.card (A i) : ℝ) ≤ (Fintype.card J : ℝ) * (K * (1 + N.M i)) ^ a := by
    calc
      _ ≤ (Fintype.card (J × (Fin a → P i)) : ℝ) :=
        Nat.cast_le.mpr (Fintype.card_le_of_injective _ (code i).injective)
      _ = (Fintype.card J : ℝ) * (Fintype.card (P i) : ℝ) ^ a := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (cap i) a)
        (Nat.cast_nonneg _)
  calc
    _ = -(C * ((Fintype.card J : ℝ) * (K * (1 + N.M i)) ^ a)) := by
      rw [mul_pow]
      ring
    _ ≤ -(C * Fintype.card (A i)) := neg_le_neg (mul_le_mul_of_nonneg_left card hC)
    _ = ∑ _ : A i, -C := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun t _ => lower i t

/-- The local window sums exclude the anchor, while the two geometric
counts include it. Every deleted point has another deleted point nearby. -/
theorem shifted_moment [Nonempty B] (a : ℕ) (ha : 2 ≤ a)
    (self : ∀ i, 1 ≤ N.M i) (deleted : ∀ i, 2 ≤ N.s i)
    (θ : I → ℝ) (hθ : ∀ i, N.s i - 1 ≤ θ i) :
    (∑ i, (1 + N.M i) ^ a) ≤ (4 * (Fintype.card B : ℝ)) ^ a * ∑ i, θ i ^ a := by
  have hs : (∑ i, N.s i ^ a) ≤ (2 : ℝ) ^ a * ∑ i, θ i ^ a := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (N.s_nonneg i) (by linarith only [deleted i, hθ i]) a
  let T : ℝ := Fintype.card B
  calc
    _ ≤ (2 : ℝ) ^ a * ∑ i, N.M i ^ a := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith only [self i]) (by linarith only [self i]) a
    _ ≤ 2 ^ a * (T ^ a * ∑ i, N.s i ^ a) :=
      mul_le_mul_of_nonneg_left (N.moment a ha) (by positivity)
    _ ≤ 2 ^ a * (T ^ a * (2 ^ a * ∑ i, θ i ^ a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (pow_nonneg (Nat.cast_nonneg _) _))
        (by positivity)
    _ = _ := by
      rw [show 4 * (Fintype.card B : ℝ) = 2 * (T * 2) by unfold T; ring, mul_pow, mul_pow T]
      ring

/-- One coefficient works for every population and period cell. The total
pressure may also include retained particles. Even for the empty deleted
set we keep the full energy of the retained configuration. -/
theorem absorb [Nonempty B] (a : ℕ) (ha : 2 ≤ a)
    (self : ∀ i, 1 ≤ N.M i) (deleted : ∀ i, 2 ≤ N.s i)
    (θ : I → ℝ) (hθ : ∀ i, N.s i - 1 ≤ θ i)
    {C pressure kept restored : ℝ} (hC : 0 ≤ C)
    (hp : (∑ i, θ i ^ a) ≤ pressure)
    (loss : kept - C * (∑ i, (1 + N.M i) ^ a) ≤ restored) :
    kept + (Fintype.card I : ℝ) ≤
      restored + (C * (4 * (Fintype.card B : ℝ)) ^ a + 1) * pressure := by
  have count : (Fintype.card I : ℝ) ≤ pressure := by
    refine le_trans ?_ hp
    calc
      _ = ∑ _ : I, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ (by linarith only [hθ i, deleted i])
  have h := mul_le_mul_of_nonneg_left ((N.shifted_moment a ha self deleted θ hθ).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))) hC
  linarith only [count, loss, h]

theorem strict_absorb [Nonempty B] [Nonempty I] (a : ℕ) (ha : 2 ≤ a)
    (self : ∀ i, 1 ≤ N.M i) (deleted : ∀ i, 2 ≤ N.s i)
    (θ : I → ℝ) (hθ : ∀ i, N.s i - 1 ≤ θ i)
    {C pressure kept restored : ℝ} (hC : 0 ≤ C)
    (hp : (∑ i, θ i ^ a) ≤ pressure)
    (loss : kept - C * (∑ i, (1 + N.M i) ^ a) ≤ restored) :
    kept < restored + (C * (4 * (Fintype.card B : ℝ)) ^ a + 1) * pressure :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (Nat.cast_pos.mpr Fintype.card_pos))
    (N.absorb a ha self deleted θ hθ hC hp loss)

/-- The price per added cluster, the number of kernel types and the local
slot bound determine a coefficient independent of the period cell. -/
theorem charged_absorb [Nonempty B] {J : Type*} [Fintype J] {A P : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (P i)] (a : ℕ) (ha : 2 ≤ a)
    (self : ∀ i, 1 ≤ N.M i) (deleted : ∀ i, 2 ≤ N.s i)
    (θ : I → ℝ) (hθ : ∀ i, N.s i - 1 ≤ θ i)
    (code : ∀ i, A i ↪ J × (Fin a → P i)) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (cap : ∀ i, (Fintype.card (P i) : ℝ) ≤ K * (1 + N.M i))
    (cost : ∀ i, A i → ℝ) (lower : ∀ i t, -C ≤ cost i t)
    {pressure : ℝ} (hp : (∑ i, θ i ^ a) ≤ pressure) (kept : ℝ) :
    kept + (Fintype.card I : ℝ) ≤ kept + (∑ i, ∑ t, cost i t) +
      (C * Fintype.card J * K ^ a * (4 * (Fintype.card B : ℝ)) ^ a + 1) * pressure := by
  apply N.absorb a ha self deleted θ hθ (by positivity) hp
  rw [sub_eq_add_neg, ← neg_mul]
  exact add_le_add_right (N.charged_loss a code hC cap cost lower) _

end Network

/-! ## Directed pairs of actual periodic images -/

/-- An image of j relative to i is identified by its period translation.
The small-box condition compares two different translates even when both
represent the same particle label in the period cell. -/
structure Periodic (I B Λ : Type*) [AddGroup Λ] where
  wide : I → I → Finset Λ
  close : I → I → Finset Λ
  tile : I → I → Λ → B
  reverse : ∀ i j l, l ∈ wide i j → -l ∈ wide j i
  diameter : ∀ i j k u v, u ∈ wide i j → v ∈ wide i k →
    tile i j u = tile i k v → v - u ∈ close j k

namespace Periodic
variable {Λ : Type*} [AddGroup Λ] (P : Periodic I B Λ)

def boxImages (i : I) (b : B) (j : I) : Finset Λ :=
  (P.wide i j).filter fun l => P.tile i j l = b

omit [Fintype I] in
theorem partition (i j : I) :
    (∑ b, (P.boxImages i b j).card) = (P.wide i j).card :=
  (Finset.card_eq_sum_card_fiberwise (f := P.tile i j)
    (fun _ _ => Finset.mem_univ _)).symm

omit [Fintype I] [Fintype B] in
theorem reverse_card (i j : I) : (P.wide i j).card = (P.wide j i).card := by
  have le (i j : I) : (P.wide i j).card ≤ (P.wide j i).card :=
    Finset.card_le_card_of_injOn Neg.neg (fun l hl => P.reverse i j l hl) neg_injective.injOn
  exact le_antisymm (le i j) (le j i)

def network : Network I B where
  count i b j := (P.boxImages i b j).card
  near i j := (P.close i j).card
  reverse i j := by rw [P.partition, P.partition, P.reverse_card]
  fits := by
    intro i b j h k
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hu, hbu⟩ := Finset.mem_filter.mp hu
    apply Finset.card_le_card_of_injOn (fun v => v - u)
    · intro v hv
      obtain ⟨hv, hbv⟩ := Finset.mem_filter.mp hv
      exact P.diameter i j k u v hu hv (hbu.trans hbv.symm)
    · exact fun _ _ _ _ h => sub_left_inj.mp h

def images (S : I → I → Finset Λ) (i : I) : Finset (Σ _ : I, Λ) :=
  Finset.univ.sigma (S i)

theorem wide_card (i : I) :
    P.network.M i = ((images P.wide i).card : ℝ) := by
  unfold Network.M Network.box images
  rw [Finset.sum_comm, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change (∑ b, ((P.boxImages i b j).card : ℝ)) = _
    exact_mod_cast P.partition i j

theorem close_card (i : I) :
    P.network.s i = ((images P.close i).card : ℝ) := by
  rw [images, Finset.card_sigma, Nat.cast_sum]
  rfl

/-- The sum excludes exactly the untranslated copy of the center. -/
def others (i : I) := (images P.close i).erase ⟨i, 0⟩

theorem self_bound (i : I) (h : 0 ∈ P.wide i i) : 1 ≤ P.network.M i := by
  rw [P.wide_card]
  have hcard : 1 ≤ (images P.wide i).card :=
    Finset.card_pos.mpr ⟨⟨i, 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, h⟩⟩
  exact_mod_cast hcard

theorem short_bounds (i : I) (h : 0 ∈ P.close i i) (bad : (P.others i).Nonempty) :
    2 ≤ P.network.s i ∧ P.network.s i - 1 = ((P.others i).card : ℝ) := by
  have hmem : (⟨i, 0⟩ : Σ _ : I, Λ) ∈ images P.close i :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ _, h⟩
  have he : (P.others i).card + 1 = (images P.close i).card := Finset.card_erase_add_one hmem
  have hp := Finset.card_pos.mpr bad
  rw [P.close_card, ← he, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have h1 : (1 : ℝ) ≤ (P.others i).card := by exact_mod_cast hp
  exact ⟨by linarith, rfl⟩

theorem moment [Nonempty B] (a : ℕ) (ha : 2 ≤ a) :
    (∑ i, ((images P.wide i).card : ℝ) ^ a) ≤
      (Fintype.card B : ℝ) ^ a * ∑ i, ((images P.close i).card : ℝ) ^ a := by
  simpa only [P.wide_card, P.close_card] using P.network.moment a ha

/-- The window may see extra neighbors. The plateau on the close images
already suffices, with the untranslated anchor omitted. -/
theorem window_bound {U : Type*} [Fintype U] (i : I) (h : 0 ∈ P.close i i)
    (bad : (P.others i).Nonempty) (place : P.others i ↪ U) (θ : U → ℝ)
    (nonneg : ∀ y, 0 ≤ θ y) (flat : ∀ z, θ (place z) = 1) :
    P.network.s i - 1 ≤ ∑ y, θ y := by
  rw [(P.short_bounds i h bad).2]
  calc
    _ = ∑ y ∈ Finset.univ.image place, θ y := by
      rw [Finset.sum_image place.injective.injOn]
      simp [flat]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => nonneg y)

/-- The remaining particles use at most one slot per box. A restored
term is charged once, and its other labels are encoded in a slots array.
The coefficient depends only on the interaction and the number of boxes.
An empty deleted set gives the weak inequality with no surplus. -/
theorem repel [Nonempty B] {J : Type*} [Fintype J] {A V U : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (V i)] [∀ i, Fintype (U i)]
    (a : ℕ) (ha : 2 ≤ a)
    (wide_self : ∀ i, 0 ∈ P.wide i i) (close_self : ∀ i, 0 ∈ P.close i i)
    (bad : ∀ i, (P.others i).Nonempty)
    (place : ∀ i, P.others i ↪ U i) (θ : ∀ i, U i → ℝ)
    (nonneg : ∀ i y, 0 ≤ θ i y) (flat : ∀ i z, θ i (place i z) = 1)
    (code : ∀ i, A i ↪ J × (Fin a → V i))
    (slots : ∀ i, Fintype.card (V i) ≤ Fintype.card B + (images P.wide i).card)
    {C : ℝ} (hC : 0 ≤ C) (cost : ∀ i, A i → ℝ) (lower : ∀ i t, -C ≤ cost i t)
    {pressure : ℝ} (hp : (∑ i, (∑ y, θ i y) ^ a) ≤ pressure) (kept : ℝ) :
    kept + (Fintype.card I : ℝ) ≤ kept + (∑ i, ∑ t, cost i t) +
      (C * Fintype.card J * (Fintype.card B : ℝ) ^ a *
        (4 * (Fintype.card B : ℝ)) ^ a + 1) * pressure := by
  refine P.network.charged_absorb a ha (fun i => P.self_bound i (wide_self i))
    (fun i => (P.short_bounds i (close_self i) (bad i)).1)
    (fun i => ∑ y, θ i y)
    (fun i => P.window_bound i (close_self i) (bad i) (place i) (θ i) (nonneg i) (flat i))
    code hC (Nat.cast_nonneg _) ?_ cost lower hp kept
  intro i
  rw [P.wide_card, mul_add, mul_one]
  have hT : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  refine le_trans ?_ (add_le_add_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hT) (Fintype.card B : ℝ))
  exact_mod_cast slots i

end Periodic
end
end PairLab.Crowding
