module

public import PairLab.Degree
public import PairLab.Splitting
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Interpolation of fourth-order layers in character coordinates.
Inside one fixed quadratic fiber each coordinate has at most two values.
Applying the splitting lemma there avoids a separate affine-independence
argument for the quartic character table when interpolating a single layer.
-/

namespace PairLab.GroupLayers
open MvPolynomial Degree Splitting
open scoped Classical
noncomputable section

variable {I J U α : Type*}

def norm2 [Fintype I] (x : I → ℝ) : ℝ := ∑ i, (x i)^2

private theorem no_line [Fintype I] {x y z : I → ℝ}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hy : norm2 y = norm2 x) (hz : norm2 z = norm2 x)
    (t : ℝ) (line : ∀ i, x i = y i + t * (z i - y i)) : False := by
  have ht : t ≠ 0 := fun h => xy (funext fun i => by simpa [h] using line i)
  have ht' : t - 1 ≠ 0 := by
    intro h
    apply xz
    funext i
    have hi := line i
    rw [sub_eq_zero.mp h] at hi
    linarith
  have dd : 0 < ∑ i, (z i - y i)^2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp yz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))⟩
  have eq : norm2 x = (1-t) * norm2 y + t * norm2 z +
      t * (t-1) * (∑ i, (z i - y i)^2) := by
    simp only [norm2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [line i]
    ring
  rw [hy, hz] at eq
  exact (mul_ne_zero (mul_ne_zero ht ht') dd.ne') (by linarith only [eq])

private def diff (i : I) (y : I → ℝ) : Poly I := X i + C (-y i)

private theorem diff_degree (i : I) (y : I → ℝ) : (diff i y).totalDegree ≤ 1 := by
  exact (totalDegree_add _ _).trans (by simp only [totalDegree_X, totalDegree_C]; decide)

private theorem eval_diff (i : I) (y x : I → ℝ) : eval x (diff i y) = x i - y i := by
  simp [diff, sub_eq_add_neg]

private theorem normalize_affine {x : I → ℝ} {p : Poly I}
    (hp : p.totalDegree ≤ 1) (hx : eval x p ≠ 0) :
    ∃ q : Poly I, q.totalDegree ≤ 1 ∧ eval x q = 1 ∧
      ∀ y, eval y p = 0 → eval y q = 0 := by
  refine ⟨C (eval x p)⁻¹ * p, (scale_le _ _).trans hp, ?_, ?_⟩
  · rw [map_mul, eval_C, inv_mul_cancel₀ hx]
  · intro y hy
    rw [map_mul, hy, mul_zero]

theorem affine_pair [Fintype I] {x y z : I → ℝ}
    (xy : x ≠ y) (xz : x ≠ z) (hy : norm2 y = norm2 x) (hz : norm2 z = norm2 x) :
    ∃ p : Poly I, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 ∧ eval z p = 0 := by
  by_cases yz : y = z
  · subst z
    obtain ⟨i, hi⟩ := Function.ne_iff.mp xy
    obtain ⟨q, hq, h, vanish⟩ := normalize_affine (x := x) (diff_degree i y)
      (by rw [eval_diff]; exact sub_ne_zero.mpr hi)
    have h0 := vanish y (by rw [eval_diff, sub_self])
    exact ⟨q, hq, h, h0, h0⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm yz)
  have nz := sub_ne_zero.mpr hi
  let p (j : I) := C (z i - y i) * diff j y + C (y j - z j) * diff i y
  have val (j : I) (w : I → ℝ) :
      eval w (p j) = (z i - y i) * (w j - y j) + (y j - z j) * (w i - y i) := by
    simp only [p, map_add, map_mul, eval_C, eval_diff]
  have exists_j : ∃ j, eval x (p j) ≠ 0 := by
    by_contra! h
    apply no_line xy xz yz hy hz ((x i - y i) / (z i - y i))
    intro j
    have he := h j
    rw [val] at he
    field_simp
    linarith only [he]
  obtain ⟨j, hj⟩ := exists_j
  have deg : (p j).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le
    ((scale_le _ _).trans (diff_degree j y)) ((scale_le _ _).trans (diff_degree i y)))
  obtain ⟨q, hq, h, vanish⟩ := normalize_affine deg hj
  exact ⟨q, hq, h, vanish y (by rw [val]; ring), vanish z (by rw [val]; ring)⟩

theorem sphere_vanish [Fintype I] (S : Finset (I → ℝ)) (x : I → ℝ) (hx : x ∉ S)
    (norm : ∀ y ∈ S, norm2 y = norm2 x) :
    ∃ p : Poly I, p.totalDegree ≤ (S.card + 1) / 2 ∧ eval x p = 1 ∧ ∀ y ∈ S, eval y p = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨y, hy⟩ := hn
      have xy : x ≠ y := by rintro rfl; contradiction
      by_cases hn' : (S.erase y).Nonempty
      · obtain ⟨z, hz⟩ := hn'
        have hz' := (Finset.mem_erase.mp hz).2
        have xz : x ≠ z := by rintro rfl; contradiction
        obtain ⟨p, hp, px, py, pz⟩ := affine_pair xy xz (norm y hy) (norm z hz')
        have ss := (Finset.erase_ssubset hz).trans (Finset.erase_ssubset hy)
        obtain ⟨q, hq, qx, q0⟩ := ih _ ss (fun h => hx (ss.1 h)) (fun v h => norm v (ss.1 h))
        refine ⟨p * q, (totalDegree_mul _ _).trans ?_, by rw [map_mul, px, qx, one_mul], ?_⟩
        · rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy] at hq
          have := Finset.card_pos.mpr (show S.Nonempty from ⟨y, hy⟩)
          omega
        · intro v hv
          rw [map_mul]
          by_cases vy : v = y
          · rw [vy, py, zero_mul]
          by_cases vz : v = z
          · rw [vz, pz, zero_mul]
          rw [q0 v (Finset.mem_erase.mpr ⟨vz, Finset.mem_erase.mpr ⟨vy, hv⟩⟩), mul_zero]
      · have he : S = {y} := ((Finset.erase_eq_empty_iff _ _).mp
          (Finset.not_nonempty_iff_eq_empty.mp hn')).resolve_left
            (fun h => by simp [h] at hy)
        obtain ⟨p, hp, px, py, _⟩ := affine_pair xy xy (norm y hy) (norm y hy)
        exact ⟨p, by simpa [he] using hp, px, by simp [he, py]⟩
    · exact ⟨1, by simp, by simp, fun y hy => (hn ⟨y, hy⟩).elim⟩

def Interpolates (S : Finset (I → ℝ)) (n : ℕ) : Prop :=
  ∀ x ∈ S, ∃ p : Poly I, p.totalDegree ≤ n ∧
    ∀ y ∈ S, eval y p = if y = x then 1 else 0

theorem sphere_interpolation [Fintype I] {S : Finset (I → ℝ)}
    (norm : ∀ x ∈ S, ∀ y ∈ S, norm2 x = norm2 y) : Interpolates S (S.card / 2) := by
  intro x hx
  obtain ⟨p, hp, px, py⟩ := sphere_vanish (S.erase x) x (Finset.notMem_erase _ _)
    (fun y hy => norm y (Finset.mem_of_mem_erase hy) x hx)
  rw [Finset.card_erase_of_mem hx, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)] at hp
  refine ⟨p, hp, fun y hy => ?_⟩
  split
  · next h => rw [h, px]
  · next h => exact py y (Finset.mem_erase.mpr ⟨h, hy⟩)

/-! In each fiber the scalar character coordinates vary only by signs. -/

theorem sign_splits (S : Finset (I → ℝ))
    (sq : ∀ x ∈ S, ∀ y ∈ S, ∀ i, (x i)^2 = (y i)^2) :
    Splits (polynomials (fun x : S => x.val)) 1 := by
  intro A large
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp large
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun h => hxy (Subtype.ext h))
  refine ⟨fun z => z.val i, x, y, hx, hy, hi, ?_⟩
  intro b hb
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
  have nz : w.val i ≠ 0 := by
    intro h
    have zero (v : S) : v.val i = 0 := by
      have hv := sq v.val v.property w.val w.property i
      simpa [h] using hv
    exact hi ((zero x).trans (zero y).symm)
  let p : Poly I := C (2 * w.val i)⁻¹ * (X i + C (w.val i))
  have deg : p.totalDegree ≤ 1 :=
    (scale_le _ _).trans ((totalDegree_add _ _).trans (by simp))
  refine ⟨fun z => eval z.val p, ⟨p, deg, fun _ => rfl⟩, ?_⟩
  intro z _
  simp only [p, map_mul, eval_C, map_add, eval_X]
  split
  · next he =>
      rw [he, ← two_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) nz)]
  · next he =>
      have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (sq z.val z.property w.val w.property i)).resolve_left he
      rw [hneg, neg_add_cancel, mul_zero]

theorem sign_interpolation {S : Finset (I → ℝ)} {d : ℕ} (small : S.card ≤ 2 ^ d)
    (sq : ∀ x ∈ S, ∀ y ∈ S, ∀ i, (x i)^2 = (y i)^2) : Interpolates S d := by
  intro x hx
  let a : S := ⟨x, hx⟩
  let T := Finset.univ.erase a
  have size : T.card < 2 ^ d := by
    have hn : T.card < (Finset.univ : Finset S).card :=
      Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ a))
    exact (show T.card < S.card by simpa using hn).trans_le small
  obtain ⟨p, hp, hz, ho⟩ := polynomial_selector (sign_splits S sq) size
  have nz : eval x p ≠ 0 := (zero_lt_one.trans_le (ho a (by simp [T]))).ne'
  refine ⟨C (eval x p)⁻¹ * p, (scale_le _ _).trans (by simpa using hp), ?_⟩
  intro y hy
  rw [map_mul, eval_C]
  split
  · next h => rw [h, inv_mul_cancel₀ nz]
  · next h =>
      have hy' : (⟨y, hy⟩ : S) ∈ T :=
        Finset.mem_erase.mpr ⟨fun e => h (congrArg Subtype.val e), Finset.mem_univ _⟩
      have h0 : eval y p = 0 := hz _ hy'
      rw [h0, mul_zero]

def read (Q : J → Poly I) (x : I → ℝ) := fun j => eval x (Q j)

def fiber [Fintype J] (S : Finset (I → ℝ)) (Q : J → Poly I) (x : I → ℝ) :=
  S.filter (fun y => read Q y = read Q x)

theorem group_budget {b s q : ℕ} (hb : 1 ≤ b) (six : b ≤ 6) (size : b * s ≤ q)
    (large : q ≤ 48) :
    ∃ d : ℕ, s ≤ 2 ^ d ∧ 2 * (b / 2) + d ≤ if q ≤ 24 then 8 else 9 := by
  have bound (j : ℕ) (h : j ≤ b) : j * s ≤ q := (Nat.mul_le_mul_right _ h).trans size
  by_cases h₁ : b < 2
  · have := bound 1 hb
    exact ⟨6, by omega, by split <;> omega⟩
  by_cases h₄ : b < 4
  · have := bound 2 (by omega)
    exact ⟨5, by omega, by split <;> omega⟩
  by_cases h₆ : b < 6
  · have := bound 4 (by omega)
    exact ⟨4, by omega, by split <;> omega⟩
  have := bound 6 (by omega)
  by_cases hq : q ≤ 24
  · exact ⟨2, by omega, by rw [ite_eq_left hq]; omega⟩
  · exact ⟨3, by omega, by rw [ite_eq_right hq]; omega⟩

variable [Fintype I] [Fintype J]

/-- Quantitative input from the orbit of the quadratic characteristic data. -/
structure Layers (S : Finset (I → ℝ)) (Q : J → Poly I) : Prop where
  degree : ∀ j, (Q j).totalDegree ≤ 2
  norm : ∀ x ∈ S, ∀ y ∈ S, norm2 x = norm2 y
  normQ : ∀ x ∈ S, ∀ y ∈ S, norm2 (read Q x) = norm2 (read Q y)
  small : S.card ≤ 48
  six : (S.image (read Q)).card ≤ 6
  size : ∀ x ∈ S, (S.image (read Q)).card * (fiber S Q x).card ≤ S.card
  squares : ∀ x y, read Q x = read Q y → ∀ i, (x i)^2 = (y i)^2

def cost (q : ℕ) := min (q / 2) (if q ≤ 24 then 8 else 9)

theorem layer_interpolation {S : Finset (I → ℝ)} {Q : J → Poly I}
    (h : Layers S Q) : Interpolates S (cost S.card) := by
  unfold cost
  rcases le_total (S.card / 2) (if S.card ≤ 24 then 8 else 9) with le | le
  · rw [min_eq_left le]
    exact sphere_interpolation h.norm
  rw [min_eq_right le]
  intro x hx
  let B := S.image (read Q)
  have bx : read Q x ∈ B := Finset.mem_image_of_mem _ hx
  have nB : ∀ u ∈ B, ∀ v ∈ B, norm2 u = norm2 v := by
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact h.normQ a ha b hb
  obtain ⟨p, hp, ep⟩ := sphere_interpolation nB _ bx
  obtain ⟨d, small, budget⟩ := group_budget (Finset.card_pos.mpr ⟨_, bx⟩) h.six (h.size x hx) h.small
  have sq : ∀ a ∈ fiber S Q x, ∀ b ∈ fiber S Q x, ∀ i, (a i)^2 = (b i)^2 := by
    intro a ha b hb
    exact h.squares a b ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  obtain ⟨q, hq, eq⟩ := sign_interpolation small sq x (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  have pd := subst_le Q p 2 h.degree
  refine ⟨substReads Q p * q, (totalDegree_mul _ _).trans (by omega), ?_⟩
  intro y hy
  rw [map_mul, eval_subst]
  change eval (read Q y) p * _ = _
  rw [ep _ (Finset.mem_image_of_mem _ hy)]
  by_cases he : read Q y = read Q x
  · rw [ite_eq_left he, one_mul]
    exact eq y (Finset.mem_filter.mpr ⟨hy, he⟩)
  · rw [ite_eq_right he, zero_mul, ite_eq_right (show y ≠ x from fun e => he (congrArg _ e))]

/-! The tensor squares of all character blocks, including the trivial block. -/

variable {Γ : Type*}

def block (χ : I → Γ) (p : I × I) : Poly I :=
  if χ p.1 = χ p.2 then X p.1 * X p.2 else 0

def signed (χ : I → Γ) (ε : Γ → ℝ) (x : I → ℝ) := fun i => ε (χ i) * x i

omit [Fintype I] in
theorem block_degree (χ : I → Γ) (p : I × I) : (block χ p).totalDegree ≤ 2 := by
  unfold block
  split
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

omit [Fintype I] in
theorem block_squares {χ : I → Γ} {x y : I → ℝ}
    (h : read (block χ) x = read (block χ) y) (i : I) : (x i)^2 = (y i)^2 := by
  simpa [read, block, sq] using congrFun h (i,i)

omit [Fintype I] in
theorem block_signed (χ : I → Γ) (x : I → ℝ) (ε : Γ → ℝ) (he : ∀ c, ε c ^ 2 = 1) :
    read (block χ) (signed χ ε x) = read (block χ) x := by
  funext ⟨i,j⟩
  by_cases hij : χ i = χ j
  · simp only [read, block, ite_true, map_mul, eval_X, signed, hij]
    rw [mul_mul_mul_comm, ← sq, he, one_mul]
  · simp [read, block, hij]

omit [Fintype I] in
theorem block_eq_iff (χ : I → Γ) (x y : I → ℝ) :
    read (block χ) y = read (block χ) x ↔
      ∃ ε : Γ → ℝ, (∀ c, ε c ^ 2 = 1) ∧ y = signed χ ε x := by
  constructor
  · intro h
    have each (c : Γ) : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ i, χ i = c → y i = s * x i := by
      by_cases hn : ∃ j, χ j = c ∧ x j ≠ 0
      · obtain ⟨j, hj, nz⟩ := hn
        have eq (i : I) (hi : χ i = c) : y i * y j = x i * x j := by
          simpa [read, block, hi, hj] using congrFun h (i,j)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (block_squares h j) with pos | neg
        · refine ⟨1, by simp, fun i hi => ?_⟩
          rw [one_mul]
          exact mul_right_cancel₀ nz (by simpa [pos] using eq i hi)
        · refine ⟨-1, by norm_num, fun i hi => ?_⟩
          apply mul_right_cancel₀ nz
          have hm := eq i hi
          rw [neg] at hm
          linarith only [hm]
      · refine ⟨1, by simp, fun i hi => ?_⟩
        have hi₀ : x i = 0 := by by_contra hi'; exact hn ⟨i, hi, hi'⟩
        simpa [hi₀] using block_squares h i
    choose ε he hs using each
    exact ⟨ε, he, funext fun i => hs (χ i) i rfl⟩
  · rintro ⟨ε, he, rfl⟩
    exact block_signed χ x ε he

omit [Fintype I] in
theorem uniform_fibers (S : Finset (I → ℝ)) (Q : J → Poly I)
    (trans : ∀ x ∈ S, ∀ y ∈ S, ∃ e : (I → ℝ) ≃ (I → ℝ), e x = y ∧
      (∀ v ∈ S, e v ∈ S) ∧ (∀ v w, read Q v = read Q w → read Q (e v) = read Q (e w)))
    (x : I → ℝ) (hx : x ∈ S) :
    (S.image (read Q)).card * (fiber S Q x).card ≤ S.card := by
  calc
    _ = ∑ _ ∈ S.image (read Q), (fiber S Q x).card := by simp
    _ ≤ ∑ b ∈ S.image (read Q), (S.filter fun v => read Q v = b).card := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨e, he, hm, eq⟩ := trans x hx y hy
      apply Finset.card_le_card_of_injOn e _ e.injective.injOn
      intro v hv
      obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hm _ hv, by rw [eq _ _ hv', he]⟩
    _ = _ := (Finset.card_eq_sum_card_image _ _).symm

/-- Conditions on an orbit in simultaneous character coordinates. The
transport assumption says that each action takes a blockwise sign change
to another such sign change, as when permuting the character subspaces. -/
theorem character_layers (χ : I → Γ) (S : Finset (I → ℝ)) (small : S.card ≤ 48)
    (cover : ∃ A : Finset (I → ℝ), A.card ≤ 6 ∧ ∀ x ∈ S, ∃ a ∈ A,
      ∃ ε : Γ → ℝ, (∀ c, ε c ^ 2 = 1) ∧ x = signed χ ε a)
    (trans : ∀ x ∈ S, ∀ y ∈ S, ∃ e : (I → ℝ) ≃ (I → ℝ), e x = y ∧
      (∀ v ∈ S, e v ∈ S) ∧
      (∀ v, norm2 (e v) = norm2 v) ∧
      (∀ v, norm2 (read (block χ) (e v)) = norm2 (read (block χ) v)) ∧
      ∀ v ε, (∀ c, ε c ^ 2 = 1) → ∃ ε', (∀ c, ε' c ^ 2 = 1) ∧
        e (signed χ ε v) = signed χ ε' (e v)) :
    Layers S (block χ) := by
  refine ⟨block_degree χ, ?_, ?_, small, ?_, uniform_fibers S _ ?_, fun _ _ h => block_squares h⟩
  · intro x hx y hy
    obtain ⟨e, rfl, _, he, _⟩ := trans x hx y hy
    exact (he x).symm
  · intro x hx y hy
    obtain ⟨e, rfl, _, _, he, _⟩ := trans x hx y hy
    exact (he x).symm
  · obtain ⟨A, ha, cover⟩ := cover
    refine (Finset.card_le_card (t := A.image (read (block χ))) ?_).trans
      (Finset.card_image_le.trans ha)
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨a, ha, ε, he, rfl⟩ := cover x hx
    rw [block_signed χ a ε he]
    exact Finset.mem_image_of_mem _ ha
  · intro x hx y hy
    obtain ⟨e, he, hm, _, _, ht⟩ := trans x hx y hy
    refine ⟨e, he, hm, ?_⟩
    intro v w hw
    obtain ⟨ε, hε, rfl⟩ := (block_eq_iff χ w v).mp hw
    exact (block_eq_iff χ _ _).mpr (ht w ε hε)

/-! The outer equations force the quadratic readout into its orbit. They
do not on their own exclude additional sign patterns in the same fiber. -/

theorem quadratic_exclusion {S : Finset (I → ℝ)} {Q : J → Poly I}
    (h : Layers S Q) {x : I → ℝ} (outside : read Q x ∉ S.image (read Q)) :
    ∃ p : Poly I, p.totalDegree ≤ 6 ∧ (∀ y ∈ S, eval y p = 0) ∧ eval x p ≠ 0 := by
  have eq : ∃ q : Poly J, q.totalDegree ≤ 3 ∧
      (∀ y ∈ S, eval (read Q y) q = 0) ∧ eval (read Q x) q ≠ 0 := by
    by_cases same : ∀ y ∈ S, norm2 (read Q y) = norm2 (read Q x)
    · have norm : ∀ b ∈ S.image (read Q), norm2 b = norm2 (read Q x) := by
        intro b hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact same y hy
      obtain ⟨q, hq, ho, hz⟩ := sphere_vanish _ _ outside norm
      have six := h.six
      exact ⟨q, by omega, fun y hy => hz _ (Finset.mem_image_of_mem _ hy), by rw [ho]; norm_num⟩
    · push Not at same
      obtain ⟨z, hz, ne⟩ := same
      let q : Poly J := (∑ j : J, (X j)^2) + C (-norm2 (read Q z))
      have val (w : J → ℝ) : eval w q = norm2 w - norm2 (read Q z) := by
        simp [q, norm2, sub_eq_add_neg]
      have deg : q.totalDegree ≤ 3 := by
        apply (totalDegree_add _ _).trans
        apply max_le
        · exact totalDegree_finsetSum_le fun i _ => by rw [totalDegree_X_pow]; decide
        · rw [totalDegree_C]; decide
      exact ⟨q, deg, fun y hy => by rw [val, h.normQ y hy z hz, sub_self],
        by rw [val]; exact sub_ne_zero.mpr (Ne.symm ne)⟩
  obtain ⟨q, hq, hz, ho⟩ := eq
  refine ⟨substReads Q q, (subst_le Q q 2 h.degree).trans (by omega), ?_, ?_⟩
  · intro y hy
    rw [eval_subst]
    exact hz y hy
  · rw [eval_subst]
    exact ho

/-! Pass the indicators through the actual degree-four correlation map. -/

theorem selector48 [Fintype α] (points : α → U → ℝ) (T : Finset α)
    (V : I → Poly U) (deg : ∀ i, (V i).totalDegree ≤ 4)
    {S : Finset (I → ℝ)} {Q : J → Poly I} (layers : Layers S Q)
    (targets : ∀ i ∈ T, read V (points i) ∈ S)
    (size : ∀ b ∈ S, S.card * (fiberTargets (read V ∘ points) b T).card ≤ 48)
    (split : ∀ b ∈ S, Splits (polynomials (fun i : {i // read V (points i) = b} =>
      points i.val)) 8)
    (F : Poly I) (hF : F.totalDegree ≤ 12)
    (zero : ∀ x ∈ S, eval x F = 0)
    (outside : ∀ i, read V (points i) ∉ S → 0 < eval (read V (points i)) F) :
    ∃ p : Poly U, p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  refine global_selector48 points T (read V ∘ points) S targets size split
    (t := cost S.card) (min_le_left _ _) (min_le_right _ _) ?_
    (substReads V F) ((subst_le _ _ 4 deg).trans (by omega)) ?_ ?_
  · intro b hb
    obtain ⟨q, hq, hval⟩ := layer_interpolation layers b hb
    refine ⟨substReads V q, (subst_le V q 4 deg).trans (by omega), ?_⟩
    intro i hi
    rw [eval_subst]
    change eval ((read V ∘ points) i) q = _
    rw [hval _ hi]
  · intro i hi
    rw [eval_subst]
    exact zero _ hi
  · intro i hi
    rw [eval_subst]
    exact outside i hi

/-- On a finite candidate set it suffices to supply additional degree-six
equations only for impostors with the same quadratic readout. -/
theorem selector48_equations [Fintype α] (points : α → U → ℝ) (T : Finset α)
    (V : I → Poly U) (deg : ∀ i, (V i).totalDegree ≤ 4)
    {S : Finset (I → ℝ)} {Q : J → Poly I} (layers : Layers S Q)
    (targets : ∀ i ∈ T, read V (points i) ∈ S)
    (size : ∀ b ∈ S, S.card * (fiberTargets (read V ∘ points) b T).card ≤ 48)
    (split : ∀ b ∈ S, Splits (polynomials (fun i : {i // read V (points i) = b} =>
      points i.val)) 8)
    (inside : ∀ i, read V (points i) ∉ S → read Q (read V (points i)) ∈ S.image (read Q) →
      ∃ p : Poly I, p.totalDegree ≤ 6 ∧ (∀ y ∈ S, eval y p = 0) ∧
        eval (read V (points i)) p ≠ 0) :
    ∃ p : Poly U, p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  have each (i : α) : ∃ p : Poly I, p.totalDegree ≤ 6 ∧ (∀ y ∈ S, eval y p = 0) ∧
      (read V (points i) ∉ S → eval (read V (points i)) p ≠ 0) := by
    by_cases hi : read V (points i) ∈ S
    · exact ⟨0, by simp, by simp, fun h => (h hi).elim⟩
    have ex : ∃ p : Poly I, p.totalDegree ≤ 6 ∧ (∀ y ∈ S, eval y p = 0) ∧
        eval (read V (points i)) p ≠ 0 := by
      by_cases ho : read Q (read V (points i)) ∈ S.image (read Q)
      · exact inside i hi ho
      · exact quadratic_exclusion layers ho
    obtain ⟨p, hp, hz, ho⟩ := ex
    exact ⟨p, hp, hz, fun _ => ho⟩
  choose p hp hz ho using each
  refine selector48 points T V deg layers targets size split (∑ i, (p i)^2) ?_ ?_ ?_
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans (by have := hp i; omega)
  · intro y hy
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_pow, hz i y hy]; norm_num
  · intro i hi
    simp only [map_sum, map_pow]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (ho i hi)⟩

end
end PairLab.GroupLayers
