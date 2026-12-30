module

public import PairLab.Odd

@[expose] public section

/-!
# The eight-site test for one odd subsystem

For each label with target offset `a`, put the common and private shifts at
`(h - a, 0)` and `(h - a + 1, 1 - p)`, with `h = (p - 1) / 2`. The second
private shift detects the unique jump in the centered representative. Each
label consequently fixes its common reading to `a` and its private one to `h`.
The count on the charge fiber is exactly zero or one.
-/

namespace PairLab.Odd

noncomputable section

variable {p m n : ℕ} {q : I → ℕ}

def half (p : ℕ) : ℕ := (p - 1) / 2

theorem half_spec (hp : _root_.Odd p) : half p + half p + 1 = p := by
  obtain ⟨k, hk⟩ := hp
  unfold half
  omega

/-- Shift to the interval from 0 to p−1, read the ordinary representative,
then subtract the shift in the private modulus. -/
def centered (r : ZMod p) : ZMod m :=
  ((r + (half p : ZMod p)).val : ZMod m) - (half p : ZMod m)

theorem centered_injective [NeZero p] (hm : p ≤ m) :
    Function.Injective (centered (p := p) (m := m)) := by
  intro r s hrs
  have he : r + (half p : ZMod p) = s + (half p : ZMod p) := by
    apply ZMod.cast_injective_of_le hm
    rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
    unfold centered at hrs
    exact sub_left_inj.mp hrs
  exact add_right_cancel he

theorem centered_neg [NeZero p] (hp : _root_.Odd p) (r : ZMod p) :
    centered (-r) = -(centered r : ZMod m) := by
  have hh := half_spec hp
  have hv := ZMod.val_lt (r + (half p : ZMod p))
  have hle : (r + (half p : ZMod p)).val ≤ half p + half p := by omega
  have hlt : half p + half p - (r + (half p : ZMod p)).val < p := by omega
  have he : -r + (half p : ZMod p) =
      ((half p + half p - (r + (half p : ZMod p)).val : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val]
    abel
  unfold centered
  rw [he, ZMod.val_natCast_of_lt hlt, Nat.cast_sub hle, Nat.cast_add]
  abel

theorem centered_half (hp : _root_.Odd p) :
    centered (half p : ZMod p) = (half p : ZMod m) := by
  have hh := half_spec hp
  have hlt : half p + half p < p := by omega
  unfold centered
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt, Nat.cast_add, add_sub_cancel_right]

/-- The ordinary step is one everywhere except at the positive endpoint. -/
theorem centered_jump [NeZero p] (hp : _root_.Odd p) (hm : p < m) (r : ZMod p) :
    centered r + (1 - (p : ZMod m)) = centered (r + 1) ↔ r = (half p : ZMod p) := by
  have hh : (half p + half p).succ = p := half_spec hp
  by_cases hr : r = (half p : ZMod p)
  · subst r
    have hzero : (half p : ZMod p) + 1 + half p = 0 := by
      rw [add_right_comm, ← Nat.cast_add, ← Nat.cast_succ, hh, ZMod.natCast_self]
    have hpm : (half p : ZMod m) + half p + 1 = p := by
      rw [← Nat.cast_add, ← Nat.cast_succ, hh]
    refine iff_of_true ?_ rfl
    rw [centered_half hp, centered, hzero, ZMod.val_zero, Nat.cast_zero, ← hpm]
    abel
  · have hlt : (r + (half p : ZMod p)).val + 1 < p := by
      have hv := ZMod.val_lt (r + (half p : ZMod p))
      by_contra h
      have he : (r + (half p : ZMod p)).val = half p + half p := by omega
      have hc := congrArg (fun k : ℕ => (k : ZMod p)) he
      simp only [ZMod.natCast_zmod_val, Nat.cast_add] at hc
      exact hr (add_right_cancel hc)
    have hv : (r + (half p : ZMod p) + 1).val = (r + (half p : ZMod p)).val + 1 := by
      simpa only [Nat.cast_succ, ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt hlt
    have hstep : centered (r + 1) = centered r + (1 : ZMod m) := by
      unfold centered
      rw [add_right_comm r 1, hv, Nat.cast_succ]
      abel
    have hnz : (p : ZMod m) ≠ 0 := by
      intro h
      have hp0 := ZMod.val_natCast_of_lt hm
      rw [h, ZMod.val_zero] at hp0
      exact NeZero.ne p hp0.symm
    refine iff_of_false ?_ hr
    rw [hstep]
    intro he
    have he' : 1 - (p : ZMod m) = 1 - 0 := (add_left_cancel he).trans (sub_zero _).symm
    exact hnz (sub_right_inj.mp he')

def codes (p : ℕ) (q : I → ℕ) (i : I) : ZMod p → ZMod (q i) := centered

def twoHits (m : ℕ) (a : ZMod p) : List (ZMod p × ZMod m) :=
  [((half p : ZMod p) - a, 0), ((half p : ZMod p) - a + 1, 1 - (p : ZMod m))]

def witness (q : I → ℕ) (a : I → ZMod p) : Hits p q :=
  fun i => twoHits (q i) (a i)

theorem witness_cost (q : I → ℕ) (a : I → ZMod p) : cost (witness q a) = 8 := by
  simp [cost, witness, twoHits, I]

/-- The first hit fixes the private reading. The second detects precisely the jump. -/
theorem twoHits_sum [NeZero p] [NeZero m] (hp : _root_.Odd p) (hm : p < m)
    (a r : ZMod p) : labelSum centered (twoHits m a) r = if r = a then 1 else 0 := by
  have he : r + ((half p : ZMod p) - a) = (half p : ZMod p) ↔ r = a := by
    rw [← add_sub_assoc, sub_eq_iff_eq_add, add_comm (half p : ZMod p) a]
    exact add_right_cancel_iff
  simp only [labelSum, twoHits, labelProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, occupation, add_zero, ← add_assoc r _ 1]
  rw [Finset.sum_eq_single_of_mem (centered (r + ((half p : ZMod p) - a)) : ZMod m)
    (Finset.mem_univ _)]
  · rw [ite_eq_left rfl, one_mul]
    simp only [centered_jump hp hm, he]
  · intro x _ hx
    rw [ite_eq_right hx, zero_mul]

theorem witness_private [NeZero p] [∀ i, NeZero (q i)] (hp : _root_.Odd p)
    (hq : ∀ i, p < q i) (a r : I → ZMod p) :
    (∑ x, weight (codes p q) (witness q a) r x) = if r = a then 1 else 0 := by
  rw [private_factor]
  by_cases hr : r = a
  · rw [ite_eq_left hr]
    apply Finset.prod_eq_one
    intro i _
    exact (twoHits_sum hp (hq i) (a i) (r i)).trans (ite_eq_left (congrFun hr i))
  · rw [ite_eq_right hr]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (twoHits_sum hp (hq i) (a i) (r i)).trans (ite_eq_right hi)

/-- The total unnormalized count for any queried and any target charge. -/
theorem witness_moment [NeZero p] [∀ i, NeZero (q i)] (hp : _root_.Odd p)
    (hq : ∀ i, p < q i) (a : I → ZMod p) (D : ZMod p) :
    moment (codes p q) (witness q a) D = if D = charge a then 1 else 0 := by
  unfold moment
  by_cases hd : D = charge a
  · rw [ite_eq_left hd]
    let z : Fiber D := ⟨a, hd.symm⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
    · rw [witness_private hp hq, ite_eq_left (show z.val = a from rfl)]
    · intro r _ hr
      rw [witness_private hp hq, ite_eq_right (show r.val ≠ a from fun h => hr (Subtype.ext h))]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro r _
    have hr : r.val ≠ a := fun h => hd (r.property.symm.trans (congrArg charge h))
    rw [witness_private hp hq, ite_eq_right hr]

/-- The same count directly on the three common and two pairs of private variables. -/
theorem linear_witness [NeZero p] [NeZero m] [NeZero n] (hp : _root_.Odd p)
    (hm : _root_.Odd m) (hn : _root_.Odd n) (hpm : p < m) (hpn : p < n)
    (a b : I → ZMod p) :
    linearMoment (codes p (moduli m n)) (witness (moduli m n) a) b =
      if charge b = charge a then 1 else 0 := by
  rw [linearMoment_eq hp hm hn]
  apply witness_moment hp
  intro i
  fin_cases i
  · exact hpm
  · exact hpm
  · exact hpn
  · exact hpn

def target (p : ℕ) : I → ZMod p := ![1, 0, 0, 0]

theorem charge_target (p : ℕ) : charge (target p) = 1 := by
  change (1 : ZMod p) + 0 - 0 - 0 = 1
  simp

theorem witness_pm [NeZero p] [∀ i, NeZero (q i)] (hp : _root_.Odd p)
    (hp3 : 3 ≤ p) (hq : ∀ i, p < q i) :
    moment (codes p q) (witness q (target p)) 1 = 1 ∧
    moment (codes p q) (witness q (target p)) (-1) = 0 := by
  have hn : (-1 : ZMod p) ≠ 1 := by
    rw [Ne, ZMod.neg_one_eq_one_iff]
    omega
  rw [witness_moment hp hq, witness_moment hp hq, charge_target, ite_eq_left rfl, ite_eq_right hn]
  exact ⟨rfl, rfl⟩

end

end PairLab.Odd
