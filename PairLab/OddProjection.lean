module

public import PairLab.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
Eliminating the residual signs on odd cosets. Convert the spins back
to binary values. On each odd coset, count ordered pairs symmetric about x.
In characteristic two the pairs at t and -t cancel unless t = 0. The same
count over the complex numbers sees only pairs of characters having equal
restriction to the subgroup. This avoids arithmetic of projection kernels.
-/
namespace PairLab.OddProjection
open Spectrum
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

section Fourier
variable (O : AddSubgroup G)

private theorem off_diagonal (u v : Dual G) (hne : ¬ ∀ t : O, u t = v t) :
    (∑ t : O, (v - u) t) = 0 := by
  let p : Dual O := u.compAddMonoidHom O.subtype
  let q : Dual O := v.compAddMonoidHom O.subtype
  have h : q ≠ p := fun h => hne (fun t => congrArg (fun c : Dual O => c t) h.symm)
  change (∑ t : O, (q - p) t) = 0
  rw [AddChar.sum_eq_ite, ite_eq_right (sub_ne_zero.mpr h)]

def paired (f : G → ℂ) (x : G) : ℂ := ∑ t : O, f (x + t) * f (x - t)

private theorem expand (P : Dual G → ℂ) (x : G) :
    paired O (inv P) x =
      ∑ u, ∑ v, (P u * P v) * (u (-x) * v (-x)) * ∑ t : O, (u - v) t := by
  simp only [paired, inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro t _
  rw [show -(x + (t : G)) = -x + -t by abel, show -(x - (t : G)) = -x + t by abel,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.sub_apply]
  ring

private theorem invert_pair (f : G → ℂ) (x : G) :
    paired O (inv (hat f)) x = (Fintype.card G : ℂ) ^ 2 * paired O f x := by
  simp only [paired, invert, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Only products on a common restriction fiber can contribute. -/
theorem paired_eq {f s : G → ℂ}
    (h : ∀ u v : Dual G, (∀ t : O, u t = v t) → hat s u * hat s v = hat f u * hat f v)
    (x : G) : paired O s x = paired O f x := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  rw [← invert_pair, ← invert_pair, expand, expand]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases he : ∀ t : O, u t = v t
  · rw [h u v he]
  · rw [off_diagonal O v u (fun h => he fun t => (h t).symm), mul_zero, mul_zero]

end Fourier

section Parity

private theorem fixed_neg {H : Type} [AddCommGroup H] [Fintype H]
    (odd : Odd (Fintype.card H)) {t : H} (he : -t = t) : t = 0 := by
  have ht : (2 : ℕ) • t = 0 := by
    rw [two_nsmul]
    simpa only [he] using neg_add_cancel t
  have h : Fintype.card H • t = 0 := card_nsmul_eq_zero
  obtain ⟨m, hm⟩ := odd
  rw [hm, add_smul, mul_comm 2 m, mul_smul, ht, smul_zero, one_smul, zero_add] at h
  exact h

variable (O : AddSubgroup G)

def count (p : G → ℕ) (x : G) : ℕ := ∑ t : O, p (x + t) * p (x - t)

theorem count_cast (p : G → ℕ) (x : G) :
    (count O p x : ℂ) = paired O (fun y => (p y : ℂ)) x := by
  simp only [count, paired, Nat.cast_sum, Nat.cast_mul]

/-- Reduction of the symmetric pair count modulo two recovers the center. -/
theorem count_parity (odd : Odd (Fintype.card O)) (p : G → ℕ) (x : G) :
    (count O p x : ZMod 2) = (p x : ZMod 2) := by
  let g (t : O) : ZMod 2 := (p (x + t) : ZMod 2) * p (x - t)
  have hpair : ∑ t ∈ Finset.univ.erase (0 : O), g t = 0 := by
    apply Finset.sum_involution (fun t _ => -t)
    · intro t _
      have he : g (-t) = g t := by simp [g, sub_eq_add_neg, mul_comm]
      rw [he, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro t ht _ he
      exact (Finset.mem_erase.mp ht).1 (fixed_neg odd he)
    · intro t _
      exact neg_neg _
    · intro t ht
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩
  simp only [count, Nat.cast_sum, Nat.cast_mul]
  change (∑ t : O, g t) = _
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ 0), hpair, add_zero]
  have sq : ∀ y : ZMod 2, y * y = y := by decide
  simp [g, sq]

end Parity

section Spins

variable (O : AddSubgroup G)

def mask (f : G → ℚ) (x : G) : ℕ := if f x = 1 then 1 else 0
def occupancy (f : G → ℚ) (x : G) : ℂ := mask f x

theorem doubled_hat (f : G → ℚ) (hf : ∀ x, f x = 1 ∨ f x = -1) (u : Dual G) :
    2 * hat (occupancy f) u =
      fourier f u + if u = 0 then (Fintype.card G : ℂ) else 0 := by
  have point (x : G) : 2 * occupancy f x = (f x : ℂ) + 1 := by
    rcases hf x with h | h <;> norm_num [occupancy, mask, h]
  calc
    _ = ∑ x, ((f x : ℂ) * u x + u x) := by
      rw [hat, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc, point, add_mul, one_mul]
    _ = _ := by rw [Finset.sum_add_distrib, AddChar.sum_eq_ite]; rfl

/-- The actual data needed are the products on each common restriction
fiber and the individual values on the trivial fiber. -/
theorem remove_of_products (hO : Odd (Fintype.card O)) (f s : G → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (pure : ∀ u : Dual G, (∀ t : O, u t = 1) → fourier s u = fourier f u)
    (prod : ∀ u v : Dual G, (∀ t : O, u t = v t) →
      fourier s u * fourier s v = fourier f u * fourier f v) :
    s = f := by
  have hbin (u v : Dual G) (h : ∀ t : O, u t = v t) :
      hat (occupancy s) u * hat (occupancy s) v =
        hat (occupancy f) u * hat (occupancy f) v := by
    apply mul_left_cancel₀ (show (2 : ℂ) * 2 ≠ 0 by norm_num)
    rw [mul_mul_mul_comm, mul_mul_mul_comm (2 : ℂ) 2, doubled_hat s hs, doubled_hat s hs,
      doubled_hat f hf, doubled_hat f hf]
    by_cases hu : u = 0
    · rw [pure u (fun t => by rw [hu]; rfl), pure v (fun t => by rw [← h t, hu]; rfl)]
    by_cases hv : v = 0
    · rw [pure u (fun t => by rw [h t, hv]; rfl), pure v (fun t => by rw [hv]; rfl)]
    rw [ite_eq_right hu, ite_eq_right hv, add_zero, add_zero, add_zero, add_zero, prod u v h]
  funext x
  have he : count O (mask s) x = count O (mask f) x := by
    apply Nat.cast_injective (R := ℂ)
    rw [count_cast, count_cast]
    exact paired_eq O hbin x
  have hp := congrArg (fun n : ℕ => (n : ZMod 2)) he
  rw [count_parity O hO, count_parity O hO] at hp
  rcases hf x with hx | hx <;> rcases hs x with hy | hy <;>
    simp [mask, hx, hy, show (-1 : ℚ) ≠ 1 by norm_num] at hp ⊢

/-- Values assigned to frequencies outside the support need not even
be signs. The Fourier equality forces the other transform to vanish there. -/
theorem remove_on_support (hO : Odd (Fintype.card O)) (f s : G → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (ε : Dual G → ℂ) (sign : ∀ u, fourier f u ≠ 0 → ε u = 1 ∨ ε u = -1)
    (block : ∀ u v, fourier f u ≠ 0 → fourier f v ≠ 0 →
      (∀ t : O, u t = v t) → ε u = ε v)
    (base : ∀ u, fourier f u ≠ 0 → (∀ t : O, u t = 1) → ε u = 1)
    (spec : ∀ u, fourier s u = ε u * fourier f u) :
    s = f := by
  apply remove_of_products O hO f s hf hs
  · intro u hu
    rw [spec]
    by_cases h : fourier f u = 0
    · rw [h, mul_zero]
    rw [base u h hu, one_mul]
  · intro u v huv
    rw [spec, spec]
    by_cases hu : fourier f u = 0
    · simp [hu]
    by_cases hv : fourier f v = 0
    · simp [hv]
    rw [block _ _ hu hv huv]
    rcases sign _ hv with h | h <;> simp [h]

theorem remove (hO : Odd (Fintype.card O)) (f s : G → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (ε : Dual G → ℂ) (sign : ∀ u, ε u = 1 ∨ ε u = -1)
    (block : ∀ u v, (∀ t : O, u t = v t) → ε u = ε v)
    (base : ε 0 = 1) (spec : ∀ u, fourier s u = ε u * fourier f u) :
    s = f :=
  remove_on_support O hO f s hf hs ε (fun u _ => sign u) (fun u v _ _ => block u v)
    (fun u _ hu => (block u 0 hu).trans base) spec

private theorem fourier_neg (f : G → ℚ) (u : Dual G) : fourier (-f) u = -fourier f u := by
  simp [fourier, hat, Finset.sum_neg_distrib]

omit [Fintype G] [AddCommGroup G] in
private theorem neg_spin {f : G → ℚ} (hf : ∀ x, f x = 1 ∨ f x = -1) (x : G) :
    (-f) x = 1 ∨ (-f) x = -1 := by
  rcases hf x with h | h <;> simp [h]

/-- The trivial restriction occurs on the support of every spin signal.
Otherwise the same criterion would identify f and its negative. -/
theorem pure_exists (hO : Odd (Fintype.card O)) (f : G → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ u : Dual G, fourier f u ≠ 0 ∧ ∀ t : O, u t = 1 := by
  by_contra h
  have eq : -f = f :=
    remove_on_support O hO f (-f) hf (neg_spin hf) (fun _ => -1)
      (fun _ _ => Or.inr rfl) (fun _ _ _ _ _ => rfl)
      (fun u hu ht => (h ⟨u, hu, ht⟩).elim)
      (fun u => by rw [fourier_neg, neg_one_mul])
  have bad : -f 0 = f 0 := congrFun eq 0
  rcases hf 0 with h₀ | h₀ <;> norm_num [h₀] at bad

/-- Without a prescribed sign on the trivial restriction the ambiguity
is exactly the global sign. This also covers zero mean signals. -/
theorem remove_up_to_sign (hO : Odd (Fintype.card O)) (f s : G → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (ε : Dual G → ℂ) (sign : ∀ u, fourier f u ≠ 0 → ε u = 1 ∨ ε u = -1)
    (block : ∀ u v, fourier f u ≠ 0 → fourier f v ≠ 0 →
      (∀ t : O, u t = v t) → ε u = ε v)
    (spec : ∀ u, fourier s u = ε u * fourier f u) : s = f ∨ s = -f := by
  obtain ⟨u, hu, htriv⟩ := pure_exists O hO f hf
  have common (v : Dual G) (hv : fourier f v ≠ 0) (ht : ∀ t : O, v t = 1) :
      ε v = ε u := block v u hv hu (fun t => (ht t).trans (htriv t).symm)
  rcases sign u hu with hp | hn
  · exact Or.inl (remove_on_support O hO f s hf hs ε sign block
      (fun v hv ht => (common v hv ht).trans hp) spec)
  · right
    have eq : -s = f := by
      refine remove_on_support O hO f (-s) hf (neg_spin hs) (fun v => -ε v) ?_ ?_ ?_ ?_
      · intro v hv
        rcases sign v hv with h | h <;> simp [h]
      · exact fun v w hv hw ht => congrArg Neg.neg (block _ _ hv hw ht)
      · intro v hv ht
        rw [common v hv ht, hn, neg_neg]
      · intro v
        rw [fourier_neg, spec, neg_mul]
    rw [← eq, neg_neg]

end Spins

end
end PairLab.OddProjection
