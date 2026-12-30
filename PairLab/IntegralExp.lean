module
public import PairLab.Commutant
public import PairLab.Ramified
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace PairLab.Analytic
open Ramified
open scoped Classical
noncomputable section

theorem exp_zero_coeff : E 0 = 1 := by simpa using factorial_E 0
theorem exp_one_coeff : E 1 = π^9 := by simpa using factorial_E 1

theorem coeff_split (n i : ℕ) (hi : i ≤ n) :
    E i * E (n-i) = E n * n.choose i := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : S) ≠ 0)
  calc
    _ = n.choose i * ((i.factorial : S) * E i) *
        (((n-i).factorial : S) * E (n-i)) := by
      have h : (n.factorial : S) = n.choose i * (i.factorial : S) * (n-i).factorial :=
        by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
      rw [h]; ring
    _ = _ := by
      rw [factorial_E,factorial_E,mul_assoc, ← pow_add,Nat.add_sub_of_le hi,← mul_assoc,
        factorial_E,mul_comm]

variable {ι A : Type} [CommRing A] [Algebra S A]

abbrev param (A : Type) [CommRing A] [Algebra S A] : A := algebraMap S A π
def term (x : A) (j : ℕ) := algebraMap S A (E j) * x^j

theorem term_dvd (x : A) (j : ℕ) : (param A)^j ∣ term x j := by
  unfold term param
  rw [← map_pow]
  exact dvd_mul_of_dvd_left (map_dvd _ (pow_dvd_E j)) _

theorem term_add (x y : A) (k : ℕ) :
    term (x+y) k = ∑ i ∈ Finset.range (k+1), term x i * term y (k-i) := by
  unfold term
  rw [add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have eq := congrArg (algebraMap S A) (coeff_split k i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [map_mul,map_mul,map_natCast] at eq
  rw [mul_mul_mul_comm (algebraMap S A (E i)) (x ^ i),eq]
  ring

def partialSum (x : A) (n : ℕ) := ∑ i ∈ Finset.range n, term x i

theorem partial_step (x : A) (n : ℕ) :
    (param A)^n ∣ partialSum x (n+1) - partialSum x n := by
  rw [partialSum,partialSum,Finset.sum_range_succ,add_sub_cancel_left]
  exact term_dvd x n

namespace Chart
variable (C : Chart ι S A π)

def exp (x : A) := (C.ready.complete (partialSum x) (partial_step x)).choose

theorem exp_close (x : A) (n : ℕ) : param A ^ n ∣ C.exp x - partialSum x n :=
  (C.ready.complete (partialSum x) (partial_step x)).choose_spec n

theorem triangle (x y : A) (n : ℕ) :
    partialSum (x+y) n =
      ∑ z ∈ ((Finset.range n) ×ˢ (Finset.range n)).filter (fun z => z.1+z.2 < n),
        term x z.1 * term y z.2 := by
  unfold partialSum
  simp_rw [term_add]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => (z.2,z.1-z.2)) (fun z _ => ⟨z.1+z.2,z.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,i⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_sigma,Finset.mem_range] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_sigma,Finset.mem_range] at *
    omega
  · rintro ⟨k,i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    rw [Nat.add_sub_of_le (by omega : i ≤ k)]
  · rintro ⟨i,j⟩ _
    simp
  · intros; rfl

theorem partial_mul (x y : A) (n : ℕ) :
    param A^n ∣ partialSum x n * partialSum y n - partialSum (x+y) n := by
  rw [triangle,partialSum,partialSum, Finset.sum_mul_sum,← Finset.sum_product']
  let s := (Finset.range n) ×ˢ (Finset.range n)
  let f := fun z : ℕ × ℕ => term x z.1 * term y z.2
  have h := Finset.sum_filter_add_sum_filter_not s (fun z => z.1 + z.2 < n) f
  rw [← h,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro z hz
  have le := le_of_not_gt (Finset.mem_filter.mp hz).2
  apply (pow_dvd_pow (param A) le).trans
  rw [pow_add]
  exact mul_dvd_mul (term_dvd _ _) (term_dvd _ _)

theorem exp_add (x y : A) : C.exp (x+y) = C.exp x * C.exp y := by
  symm
  apply sub_eq_zero.mp
  apply C.ready.sep
  intro n
  have d := dvd_sub
    (dvd_add (dvd_add (dvd_mul_of_dvd_left (C.exp_close x n) (C.exp y))
      (dvd_mul_of_dvd_right (C.exp_close y n) (partialSum x n))) (partial_mul x y n))
    (C.exp_close (x+y) n)
  convert d using 1
  ring

theorem exp_tail (x : A) (k : ℕ) (hx : param A ^ k ∣ x) :
    param A ^ (10+k) ∣ C.exp x - 1 - param A ^ 9 * x := by
  have main : partialSum x 2 = 1 + param A ^ 9 * x := by
    simp [partialSum,Finset.sum_range_succ,term,exp_zero_coeff,exp_one_coeff,param]
  have h : param A ^ (10+k) ∣ partialSum x (10+k) - partialSum x 2 := by
    let s := Finset.range (10+k)
    have sub : Finset.range 2 ⊆ s := Finset.range_mono (by omega)
    rw [partialSum, partialSum, ← Finset.sum_sdiff sub,add_sub_cancel_right]
    apply Finset.dvd_sum
    intro j hj
    have le : 2 ≤ j := le_of_not_gt (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hj).2)
    rw [pow_add,term]
    apply mul_dvd_mul
    · rw [← map_pow]
      exact map_dvd _ (ten_dvd_E le)
    · exact hx.trans (dvd_pow_self x (by omega))
  rw [← sub_add_eq_sub_sub, ← main]
  simpa only [sub_add_sub_cancel] using dvd_add (C.exp_close x (10+k)) h

theorem exp_zero : C.exp 0 = 1 := by
  apply sub_eq_zero.mp
  refine C.ready.sep _ (fun n => ?_)
  simpa using (pow_dvd_pow (param A) (by omega : n ≤ 10 + n)).trans
    (C.exp_tail 0 n (dvd_zero _))

theorem exp_kernel {x : A} (hx : C.exp x = 1) : x = 0 := by
  apply C.ready.sep
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := C.exp_tail x n ih
    rw [hx,sub_self,zero_sub,dvd_neg, show 10+n = 9+(n+1) by omega,pow_add] at h
    obtain ⟨y,hy⟩ := h
    rw [mul_assoc] at hy
    exact ⟨y, pow_reg C.ready 9 hy⟩

theorem exp_unit (x : A) : C.exp x * C.exp (-x) = 1 := by
  rw [← C.exp_add,add_neg_cancel,C.exp_zero]

theorem exp_injective : Function.Injective C.exp := by
  intro x y h
  apply sub_eq_zero.mp
  apply C.exp_kernel
  rw [sub_eq_add_neg,C.exp_add,h,C.exp_unit]

theorem exp_map (φ : A →ₐ[S] A) (x : A) : φ (C.exp x) = C.exp (φ x) := by
  apply sub_eq_zero.mp
  apply C.ready.sep
  intro n
  have h := map_dvd φ (C.exp_close x n)
  simp only [param, map_pow, AlgHom.commutes, map_sub, partialSum, map_sum, term, map_mul] at h
  simpa only [partialSum,term,sub_sub_sub_cancel_right] using dvd_sub h (C.exp_close (φ x) n)

theorem exp_first (x : A) :
    param A^10 ∣ C.exp x - 1 - param A^9 * x :=
  C.exp_tail x 0 (by simp)

include C in
theorem residue_zero_ne : (0:A) ≠ 1 := by
  intro h
  exact (show (0:S) ≠ 1 by exact zero_ne_one) (C.coeff_inj (by simpa only [map_zero,map_one] using h))

include C in
theorem no_zero {x y : A} (he : x*y=0) (hx : x ≠ 0) : y = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz : ∃ n : ℕ, ¬ param A^(n+1) ∣ x := by
    by_contra! h
    exact hx (C.ready.sep _ (fun n => (pow_dvd_pow _ (Nat.le_succ n)).trans (h n)))
  let n := Nat.find nz
  have nd : ¬ param A^(n+1) ∣ x := Nat.find_spec nz
  have h0 : param A^n ∣ x := by
    cases hn : n with
    | zero => simp
    | succ k => by_contra h; have hle : n ≤ k := Nat.find_min' nz h; omega
  obtain ⟨a,ha⟩ := h0
  have na : C.red a ≠ 0 := by
    intro e
    apply nd
    rw [ha,pow_succ]
    exact mul_dvd_mul_left _ ((C.ker a).mp e)
  rw [ha,mul_assoc] at he
  apply C.ready.sep
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    have hz : param A^(n+k)*(a*b) = 0 := by
      rw [hb] at he
      rw [pow_add,mul_assoc, mul_left_comm (param A^k) a]
      exact he
    have eb : a*b = 0 := pow_reg C.ready _ (hz.trans (mul_zero _).symm)
    have hb' : C.red b = 0 := (mul_eq_zero.mp
      (show C.red a * C.red b = 0 by rw [← map_mul,eb,map_zero])).resolve_left na
    rw [hb,pow_succ]
    exact mul_dvd_mul_left _ ((C.ker b).mp hb')

include C in
theorem domain : IsDomain A := by
  let _ : Nontrivial A := ⟨0,1,C.residue_zero_ne⟩
  let _ : NoZeroDivisors A := ⟨fun h => or_iff_not_imp_left.mpr (C.no_zero h)⟩
  let _ : IsCancelMulZero A := NoZeroDivisors.toIsCancelMulZero
  exact {}

include C in
theorem characteristic : CharZero A := by
  constructor
  intro n m h
  exact (Nat.cast_injective (R := S)) (C.coeff_inj (by simpa only [map_natCast] using h))

theorem exp_ne (x : A) : C.exp x ≠ 0 := by
  intro h
  exact C.residue_zero_ne (by simpa [h] using C.exp_unit x)

end Chart
end
end PairLab.Analytic
