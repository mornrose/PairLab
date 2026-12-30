module

public import PairLab.Ramified
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Coordinates for matrices reducing to upper unitriangular form modulo 5.
The weights are 9, 19 and 29. In a product the original entries supply
31 powers of π for each surplus factor of 5, whereas the weights shift
by 30. This leaves a quadratic term divisible by at least π^10.
-/

namespace PairLab.Scaled
open FiveBasis Ramified
open scoped Classical
noncomputable section

abbrev ι := Fin 3 × Fin 3
abbrev Mat := Matrix (Fin 3) (Fin 3) R

def e (i j : Fin 3) : ℕ := if j ≤ i then 1 else 0
def w (i j : Fin 3) : ℕ := 3 * e i j + j.val - i.val
def c (i j : Fin 3) : ℕ := 10 * w i j - 1
def excess (i j k : Fin 3) : ℕ := e i k + e k j - e i j
def exponent (i j k : Fin 3) : ℕ := 10 + e i k + e k j - e i j

theorem weights : ∀ i j : Fin 3, c i j = 9 ∨ c i j = 19 ∨ c i j = 29 := by decide

theorem split_e : ∀ i j k : Fin 3, e i j + excess i j k = e i k + e k j := by decide

theorem exponent_ge : ∀ i j k : Fin 3, 10 ≤ exponent i j k := by decide

theorem exponent_eq : ∀ i j k : Fin 3, exponent i j k = 10 + excess i j k := by decide

theorem weight_balance : ∀ i j k : Fin 3,
    (c i j - 9) + 31 * excess i j k =
    exponent i j k + (c i k - 9) + (c k j - 9) := by decide

theorem exponent_cocycle : ∀ i j k l : Fin 3,
    exponent i j l + exponent i l k = exponent i j k + exponent k j l := by decide

variable {H : Type*} [Monoid H] (f : H →* Mat)

def Upper : Prop := ∀ g i j, j ≤ i → (5 : R) ∣ f g i j - (1 : Mat) i j

variable (upper : Upper f)

include upper in
theorem divisible (g : H) (i j : Fin 3) :
    (5 : R) ^ e i j ∣ f g i j - (1 : Mat) i j := by
  by_cases h : j ≤ i
  · rw [e, ite_eq_left h, pow_one]
    exact upper g i j h
  · rw [e, ite_eq_right h, pow_zero]
    exact one_dvd _

def y (g : H) (i j : Fin 3) : R := (divisible f upper g i j).choose

theorem y_spec (g : H) (i j : Fin 3) :
    f g i j - (1 : Mat) i j = (5 : R) ^ e i j * y f upper g i j :=
  (divisible f upper g i j).choose_spec

theorem y_one (i j : Fin 3) : y f upper 1 i j = 0 := by
  have h := y_spec f upper 1 i j
  rw [map_one, sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))

theorem y_mul (g h : H) (i j : Fin 3) :
    y f upper (g*h) i j = y f upper g i j + y f upper h i j +
      ∑ k, (5 : R) ^ excess i j k * y f upper g i k * y f upper h k j := by
  have matrix : f (g*h) - 1 = f g - 1 + (f h - 1) + (f g - 1) * (f h - 1) := by
    rw [map_mul, sub_mul, one_mul, mul_sub, mul_one]
    abel
  apply mul_left_cancel₀ (pow_ne_zero (e i j) (by norm_num : (5 : R) ≠ 0))
  rw [← y_spec, mul_add, mul_add, ← y_spec, ← y_spec, Finset.mul_sum]
  change (f (g*h) - 1) i j = _
  rw [matrix]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [y_spec f upper g, y_spec f upper h]
  calc
    _ = (5 : R) ^ (e i k + e k j) * (y f upper g i k * y f upper h k j) := by
      rw [pow_add]
      ring
    _ = _ := by rw [← split_e, pow_add]; ring

def x (g : H) (a : ι) : S :=
  π ^ (c a.1 a.2 - 9) * Ramified.ι (y f upper g a.1 a.2)

theorem x_injective (faith : Function.Injective f) : Function.Injective (x f upper) := by
  intro g h eq
  apply faith
  apply Matrix.ext
  intro i j
  have he : y f upper g i j = y f upper h i j :=
    ι_injective (mul_left_cancel₀ (pow_ne_zero (c i j - 9) pi_ne_zero) (congrFun eq (i,j)))
  exact sub_left_inj.mp (show f g i j - (1 : Mat) i j = f h i j - (1 : Mat) i j by
    rw [y_spec f upper g, y_spec f upper h, he])

theorem x_one : x f upper 1 = 0 := by
  funext a
  rw [x, y_one, map_zero, mul_zero, Pi.zero_apply]

theorem x_mul (g h : H) (i j : Fin 3) :
    x f upper (g*h) (i,j) = x f upper g (i,j) + x f upper h (i,j) +
      ∑ k : Fin 3, π ^ exponent i j k * x f upper g (i,k) * x f upper h (k,j) := by
  simp only [x, y_mul, map_add, map_sum, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_mul, map_pow, map_ofNat, ← pi_pow, ← pow_mul]
  have balance : π ^ (c i j - 9) * π ^ (31 * excess i j k) =
      π ^ exponent i j k * π ^ (c i k - 9) * π ^ (c k j - 9) := by
    rw [← pow_add, ← pow_add, ← pow_add, weight_balance]
  rw [← mul_assoc, ← mul_assoc, balance]
  ring

/-! ## The associative operation on the entire coordinate space -/

def quad (u v : ι → S) (a : ι) : S :=
  ∑ k : Fin 3, π ^ exponent a.1 a.2 k * u (a.1,k) * v (k,a.2)

def star (u v : ι → S) (a : ι) : S := u a + v a + quad u v a

theorem x_star (g h : H) : x f upper (g*h) = star (x f upper g) (x f upper h) :=
  funext fun a => x_mul f upper g h a.1 a.2

theorem quad_add_left (u v z : ι → S) :
    quad (u + v) z = quad u z + quad v z := by
  funext a
  simp only [quad, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem quad_add_right (u v z : ι → S) :
    quad u (v + z) = quad u v + quad u z := by
  funext a
  simp only [quad, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quad_assoc (u v z : ι → S) : quad (quad u v) z = quad u (quad v z) := by
  funext ⟨i,j⟩
  simp only [quad, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have cocycle : π ^ exponent i j l * π ^ exponent i l k =
      π ^ exponent i j k * π ^ exponent k j l := by
    rw [← pow_add, ← pow_add, exponent_cocycle]
  calc
    _ = (π ^ exponent i j l * π ^ exponent i l k) * (u (i,k) * v (k,l) * z (l,j)) := by ring
    _ = _ := by rw [cocycle]; ring

theorem star_zero (u : ι → S) : star u 0 = u := by funext a; simp [star, quad]
theorem zero_star (u : ι → S) : star 0 u = u := by funext a; simp [star, quad]

theorem star_assoc (u v z : ι → S) : star (star u v) z = star u (star v z) := by
  have defn (a b : ι → S) : star a b = a + b + quad a b := rfl
  simp only [defn, quad_add_left, quad_add_right, quad_assoc]
  abel

/-- Structure constants indexed by one output and two input entries. -/
def coeff (a b d : ι) : S :=
  if b.1 = a.1 ∧ d.2 = a.2 ∧ b.2 = d.1 then π ^ exponent a.1 a.2 b.2 else 0

theorem coeff_dvd (a b d : ι) : π^10 ∣ coeff a b d := by
  unfold coeff
  split
  · exact pow_dvd_pow _ (exponent_ge ..)
  · exact dvd_zero _

private theorem coeff_row (u v : ι → S) (i j m k : Fin 3) :
    (∑ d : ι, coeff (i,j) (m,k) d * u (m,k) * v d) =
      if m = i then π ^ exponent i j k * u (i,k) * v (k,j) else 0 := by
  by_cases hm : m = i
  · subst m
    rw [Finset.sum_eq_single_of_mem (k,j) (Finset.mem_univ _)]
    · simp [coeff]
    · rintro ⟨s,t⟩ _ hn
      have bad : ¬(t = j ∧ k = s) := fun h => hn (Prod.ext h.2.symm h.1)
      simp [coeff, bad]
  · simp [coeff, hm]

theorem quad_expand (u v : ι → S) (a : ι) :
    quad u v a = ∑ b : ι, ∑ d : ι, coeff a b d * u b * v d := by
  rcases a with ⟨i,j⟩
  rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [coeff_row, ite_true, quad]
  · intro m _ hm
    simp only [coeff_row, ite_eq_right hm, Finset.sum_const_zero]

theorem star_expand (u v : ι → S) (a : ι) :
    star u v a = u a + v a + ∑ b : ι, ∑ d : ι, coeff a b d * u b * v d := by
  rw [star, quad_expand]

theorem star_sub_dvd (u v : ι → S) (a : ι) :
    π^10 ∣ star u v a - (u a + v a) := by
  rw [star_expand, add_sub_cancel_left]
  exact Finset.dvd_sum fun b _ => Finset.dvd_sum fun d _ =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (coeff_dvd a b d) _) _

end
end PairLab.Scaled
