module

public import PairLab.FiveForm
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

/-!
Adjoin a root of X^31 − 5 to the rational 5-integers. A monic power
basis transfers separation and cancellation from the base. Factoring
out powers of the root then proves that the new ring is a domain.
-/
namespace PairLab.Ramified
open FiveBasis Polynomial
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def defining : R[X] := X^31 - C 5
abbrev S := AdjoinRoot defining
def π : S := AdjoinRoot.root defining
def ι : R →+* S := AdjoinRoot.of defining

theorem monic : defining.Monic := monic_X_pow_sub_C _ (by decide)

theorem degree_pos : 0 < defining.degree := by
  rw [defining, degree_X_pow_sub_C (by decide : 0 < 31)]
  exact_mod_cast (by decide : 0 < 31)

theorem ι_injective : Function.Injective ι :=
  AdjoinRoot.of.injective_of_monic_of_degree_pos monic degree_pos

instance instCharZero : CharZero S where
  cast_injective m n h :=
    Nat.cast_injective (R := R) (ι_injective (by rw [map_natCast, map_natCast]; exact h))

theorem pi_pow : π^31 = (5 : S) := by
  have h := AdjoinRoot.mk_self (f := defining)
  change AdjoinRoot.mk defining (X ^ 31 - C 5) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h.trans (map_ofNat ι 5)

theorem root_mod : defining.eval₂ FiveForm.residue 0 = 0 := by
  rw [defining, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]
  rw [zero_pow (by decide : 31 ≠ 0), show (5 : ZMod 5) = 0 by decide, sub_zero]

def q : S →+* ZMod 5 := AdjoinRoot.lift FiveForm.residue 0 root_mod

@[simp] theorem q_pi : q π = 0 := AdjoinRoot.lift_root root_mod

@[simp] theorem q_ι (x : R) : q (ι x) = FiveForm.residue x :=
  AdjoinRoot.lift_of root_mod

theorem q_surjective : Function.Surjective q := by
  intro t
  exact ⟨(t.val : S), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem base_dvd (x : R) : FiveForm.residue x = 0 ↔ (5 : R) ∣ x := by
  constructor
  · intro hz
    by_cases h : x = 0
    · rw [h]; exact dvd_zero _
    obtain ⟨n, u, hu, eq⟩ := FiveForm.local_five.factor x h
    cases n with
    | zero =>
      rw [eq, pow_zero, one_mul] at hz
      exact ((hu.map FiveForm.residue).ne_zero hz).elim
    | succ k => rw [eq, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_ofNat, show (5 : ZMod 5) = 0 by decide, zero_mul]

theorem q_eq_zero_iff (x : S) : q x = 0 ↔ π ∣ x := by
  constructor
  · intro hx
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    change AdjoinRoot.lift FiveForm.residue 0 root_mod (AdjoinRoot.mk defining P) = 0 at hx
    rw [AdjoinRoot.lift_mk, eval₂_at_zero, base_dvd] at hx
    have constant : π ∣ ι (P.coeff 0) := by
      obtain ⟨y, hy⟩ := hx
      rw [hy, map_mul, map_ofNat, ← pi_pow]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 31 ≠ 0)) _
    have other : π ∣ AdjoinRoot.mk defining P - ι (P.coeff 0) := by
      obtain ⟨g, hg⟩ := X_dvd_sub_C (p := P)
      have h := congrArg (AdjoinRoot.mk defining) hg
      rw [map_sub, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
      exact ⟨_, h⟩
    exact (dvd_sub_left constant).mp other
  · rintro ⟨y, rfl⟩
    rw [map_mul, q_pi, zero_mul]

theorem base_separated (x : R) (h : ∀ n : ℕ, (5 : R)^n ∣ x) : x = 0 := by
  by_contra hn
  obtain ⟨n, u, hu, he⟩ := FiveForm.local_five.factor x hn
  obtain ⟨y, hy⟩ := h (n+1)
  rw [he, pow_succ, mul_assoc] at hy
  have h5 : (5 : R) ≠ 0 := by norm_num
  have hd : (5 : R) ∣ u := ⟨y, mul_left_cancel₀ (pow_ne_zero n h5) hy⟩
  exact (hu.map FiveForm.residue).ne_zero ((base_dvd u).mpr hd)

def basis := AdjoinRoot.powerBasisAux' monic

theorem coord_power (x : S) (n : ℕ) (i : Fin defining.natDegree) :
    basis.repr (π^(31*n) * x) i = (5 : R)^n * basis.repr x i := by
  have he : π^(31*n) * x = ((5 : R)^n) • x := by
    rw [pow_mul, pi_pow, Algebra.smul_def, map_pow, map_ofNat]
  rw [he, map_smul, smul_apply, smul_eq_mul]

theorem separated (x : S) (h : ∀ n : ℕ, π ^ n ∣ x) : x = 0 := by
  apply basis.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change basis.repr x i = 0
  apply base_separated
  intro n
  obtain ⟨y, hy⟩ := h (31*n)
  exact ⟨basis.repr y i, by rw [hy, coord_power]⟩

theorem pi_cancel {x y : S} (h : π * x = π * y) : x = y := by
  have eq : π^(31*1) * x = π^(31*1) * y := by
    change π^(30+1) * x = π^(30+1) * y
    rw [pow_succ, mul_assoc, mul_assoc, h]
  apply basis.repr.injective
  apply Finsupp.ext
  intro i
  have he := congrArg (fun z => basis.repr z i) eq
  simp only [coord_power, pow_one] at he
  exact mul_left_cancel₀ (by norm_num : (5 : R) ≠ 0) he

theorem pi_pow_cancel (n : ℕ) {x y : S} (h : π^n * x = π^n * y) : x = y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at h
    exact ih (pi_cancel h)

/-- A nonzero element has a first nonvanishing residue. -/
theorem factor {x : S} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : S), x = π^n * u ∧ q u ≠ 0 := by
  have hit : ∃ n : ℕ, ¬ π^n ∣ x := by
    by_contra! hn
    exact hx (separated x hn)
  have least := Nat.find_spec hit
  cases eq : Nat.find hit with
  | zero => rw [eq, pow_zero] at least; exact (least (one_dvd _)).elim
  | succ k =>
    have hk : π^k ∣ x := not_not.mp (Nat.find_min hit (m := k) (by omega))
    obtain ⟨u, hu⟩ := hk
    refine ⟨k, u, hu, ?_⟩
    intro hz
    obtain ⟨v, hv⟩ := (q_eq_zero_iff _).mp hz
    apply least
    exact ⟨v, by rw [eq, pow_succ, mul_assoc, ← hv, ← hu]⟩

instance instDomain : IsDomain S := by
  have : NoZeroDivisors S := by
    constructor
    intro x y h
    by_contra! ne
    obtain ⟨n, u, hu, hnu⟩ := factor ne.1
    obtain ⟨m, v, hv, hnv⟩ := factor ne.2
    rw [hu, hv, mul_mul_mul_comm, ← pow_add] at h
    have hz := pi_pow_cancel (n+m) (h.trans (mul_zero _).symm)
    have hq := congrArg q hz
    rw [map_mul, map_zero] at hq
    exact mul_ne_zero hnu hnv hq
  exact NoZeroDivisors.to_isDomain _

theorem pi_ne_zero : π ≠ 0 := by
  intro h
  have e := pi_pow
  rw [h, zero_pow (by decide : 31 ≠ 0)] at e
  exact (by norm_num : (0 : S) ≠ 5) e

theorem pi_prime : Prime π := by
  refine ⟨pi_ne_zero, ?_, ?_⟩
  · intro hu
    exact (hu.map q).ne_zero q_pi
  · intro x y
    rw [← q_eq_zero_iff, ← q_eq_zero_iff, ← q_eq_zero_iff, map_mul, mul_eq_zero]
    exact id

/-! ## Integral coefficients of the scaled exponential -/

def v (n : ℕ) := multiplicity (5 : ℕ) n.factorial
def exponent (n : ℕ) := 9*n - 31*v n

theorem legendre {n : ℕ} (hn : 0 < n) : 4 * v n < n :=
  sub_one_mul_multiplicity_factorial_lt_of_ne_zero 5 hn.ne'

theorem exponent_bound (n : ℕ) : n ≤ exponent n := by
  by_cases hn : 0 < n
  · have := legendre hn
    unfold exponent
    omega
  · omega

theorem exponent_tail {n : ℕ} (hn : 2 ≤ n) : 10 ≤ exponent n := by
  have := legendre (show 0 < n by omega)
  unfold exponent
  omega

theorem factorial_unit (n : ℕ) :
    ∃ u : Sˣ, (n.factorial : S) = π^(31 * v n) * (u : S) := by
  obtain ⟨a, ha⟩ := pow_multiplicity_dvd (5 : ℕ) n.factorial
  have hn : ¬ 5 ∣ a := by
    intro hd
    apply pow_succ_multiplicity_not_dvd (p := 5) (Nat.factorial_ne_zero n)
    rw [pow_succ]
    obtain ⟨r, hr⟩ := hd
    exact ⟨r, by rw [mul_assoc, ← hr, ← ha]⟩
  have hu : IsUnit (a : R) :=
    FiveForm.norm_unit ((padicNorm.nat_eq_one_iff (p := 5) a).mpr hn)
  have hs : IsUnit (a : S) := by simpa only [map_natCast] using hu.map ι
  refine ⟨hs.unit, ?_⟩
  rw [hs.unit_spec, pow_mul, pi_pow]
  exact_mod_cast ha

def unitPart (n : ℕ) : Sˣ := (factorial_unit n).choose

theorem factorial_spec (n : ℕ) :
    (n.factorial : S) = π^(31 * v n) * (unitPart n : S) :=
  (factorial_unit n).choose_spec

def E (n : ℕ) : S := π^(exponent n) * (↑(unitPart n)⁻¹ : S)

theorem factorial_E (n : ℕ) : (n.factorial : S) * E n = (π^9)^n := by
  have le : 31 * v n ≤ 9*n := by
    by_cases hn : 0 < n
    · have := legendre hn
      omega
    · simp [show n = 0 by omega, v]
  rw [factorial_spec, E, mul_mul_mul_comm, Units.mul_inv, mul_one, ← pow_add,
    exponent, Nat.add_sub_of_le le, pow_mul]

theorem pow_dvd_E (n : ℕ) : π^n ∣ E n :=
  dvd_mul_of_dvd_left (pow_dvd_pow _ (exponent_bound n)) _

theorem ten_dvd_E {n : ℕ} (hn : 2 ≤ n) : π^10 ∣ E n :=
  dvd_mul_of_dvd_left (pow_dvd_pow _ (exponent_tail hn)) _

end
end PairLab.Ramified
