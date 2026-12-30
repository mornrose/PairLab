module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Cyclic phases for the translation reconstruction argument.
A common sign on generators cancels when two
such readings are divided. The residue construction uses only d and k.
-/
namespace PairLab.CyclicPhase
open Polynomial
open scoped IntermediateField
noncomputable section

/-! ## Two generators for every element of the doubled subgroup -/

private theorem choose_unit (d : ℕ) [NeZero d] (k : ℕ) :
    ∃ b : ℕ, b.Coprime d ∧ (b + 2 * k).Coprime d := by
  let r (p : ℕ) := if p ∣ 1 + 2 * k then 2 else 1
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id d.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun p hp q hq hn => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
      (fun hd => hn ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mp hd)))
  have good (p : ℕ) (hp : p.Prime) (hd : p ∣ d) : ¬p ∣ b ∧ ¬p ∣ b + 2 * k := by
    have he : b ≡ r p [MOD p] := hb p (hp.mem_primeFactors' hd)
    rw [he.dvd_iff dvd_rfl, (he.add_right (2 * k)).dvd_iff dvd_rfl]
    unfold r
    split
    next h =>
      constructor
      · intro h2
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
        subst p
        omega
      · intro h2
        have h' : p ∣ (1 + 2 * k) + 1 := by rwa [show 1 + 2 * k + 1 = 2 + 2 * k by omega]
        exact hp.not_dvd_one ((Nat.dvd_add_right h).mp h')
    next h => exact ⟨hp.not_dvd_one, h⟩
  exact ⟨b, (Nat.coprime_of_dvd (fun p hp hd => (good p hp hd).1)).symm,
    (Nat.coprime_of_dvd (fun p hp hd => (good p hp hd).2)).symm⟩

/-- An exact integer difference, including negative k and the trivial group. -/
theorem twice_difference (d : ℕ) [NeZero d] (k : ℤ) :
    ∃ a b : ℕ, a.Coprime d ∧ b.Coprime d ∧ (a : ℤ) - b = 2 * k := by
  obtain ⟨b, hb, ha⟩ := choose_unit d k.natAbs
  rcases le_total 0 k with hk | hk
  · exact ⟨b + 2 * k.natAbs, b, ha, hb, by omega⟩
  · exact ⟨b, b + 2 * k.natAbs, hb, ha, by omega⟩

variable {K : Type*} [Field K] {d : ℕ} [NeZero d]

/-- A signed character is specified by its value χ on a chosen generator.
Only the values at generating multiples are prescribed. -/
def Signed (d : ℕ) (f : ℕ → K) : Prop :=
  ∃ ε χ : K, (ε = 1 ∨ ε = -1) ∧ χ ^ d = 1 ∧
    ∀ a : ℕ, a.Coprime d → f a = ε * χ ^ a

theorem Signed.ratio {f : ℕ → K} (h : Signed d f) {a b : ℕ}
    (ha : a.Coprime d) (hb : b.Coprime d) {k : ℤ} (hk : (a : ℤ) - b = 2 * k) :
    f a / f b = f 1 ^ (2 * k) := by
  obtain ⟨ε, χ, he, hc, hf⟩ := h
  have hn : χ ≠ 0 := (IsUnit.of_pow_eq_one hc (NeZero.ne d)).ne_zero
  have hε : ε ≠ 0 := by rcases he with rfl | rfl <;> simp
  have hs : ε ^ (2 * k) = 1 := by
    rw [zpow_mul, show ε ^ (2 : ℤ) = 1 by rcases he with rfl | rfl <;> simp, one_zpow]
  rw [hf a ha, hf b hb, hf 1 (Nat.coprime_one_left _), pow_one, mul_div_mul_left _ _ hε,
    mul_zpow, hs, one_mul, ← hk, zpow_natCast_sub_natCast₀ hn]

/-- The same pair works simultaneously for every member of a given layer. -/
theorem shared_ratio {I : Type*} (f : I → ℕ → K) (hf : ∀ i, Signed d (f i)) (k : ℤ) :
    ∃ a b : ℕ, a.Coprime d ∧ b.Coprime d ∧ (a : ℤ) - b = 2 * k ∧
      ∀ i, f i a / f i b = f i 1 ^ (2 * k) := by
  obtain ⟨a, b, ha, hb, h⟩ := twice_difference d k
  exact ⟨a, b, ha, hb, h, fun i => (hf i).ratio ha hb h⟩

theorem opposite_coprime {b : ℕ} (hb : b.Coprime d) : ((d - 1) * b).Coprime d :=
  Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_self_sub_left (NeZero.pos d)).mpr (Nat.coprime_one_left d), hb⟩

theorem Signed.opposite {f : ℕ → K} (h : Signed d f) {b : ℕ} (hb : b.Coprime d) :
    f ((d - 1) * b) = (f b)⁻¹ := by
  obtain ⟨ε, χ, he, hc, hf⟩ := h
  have hε : ε * ε = 1 := by rcases he with rfl | rfl <;> simp
  have hsum : (d - 1) * b + b = d * b := by
    rw [← Nat.succ_mul, show (d - 1).succ = d from Nat.sub_add_cancel (NeZero.pos d)]
  apply eq_inv_of_mul_eq_one_left
  rw [hf _ (opposite_coprime hb), hf b hb, mul_mul_mul_comm, hε, one_mul,
    ← pow_add, hsum, pow_mul, hc, one_pow]

/-- A product of two generator readings needs no division by a variable
reading. This is the form used by the degree-two polynomial test. -/
theorem shared_product {I : Type*} (f : I → ℕ → K) (hf : ∀ i, Signed d (f i)) (k : ℤ) :
    ∃ a b : ℕ, a.Coprime d ∧ b.Coprime d ∧
      ∀ i, f i a * f i b = f i 1 ^ (2 * k) := by
  obtain ⟨a, b, ha, hb, _, h⟩ := shared_ratio f hf k
  refine ⟨a, (d - 1) * b, ha, opposite_coprime hb, fun i => ?_⟩
  rw [(hf i).opposite hb, ← div_eq_mul_inv, h]

variable [CharZero K] {ζ z : K}

theorem order_bound (hζ : IsPrimitiveRoot ζ d) (hz : IsOfFinOrder z) (hm : z ∈ ℚ⟮ζ⟯) :
    orderOf z ∣ 2 * d ∧ (Even d → orderOf z ∣ d) := by
  let E := ℚ⟮ζ⟯
  let : IsCyclotomicExtension {d} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {d} ℚ E
  let y : E := ⟨z, hm⟩
  have hprim : IsPrimitiveRoot y (orderOf z) := by
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      exact pow_orderOf_eq_one z
    · intro l hl
      exact orderOf_dvd_of_pow_eq_one (show z ^ l = 1 from congrArg Subtype.val hl)
  have hl := (IsCyclotomicExtension.zeta_spec d ℚ E).lcm_totient_le_finrank hprim
    (cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos d) hz.orderOf_pos))
  rw [IsCyclotomicExtension.finrank E (cyclotomic.irreducible_rat (NeZero.pos d))] at hl
  have hd := Nat.dvd_lcm_left d (orderOf z)
  have hφ := le_antisymm
    (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.lcm_pos (NeZero.pos d) hz.orderOf_pos))
      (Nat.totient_dvd_of_dvd hd)) hl
  have he := Nat.dvd_lcm_right d (orderOf z)
  constructor
  · rcases Nat.eq_or_eq_of_totient_eq_totient hd hφ with h | h
    · exact dvd_mul_of_dvd_right (h.symm ▸ he) _
    · exact h.symm ▸ he
  · intro hev
    rw [hev.eq_of_totient_eq_totient hd hφ]
    exact he

theorem signed_root (hζ : IsPrimitiveRoot ζ d) (hz : IsOfFinOrder z) (hm : z ∈ ℚ⟮ζ⟯) :
    ∃ ε χ : K, (ε = 1 ∨ ε = -1) ∧ χ ^ d = 1 ∧ z = ε * χ := by
  obtain ⟨hall, hev⟩ := order_bound hζ hz hm
  have hs : (z ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm d]
    exact orderOf_dvd_iff_pow_eq_one.mp hall
  rcases sq_eq_one_iff.mp hs with hp | hn
  · exact ⟨1, z, Or.inl rfl, hp, (one_mul z).symm⟩
  · have ho : Odd d := Nat.not_even_iff_odd.mp (fun h =>
      (show (1 : K) ≠ -1 by norm_num) ((orderOf_dvd_iff_pow_eq_one.mp (hev h)).symm.trans hn))
    exact ⟨-1, -z, Or.inr rfl, by rw [ho.neg_pow, hn, neg_neg], by simp⟩

/-! ## Transfer to all generating multiples -/

/-- Both evaluations have the same kernel because both minimal polynomials
are the same irreducible cyclotomic polynomial over ℚ. -/
theorem conjugate_zero (hζ : IsPrimitiveRoot ζ d) {a : ℕ} (ha : a.Coprime d) (P : ℚ[X]) :
    aeval ζ P = 0 ↔ aeval (ζ ^ a) P = 0 := by
  have hirr := cyclotomic.irreducible_rat (NeZero.pos d)
  have hm : minpoly ℚ ζ = minpoly ℚ (ζ ^ a) :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
      ((hζ.pow_of_coprime a ha).minpoly_eq_cyclotomic_of_irreducible hirr)
  constructor
  · intro h
    have hdiv := minpoly.dvd ℚ ζ h
    rw [hm] at hdiv
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval ℚ _)
  · intro h
    have hdiv := minpoly.dvd ℚ (ζ ^ a) h
    rw [← hm] at hdiv
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval ℚ _)

/-- The numerator and denominator are the same rational polynomials for
all multiples. The initial root-of-unity condition implies both are nonzero
at every primitive root. No ambient automorphism is assumed. -/
theorem signed_ratio (hζ : IsPrimitiveRoot ζ d) (P Q : ℚ[X])
    (hz : IsOfFinOrder (aeval ζ P / aeval ζ Q)) :
    Signed d (fun a => aeval (ζ ^ a) P / aeval (ζ ^ a) Q) := by
  have hm : aeval ζ P / aeval ζ Q ∈ ℚ⟮ζ⟯ :=
    (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨P, Q, rfl⟩
  obtain ⟨ε, χ, he, hc, hr⟩ := signed_root hζ hz hm
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hc
  obtain ⟨c, hce⟩ : ∃ c : ℚ, algebraMap ℚ K c = ε := by
    rcases he with h | h
    · exact ⟨1, by rw [map_one, h]⟩
    · exact ⟨-1, by rw [map_neg, map_one, h]⟩
  have hq : aeval ζ Q ≠ 0 := by
    intro h
    exact hz.isUnit.ne_zero (by rw [h, div_zero])
  have hzero : aeval ζ (P - C c * X ^ i * Q) = 0 := by
    simp only [map_sub, map_mul, aeval_C, aeval_X_pow, hce, hi, sub_eq_zero]
    exact (div_eq_iff hq).mp hr
  refine ⟨ε, χ, he, hc, ?_⟩
  intro a ha
  have hqa := mt (conjugate_zero hζ ha Q).mpr hq
  have h := (conjugate_zero hζ ha _).mp hzero
  simp only [map_sub, map_mul, aeval_C, aeval_X_pow, hce, sub_eq_zero] at h
  rw [pow_right_comm ζ a i, hi] at h
  exact (div_eq_iff hqa).mpr h

theorem ratio_twice (hζ : IsPrimitiveRoot ζ d) (P Q : ℚ[X])
    (hz : IsOfFinOrder (aeval ζ P / aeval ζ Q)) (k : ℤ) :
    ∃ a b : ℕ, a.Coprime d ∧ b.Coprime d ∧ (a : ℤ) - b = 2 * k ∧
      (aeval (ζ ^ a) P / aeval (ζ ^ a) Q) / (aeval (ζ ^ b) P / aeval (ζ ^ b) Q) =
        (aeval ζ P / aeval ζ Q) ^ (2 * k) := by
  obtain ⟨a, b, ha, hb, h⟩ := twice_difference d k
  exact ⟨a, b, ha, hb, h, by simpa only [pow_one] using (signed_ratio hζ P Q hz).ratio ha hb h⟩

/-! ## Finite Fourier sums with rational weights -/

variable {I : Type*} [Fintype I]

def weighted (c : I → ℚ) (w : I → K) (a : ℕ) : K := ∑ i, (c i : K) * (w i) ^ a

theorem polynomial_of_weighted (hζ : IsPrimitiveRoot ζ d) (w : I → K) (hw : ∀ i, w i ^ d = 1)
    (c : I → ℚ) : ∃ P : ℚ[X], ∀ a : ℕ, weighted c w a = aeval (ζ ^ a) P := by
  choose n _ hn using fun i => hζ.eq_pow_of_pow_eq_one (hw i)
  refine ⟨∑ i, C (c i) * X ^ n i, fun a => ?_⟩
  rw [weighted, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, aeval_C, aeval_X_pow, pow_right_comm ζ a (n i), hn i]
  rfl

theorem support_generator (hζ : IsPrimitiveRoot ζ d) (w : I → K) (hw : ∀ i, w i ^ d = 1)
    (c : I → ℚ) {a : ℕ} (ha : a.Coprime d) :
    weighted c w a ≠ 0 ↔ weighted c w 1 ≠ 0 := by
  obtain ⟨P, h⟩ := polynomial_of_weighted hζ w hw c
  rw [h a, h 1, pow_one]
  exact (conjugate_zero hζ ha P).symm.not

theorem signed_weighted (hζ : IsPrimitiveRoot ζ d) (w : I → K) (hw : ∀ i, w i ^ d = 1)
    (c b : I → ℚ) (h : IsOfFinOrder (weighted c w 1 / weighted b w 1)) :
    Signed d (fun a => weighted c w a / weighted b w a) := by
  obtain ⟨P, hp⟩ := polynomial_of_weighted hζ w hw c
  obtain ⟨Q, hq⟩ := polynomial_of_weighted hζ w hw b
  rw [hp, hq, pow_one] at h
  simp only [hp, hq]
  exact signed_ratio hζ P Q h

theorem signed_complex (d : ℕ) [NeZero d] (w : I → ℂ) (hw : ∀ i, w i ^ d = 1)
    (c b : I → ℚ)
    (h : IsOfFinOrder ((∑ i, (c i : ℂ) * w i) / ∑ i, (b i : ℂ) * w i)) :
    Signed d (fun a => (∑ i, (c i : ℂ) * w i ^ a) / ∑ i, (b i : ℂ) * w i ^ a) := by
  apply signed_weighted (Complex.isPrimitiveRoot_exp d (NeZero.ne d)) w hw c b
  simpa only [weighted, pow_one] using h

end
end PairLab.CyclicPhase
