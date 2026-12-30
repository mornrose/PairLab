module

public import PairLab.Layer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
Synchronize the two primary components of a short relation. Only the
2-primary projection is modified. Every multiplier remains a unit modulo
the order of G, so rational Fourier coefficients retain their relative sign.
-/

namespace PairLab.Adjust
open Spectrum Slice CyclicPhase Polynomial
open scoped Classical
noncomputable section

variable {m d : ℕ}

/-- Using twice the 2-part as the first modulus keeps the multiplier odd
even if the original 2-part was one. Negative input coefficients are allowed. -/
def sync (k : ℕ) (hd : Odd d) (c : ℤ) : ℕ :=
  (Nat.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left (k+1))
    (c : ZMod (2^(k+1))).val 1).val

theorem sync_spec (k : ℕ) (hd : Odd d) (c : ℤ) (hc : Odd c) :
    (sync k hd c : ℤ) ≡ c [ZMOD ((2^k : ℕ) : ℤ)] ∧
    sync k hd c ≡ 1 [MOD d] ∧ (sync k hd c).Coprime (2^k * d) := by
  have he : sync k hd c ≡ (c : ZMod (2^(k+1))).val [MOD 2^(k+1)] ∧
      sync k hd c ≡ 1 [MOD d] :=
    (Nat.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left (k+1))
      (c : ZMod (2^(k+1))).val 1).property
  have hmod : (sync k hd c : ℤ) ≡ c [ZMOD ((2^(k+1) : ℕ) : ℤ)] := by
    refine (Int.natCast_modEq_iff.mpr he.1).trans ?_
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have htwo : (sync k hd c : ℤ) ≡ c [ZMOD 2] := by
    apply hmod.of_dvd
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    exact dvd_mul_left _ _
  have odd : Odd (sync k hd c) := by
    rw [Int.odd_iff] at hc
    unfold Int.ModEq at htwo
    rw [Nat.odd_iff]
    omega
  refine ⟨hmod.of_dvd ?_, he.2, Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_two_right.mpr odd).pow_right k, ?_⟩⟩
  · rw [pow_succ, Nat.cast_mul]
    exact dvd_mul_right _ _
  · exact Nat.coprime_of_mul_modEq_one 1 (by simpa only [mul_one] using he.2)

variable {A S : Type} [AddCommGroup A]

private theorem smul_congr {x : A} (hx : m • x = 0) {t : ℕ} {c : ℤ}
    (he : (t : ℤ) ≡ c [ZMOD (m : ℤ)]) : t • x = c • x := by
  have ha : (m : ℤ) • x = 0 := by simpa only [natCast_zsmul] using hx
  obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp he
  have h : (c - (t : ℤ)) • x = 0 := by
    rw [hb, mul_comm, mul_smul, ha, smul_zero]
  rw [sub_smul, natCast_zsmul, sub_eq_zero] at h
  exact h.symm

private theorem sum_project {B : Type} (L : List B) (p q : B → A) (n : ℕ)
    (h : ∀ i ∈ L, n • p i = q i) : n • (L.map p).sum = (L.map q).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, smul_add,
      h i (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- The two projections together detect zero, including for noncyclic groups. -/
theorem joint_zero (co : m.Coprime d) (x : A) (hm : m • x = 0) (hd : d • x = 0) :
    x = 0 := by
  have h := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd)
  rw [co.gcd_eq_one] at h
  simpa using Nat.eq_one_of_dvd_one h

theorem sync_sum (k : ℕ) (hd : Odd d) (u : S → A)
    (ann : ∀ s, (2^k * d) • u s = 0) (W : List (S × ℤ))
    (odd : ∀ a ∈ W, Odd a.2)
    (two : (W.map fun a => a.2 • (d • u a.1)).sum = 0)
    (other : (W.map fun a => (2^k : ℕ) • u a.1).sum = 0) :
    (W.map fun a => sync k hd a.2 • u a.1).sum = 0 := by
  apply joint_zero ((Nat.coprime_two_left.mpr hd).pow_left k)
  · refine (sum_project W _ _ _ ?_).trans other
    intro a ha
    obtain ⟨_, he, _⟩ := sync_spec k hd _ (odd a ha)
    rw [smul_comm]
    have hz : d • ((2^k : ℕ) • u a.1) = 0 := by
      rw [← mul_smul, mul_comm, ann]
    simpa only [Nat.cast_one, one_smul] using smul_congr hz (Int.natCast_modEq_iff.mpr he)
  · refine (sum_project W _ _ _ ?_).trans two
    intro a ha
    rw [smul_comm]
    exact smul_congr (m := 2^k) (by rw [← mul_smul, ann]) (sync_spec k hd _ (odd a ha)).1

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem lift_list (hm : ∃ k : ℕ, m = 2^k) (hd : Odd d) (card : Fintype.card G = m*d)
    (u : S → Dual G) (W : List (S × ℤ)) (odd : ∀ a ∈ W, Odd a.2)
    (two : (W.map fun a => a.2 • (d • u a.1)).sum = 0)
    (other : (W.map fun a => m • u a.1).sum = 0) :
    ∃ t : ℤ → ℕ, (∀ c, Odd c → (t c : ℤ) ≡ c [ZMOD (m : ℤ)] ∧
      t c ≡ 1 [MOD d] ∧ (t c).Coprime (Fintype.card G)) ∧
      (W.map fun a => t a.2 • u a.1).sum = 0 := by
  obtain ⟨k, rfl⟩ := hm
  refine ⟨sync k hd, ?_, sync_sum k hd u ?_ W odd two other⟩
  · rw [card]
    exact sync_spec k hd
  · intro s
    rw [← card, ← AddChar.card_eq (α := G)]
    exact card_nsmul_eq_zero

/-! ## Transfer through the same cyclotomic automorphism -/

private theorem paired_eval {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    (f : G → ℚ) (u : Dual G) (a : ℕ) :
    ∃ P : ℚ[X], fourier f u = aeval ζ P ∧ fourier f (a • u) = aeval (ζ^a) P := by
  obtain ⟨P, hP⟩ := polynomial_of_weighted hζ u (roots u) f
  refine ⟨P, ?_, ?_⟩
  · simpa only [weighted, pow_one, fourier, hat] using hP 1
  · exact hP a

/-- No spin hypothesis is necessary here. The two signals only need
rational coefficients, since the prescribed sign is itself rational. -/
theorem conjugate_sign {f g : G → ℚ} {u : Dual G} {a : ℕ} (ha : a.Coprime (Fintype.card G))
    (e : ZMod 2) (nz : fourier f u ≠ 0)
    (sg : fourier g u = (-1 : ℂ)^e.val * fourier f u) :
    fourier f (a • u) ≠ 0 ∧
    fourier g (a • u) = (-1 : ℂ)^e.val * fourier f (a • u) := by
  have hζ := Complex.isPrimitiveRoot_exp (Fintype.card G) Fintype.card_ne_zero
  obtain ⟨P, hp, hp'⟩ := paired_eval hζ f u a
  obtain ⟨Q, hq, hq'⟩ := paired_eval hζ g u a
  rw [hp] at nz
  rw [hp, hq] at sg
  rw [hp', hq']
  refine ⟨mt (conjugate_zero hζ ha P).mpr nz, ?_⟩
  have hz := conjugate_zero hζ ha (Q - C ((-1 : ℚ)^e.val) * P)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, sub_eq_zero] at hz
  exact hz.mp sg

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have all : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact all x

theorem sign_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x+y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp only [show (1+1 : ZMod 2) = 0 by decide, add_zero, zero_add,
      ZMod.val_zero, show (1 : ZMod 2).val = 1 by rfl, pow_zero, pow_one] <;> norm_num

theorem sign_sum {ι : Type} (T : Finset ι) (e : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ T, e i).val = ∏ i ∈ T, (-1 : ℂ) ^ (e i).val := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

private theorem list_sum {B : Type} [AddCommMonoid B] (W : List S) (f : S → B) :
    (W.map f).sum = ∑ i, f (W.get i) := by
  have h := congrArg (fun l => (l.map f).sum) (List.ofFn_get W)
  simp only [List.map_ofFn, List.sum_ofFn] at h
  exact h.symm

/-- Repeated entries in a frequency word are counted at their original
multiplicity. Products can be cancelled because the support is nonzero. -/
theorem parity_list {f g : G → ℚ} (u : S → Dual G) (e : S → ZMod 2) (W : List S)
    (zero : (W.map u).sum = 0)
    (nz : ∀ s ∈ W, fourier f (u s) ≠ 0)
    (sg : ∀ s ∈ W, fourier g (u s) = (-1 : ℂ)^(e s).val * fourier f (u s))
    (equal : EqualProducts f g 8) (short : W.length ≤ 8) :
    (W.map e).sum = 0 := by
  rw [list_sum] at zero ⊢
  have he := equal _ short (fun i => u (W.get i)) zero
  have hsg (i : Fin W.length) := sg (W.get i) (List.get_mem W i)
  have hp : (∏ i, fourier f (u (W.get i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => nz _ (List.get_mem W i)
  simp only [hsg, Finset.prod_mul_distrib] at he
  have hs : (∏ i, (-1 : ℂ) ^ (e (W.get i)).val) = 1 :=
    mul_right_cancel₀ hp (he.symm.trans (one_mul _).symm)
  rw [← sign_sum] at hs
  rcases bit_cases (∑ i, e (W.get i)) with h | h
  · exact h
  · rw [h, show (1 : ZMod 2).val = 1 by rfl] at hs
    norm_num at hs

/-- Synchronize the projections, transport the signs and cancel a single
zero-sum product of order at most eight. -/
theorem parity {f g : G → ℚ}
    (hm : ∃ k : ℕ, m = 2^k) (hd : Odd d) (card : Fintype.card G = m*d)
    (u : S → Dual G) (e : S → ZMod 2) (W : List (S × ℤ))
    (odd : ∀ a ∈ W, Odd a.2)
    (two : (W.map fun a => a.2 • (d • u a.1)).sum = 0)
    (other : (W.map fun a => m • u a.1).sum = 0)
    (nz : ∀ s, fourier f (u s) ≠ 0)
    (sg : ∀ s, fourier g (u s) = (-1 : ℂ)^(e s).val * fourier f (u s))
    (equal : EqualProducts f g 8) (short : W.length ≤ 8) :
    (W.map fun a => e a.1).sum = 0 := by
  obtain ⟨t, ht, hz⟩ := lift_list hm hd card u W odd two other
  have transfer (a : S × ℤ) (ha : a ∈ W) :=
    conjugate_sign (f := f) (g := g) (u := u a.1) (a := t a.2)
      (ht a.2 (odd a ha)).2.2 (e a.1) (nz a.1) (sg a.1)
  exact parity_list (S := S × ℤ) (f := f) (g := g) (fun a => t a.2 • u a.1) (fun a => e a.1) W hz
    (fun a ha => (transfer a ha).1) (fun a ha => (transfer a ha).2) equal short

end
end PairLab.Adjust
