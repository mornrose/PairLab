module
public import PairLab.Layer
public import PairLab.Extend
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace PairLab.Slice
open Spectrum
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℚ}

namespace EqualProducts
theorem mono {k l : ℕ} (h : EqualProducts f g k) (hle : l ≤ k) : EqualProducts f g l :=
  fun m hm => h m (hm.trans hle)

theorem on {I : Type} [Fintype I] {k : ℕ} (h : EqualProducts f g k) (v : I → Dual G)
    (size : Fintype.card I ≤ k) (hsum : ∑ i, v i = 0) :
    (∏ i, fourier f (v i)) = ∏ i, fourier g (v i) := by
  let e := (Fintype.equivFin I).symm
  have he : ∑ i, v (e i) = 0 := (Equiv.sum_comp e v).trans hsum
  exact (Equiv.prod_comp e (fun i => fourier f (v i))).symm.trans
    ((h _ size _ he).trans (Equiv.prod_comp e (fun i => fourier g (v i))))

theorem matches4 (h : EqualProducts f g 4) : Matches f g := by
  constructor
  · intro u
    simpa [Fin.prod_univ_succ] using h 2 (by decide) ![u,-u] (by simp [Fin.sum_univ_succ])
  · intro u v w s he
    have q : (∑ i : Fin 4, ![u,v,-w,-s] i) = 0 := by
      simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
        Finset.sum_empty,add_zero]
      rw [← add_assoc, he]
      abel
    simpa [Fin.prod_univ_succ,mul_assoc] using h 4 le_rfl _ q
end EqualProducts

theorem pair_of_double (h : Matches f g) (spin : Spin f)
    {u : Dual G} (hu : fourier f u ≠ 0) (k : ℤ) :
    ∃ v w : Dual G, v + w = k • (2 • u) ∧ fourier f v ≠ 0 ∧ fourier f w ≠ 0 ∧
      ratio f g v * ratio f g w = ratio f g u ^ (2*k) := by
  let N := Fintype.card G
  let r (a : ℕ) := ratio f g (a • u)
  have hz := h.finite_ratio spin hu
  have hs : CyclicPhase.Signed N r := by
    simpa only [r,ratio,fourier,hat,AddChar.nsmul_apply] using
      CyclicPhase.signed_complex N u (roots u) g f hz
  obtain ⟨a,b,ha,hb,he⟩ := CyclicPhase.twice_difference N k
  have eq := hs.ratio ha hb he
  change ratio f g (a • u) / ratio f g (b • u) = ratio f g (1 • u) ^ (2*k) at eq
  rw [one_smul] at eq
  have hn : ratio f g (a • u) / ratio f g (b • u) ≠ 0 :=
    eq.trans_ne (zpow_ne_zero _ (h.ratio_ne hu))
  have va : fourier f (a • u) ≠ 0 := by
    intro h0
    apply hn; rw [ratio,h0,div_zero,zero_div]
  have vb : fourier f (b • u) ≠ 0 := by
    intro h0
    apply hn; simp [ratio,h0]
  refine ⟨a • u, -(b • u), ?_, va, neg_ne vb, ?_⟩
  · rw [← natCast_zsmul u a, ← natCast_zsmul u b, ← sub_eq_add_neg, ← sub_smul,
      he,mul_comm,mul_smul]
    simp only [two_zsmul,two_nsmul]
  · rw [← eq, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (h.pair_ratio vb)]

/-- Account for the doubled phase on the actual Fourier support. -/
abbrev Supp (f : G → ℚ) := {u : Dual G // fourier f u ≠ 0}

theorem rprod (he : EqualProducts f g 8) {I : Type} [Fintype I] (u : I → Dual G)
    (card : Fintype.card I ≤ 8) (sum : ∑ i, u i = 0) (nz : ∀ i, fourier f (u i) ≠ 0) :
    (∏ i, ratio f g (u i)) = 1 := by
  simp only [ratio, Finset.prod_div_distrib]
  rw [← he.on u card sum,div_self (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)]

theorem double_lift (hf : Spin f) (he : EqualProducts f g 8) (rank : Thin (Dual G)) :
    ∃ t : G, ∀ u : Dual G, fourier f u ≠ 0 → ratio f g u ^ 2 = (u t) ^ 2 := by
  have mat := (he.mono (by decide : 4 ≤ 8)).matches4
  let z : Supp f → Phase := fun u => unit _ (mat.ratio_ne u.property)
  let X (u : Supp f) := 2 • u.val
  let Y (u : Supp f) := 2 • z u
  suffices ∃ t : G, ∀ j, val (Y j) = (X j) t by
    obtain ⟨t,ht⟩ := this
    refine ⟨t, fun u hu => ?_⟩
    have h := ht ⟨u,hu⟩
    simpa only [Y,X,val_smul,z,val_unit,AddChar.nsmul_apply] using h
  apply Extend.lift_short rank
  intro S c size eq
  choose a b hab hna hnb heq using
    fun j : Supp f => pair_of_double mat hf j.property (c j)

  let U (i : S × Bool) := if i.2 then a i.1 else b i.1
  have count : Fintype.card (S × Bool) ≤ 8 := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    omega
  have sum : ∑ i, U i = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [U,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,hab]
    exact (Finset.sum_coe_sort S (fun i => c i • X i)).trans eq
  have hn (i : S × Bool) : fourier f (U i) ≠ 0 := by
    unfold U
    split
    · exact hna _
    · exact hnb _
  have hp := rprod he U count sum hn
  rw [Fintype.prod_prod_type] at hp
  simp only [U,Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false,heq] at hp
  rw [Finset.prod_coe_sort S (fun i => ratio f g i.val ^ (2 * c i))] at hp
  rw [← val_eq_one,value_sum]
  simpa only [Y,val_doubled_smul,z,val_unit] using hp

end
end PairLab.Slice
