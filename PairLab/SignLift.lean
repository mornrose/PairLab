module
public import PairLab.Translations
public import PairLab.BinaryLift
public import PairLab.Primary
public import PairLab.Adjust
@[expose] public section

/-! Simultaneous correction of residual signs. Blocks have one or two
entries, with zero odd projection. Pair constraints impose equality on
fibers; singleton constraints fix the sign on the trivial fiber. -/
namespace PairLab.Slice
open Spectrum BinaryLift
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] {f g : G → ℚ}

def opp (s : Supp f) : Supp f := ⟨-s.val,neg_ne s.property⟩

def oddPart (s : Supp f) := Primary.m G • s.val

theorem negOdd (s : Supp f) : oddPart (opp s) = - oddPart s := by
  simp [opp,oddPart]

theorem negTwo (s : Supp f) :
    Primary.v (fun s : Supp f => s.val) (opp s) =
      - Primary.v (fun s : Supp f => s.val) s := by
  apply Subtype.ext
  change Primary.d G • (-s.val) = - (Primary.d G • s.val)
  rw [smul_neg]

def Block (f : G → ℚ) :=
  {l : List (Supp f) // l.length ≤ 2 ∧ total oddPart l = 0}

theorem balance {e : Supp f → Slice.Bit}
    (sg : ∀ s, fourier g s.val = pm (e s) * fourier f s.val)
    (eq : EqualProducts f g 8) (thin : Thin (Dual G))
    (even : ∀ s, e (opp s) = e s) :
    ∃ β : Primary.P (fun s : Supp f => s.val) →+ Slice.Bit,
      ∀ l : Block f, β (total (Primary.v (fun s : Supp f => s.val)) l.val) = total e l.val := by
  let u : Supp f → Dual G := fun s => s.val
  refine character (Primary.two u) ?_ (Primary.v u) e
    (Primary.gen u) opp negTwo even (fun l : Block f => l.val) (fun l => l.property.1) ?_
  · refine le_trans (le_of_eq (congrArg Finset.card ?_)) (Primary.rank u thin)
    apply Finset.filter_congr_decidable
  intro l extra w hw _ hlen odd hz
  have h2 : (w.map fun a => a.2 • (Primary.d G • u a.1)).sum = 0 := by
    have h := congrArg (Primary.P u).subtype hz
    simp only [total,map_list_sum, List.map_map, map_zero,Function.comp_def, displacement,map_zsmul] at h
    exact h
  have hm : (w.map fun a => Primary.m G • u a.1).sum = 0 := by
    have hx : (w.map fun a => Primary.m G • u a.1).sum = total oddPart (w.map Prod.fst) := by
      rw [total,List.map_map]; rfl
    rw [hx]
    rw [hw, total_append, pad_total _ _ negOdd, add_zero, total_flatMap]
    exact List.sum_eq_zero (fun x hx => by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      exact b.property.2)
  exact Adjust.parity (Primary.power G) (Primary.odd G) (Primary.card_eq G)
    u e w odd h2 hm (fun s => s.property) sg eq hlen

def bits (f g : G → ℚ) (s : Supp f) : Slice.Bit :=
  if ratio f g s.val = 1 then 0 else 1

theorem bits_eq (sign : ∀ u, fourier f u ≠ 0 → ratio f g u ^ 2 = 1) (s : Supp f) :
    ratio f g s.val = pm (bits f g s) := by
  unfold bits
  split
  · next he => rw [he,pm_zero]
  · next he => exact ((sq_eq_one_iff.mp (sign _ s.property)).resolve_left he).trans pm_one.symm

theorem bits_even (sign : ∀ u, fourier f u ≠ 0 → ratio f g u ^ 2 = 1)
    (eq : EqualProducts f g 8) (s : Supp f) : bits f g (opp s) = bits f g s := by
  have mat := (eq.mono (by decide : 4 ≤ 8)).matches4
  apply pm_inj
  rw [← bits_eq sign,← bits_eq sign]
  apply mul_left_cancel₀ (mat.ratio_ne s.property)
  exact (mat.pair_ratio s.property).trans (by rw [← sq,sign _ s.property])

theorem signed_correction (sign : ∀ u, fourier f u ≠ 0 → ratio f g u ^ 2 = 1)
    (eq : EqualProducts f g 8) (thin : Thin (Dual G)) :
    ∃ t : G, (∀ s : Supp f, ratio f (shift t g) s.val = 1 ∨
      ratio f (shift t g) s.val = -1) ∧
      (∀ s r : Supp f, oddPart s = oddPart r →
        ratio f (shift t g) s.val = ratio f (shift t g) r.val) ∧
      (∀ s : Supp f, oddPart s = 0 → ratio f (shift t g) s.val = 1) := by
  let u := fun s : Supp f => s.val
  let e := bits f g
  have sg (s : Supp f) : fourier g s.val = pm (e s) * fourier f s.val :=
    (div_eq_iff s.property).mp (bits_eq sign s)
  have even := bits_even sign eq
  obtain ⟨β,hβ⟩ := balance sg eq thin even
  obtain ⟨t,ht⟩ := Primary.lift u β
  let c (s : Supp f) := e s - β (Primary.v u s)
  have value (s : Supp f) : ratio f (shift t g) s.val = pm (c s) := by
    have flip : (u s) (-t) = pm (-β (Primary.v u s)) := by
      rw [AddChar.map_neg_eq_inv,ht]
      apply inv_eq_of_mul_eq_one_right
      change pm _ * _ = 1
      rw [← pm_add,add_neg_cancel,pm_zero]
    unfold ratio c
    rw [shift_hat,sg,mul_right_comm, mul_div_cancel_right₀ _ s.property,
      sub_eq_add_neg,pm_add]
    exact congrArg _ flip
  refine ⟨t, ?_, ?_, ?_⟩
  · intro s
    rw [value]
    exact pm_sign _
  · intro s r he
    let l : Block f := ⟨[s,opp r],by simp,by simp [negOdd,he]⟩
    have h : β (Primary.v u s - Primary.v u r) = e s + e r := by
      simpa only [l,total_cons,total_nil,add_zero,negTwo,even,u,e,sub_eq_add_neg] using hβ l
    rw [map_sub] at h
    have twice : e r + e r = 0 := (show ∀ x : ZMod 2, x + x = 0 by decide) _
    rw [value,value]
    apply congrArg pm
    unfold c
    have d : e s - e r = β (Primary.v u s) - β (Primary.v u r) := by
      rw [h,sub_eq_add_neg,neg_eq_of_add_eq_zero_left twice]
    calc
      _ = (e s - e r) - β (Primary.v u s) + e r := by abel
      _ = _ := by rw [d]; abel
  · intro s he
    have h := hβ ⟨[s],by simp,by simp [he]⟩
    simp only [total_cons,total_nil,add_zero] at h
    rw [value,show c s = 0 from sub_eq_zero.mpr h.symm,pm_zero]

theorem remove_signs (hf : Spin f) (hg : Spin g) (eq : EqualProducts f g 8)
    (thin : Thin (Dual G)) (sign : ∀ u, fourier f u ≠ 0 → ratio f g u ^ 2 = 1) :
    ∃ t : G, shift t g = f := by
  obtain ⟨t,hs,hb,h0⟩ := signed_correction sign eq thin
  refine ⟨t,OddProjection.remove_on_support (Primary.O G) (Primary.odd_card G)
    f (shift t g) (fun x => sq_eq_one_iff.mp (hf x))
    (fun x => sq_eq_one_iff.mp (shift_spin t hg x)) (ratio f (shift t g)) ?_ ?_ ?_ ?_⟩
  · exact fun u hu => hs ⟨u,hu⟩
  · exact fun u v hu hv he => hb ⟨u,hu⟩ ⟨v,hv⟩ (Primary.agree u v he)
  · exact fun u hu ht => h0 ⟨u,hu⟩ (Primary.trivial u ht)
  · intro u
    by_cases hz : fourier f u = 0
    · have mat := ((eq.shift_right t).mono (by decide : 4 ≤ 8)).matches4
      have hv := not_ne_iff.mp (mt (mat.support u).mpr (not_not.mpr hz))
      rw [hz,mul_zero,hv]
    · rw [ratio,div_mul_cancel₀ _ hz]

/-- Oriented reconstruction in rank at most three, including the even case.
No generation assumption is made on the Fourier support. -/
theorem reconstruct (thin : Thin (Dual G)) (hf : Spin f) (hg : Spin g)
    (eq : EqualProducts f g 8) : ∃ t : G, shift t g = f := by
  obtain ⟨t,ht⟩ := normalize hf eq thin
  obtain ⟨s,hs⟩ := remove_signs hf (shift_spin t hg) (eq.shift_right t) thin ht
  exact ⟨s+t, by rw [← hs]; funext x; simp only [shift,add_assoc]⟩

/-- On distinct translation orbits of a common fourth-order layer, every
nontrivial subset has a varying test all of whose indicators cost at most 8. -/
theorem split_layer {α U : Type} (p : α → U → ℝ) (f : α → G → ℚ)
    (thin : Thin (Dual G)) (data : LayerData p f)
    (orbits : ∀ i j : α, ∀ t : G, shift t (f j) = f i → i = j) :
    Splitting.Splits (Splitting.polynomials p) 8 := by
  refine eight_of_separates thin data ?_
  intro i j eq
  obtain ⟨t,h⟩ := reconstruct thin (data.1 i) (data.1 j) eq
  exact orbits i j t h

end
end PairLab.Slice
