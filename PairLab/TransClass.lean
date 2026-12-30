module

public import PairLab.Translations
public import PairLab.Compression

@[expose] public section

/-!
Translation classes of finite subsets. A map of the ambient list preserving
and reflecting all four-point difference equalities transports the translation
classes in both directions. It need not respect any additional group action.
-/
namespace PairLab.TransClass
open Spectrum Slice
open scoped Classical
noncomputable section

variable {W U G : Type} [AddCommGroup U] [AddCommGroup G]
  {ι : W → U} {c : W → G} {S T : Finset W}

/-- The orbit of the actual point set, including the empty orbit's
single representative when S is empty. -/
def Rep (ι : W → U) (S : Finset W) : Set (Finset U) :=
  {A | ∃ t : U, ∀ p : U, p ∈ S.image ι ↔ p + t ∈ A}

abbrev key (ι : W → U) (S : Finset W) := Rep ι S

theorem key_iff (ι : W → U) (S T : Finset W) :
    key ι S = key ι T ↔ ∃ t : U, ∀ p, p ∈ S.image ι ↔ p + t ∈ T.image ι := by
  constructor
  · intro h
    have hm : T.image ι ∈ key ι T := ⟨0, fun p => by rw [add_zero]⟩
    rw [← h] at hm
    exact hm
  · rintro ⟨t, ht⟩
    ext A
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨-t + v, fun p => ?_⟩
      simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using
        (ht (p - t)).symm.trans (hv (p - t))
    · rintro ⟨v, hv⟩
      refine ⟨t + v, fun p => ?_⟩
      rw [← add_assoc]
      exact (ht p).trans (hv (p + t))

def Faithful (ι : W → U) (c : W → G) : Prop :=
  ∀ w x y z, c w - c x = c y - c z ↔ ι w - ι x = ι y - ι z

theorem injective (hi : Function.Injective ι) (h : Faithful ι c) : Function.Injective c := by
  intro w x he
  have hd := (h w x x x).mp (by rw [he])
  rw [sub_self] at hd
  exact hi (sub_eq_zero.mp hd)

theorem Faithful.symm (h : Faithful ι c) : Faithful c ι := fun w x y z => (h w x y z).symm

/-- Once a matched pair has been chosen, the target shift is the difference
of their images. The empty case needs no matched pair. -/
theorem transport (pres : ∀ w x y z, ι w - ι x = ι y - ι z → c w - c x = c y - c z)
    (h : key ι S = key ι T) : key c S = key c T := by
  obtain ⟨t, ht⟩ := (key_iff ι S T).mp h
  rcases S.eq_empty_or_nonempty with hS | ⟨s, hs⟩
  · have hT : T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      have hm := (ht (ι w - t)).mpr (by
        rw [sub_add_cancel]
        exact Finset.mem_image_of_mem _ hw)
      simp [hS] at hm
    rw [hS, hT]
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ((ht _).mp (Finset.mem_image_of_mem ι hs))
  have match_pair (a b : W) (he : ι b = ι a + t) : c b = c a + (c r - c s) := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact pres b a r s (by rw [he, hr, add_sub_cancel_left, add_sub_cancel_left])
  apply (key_iff c S T).mpr
  refine ⟨c r - c s, ?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ((ht _).mp (Finset.mem_image_of_mem ι ha))
    exact Finset.mem_image.mpr ⟨b, hb, match_pair a b he⟩
  · intro hp
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hp
    have hm := (ht (ι b - t)).mpr (by
      rw [sub_add_cancel]
      exact Finset.mem_image_of_mem _ hb)
    obtain ⟨a, ha, hia⟩ := Finset.mem_image.mp hm
    have hpair := match_pair a b (by rw [hia, sub_add_cancel])
    exact Finset.mem_image.mpr ⟨a, ha, add_right_cancel (hpair.symm.trans he)⟩

theorem key_iff_compressed (h : Faithful ι c) (S T : Finset W) :
    key ι S = key ι T ↔ key c S = key c T :=
  ⟨transport (fun w x y z => (h w x y z).mpr), transport (fun w x y z => (h w x y z).mp)⟩

def spin (c : W → G) (S : Finset W) (t : G) : ℚ :=
  2 * (if t ∈ S.image c then 1 else 0) - 1

omit [AddCommGroup G] in
theorem spin_ok (c : W → G) (S : Finset W) : Spin (spin c S) := by
  intro t
  unfold spin
  split <;> norm_num

omit [AddCommGroup G] in
theorem spin_one (c : W → G) (S : Finset W) (t : G) :
    spin c S t = 1 ↔ t ∈ S.image c := by
  by_cases h : t ∈ S.image c <;> norm_num [spin, h]

theorem spin_shift (c : W → G) (S T : Finset W) (t : G) :
    spin c S = Slice.shift t (spin c T) ↔
      ∀ p, p ∈ S.image c ↔ p + t ∈ T.image c := by
  constructor
  · intro h p
    rw [← spin_one, ← spin_one, h]
    rfl
  · intro h
    funext p
    simp only [spin, Slice.shift, h p]

theorem key_iff_shift (h : Faithful ι c) (S T : Finset W) :
    key ι S = key ι T ↔ ∃ t, spin c S = Slice.shift t (spin c T) := by
  rw [key_iff_compressed h, key_iff]
  exact exists_congr fun t => (spin_shift c S T t).symm

theorem key_iff_shift_left (h : Faithful ι c) (S T : Finset W) :
    key ι S = key ι T ↔ ∃ t, Slice.shift t (spin c S) = spin c T := by
  rw [eq_comm, key_iff_shift h]
  exact exists_congr fun _ => eq_comm

/-- A symmetry acting on the list descends to orbit keys as soon as it
preserves equal differences. No action on the compressed group is needed. -/
theorem key_image {H : Type} [SMul H W] (h : H)
    (pres : ∀ w x y z, ι w - ι x = ι y - ι z →
      ι (h • w) - ι (h • x) = ι (h • y) - ι (h • z))
    (eq : key ι S = key ι T) :
    key ι (S.image (h • ·)) = key ι (T.image (h • ·)) := by
  rw [key_iff, Finset.image_image, Finset.image_image]
  exact (key_iff (ι ∘ (h • ·)) S T).mp (transport pres eq)

/-- One common finite cube works for all subsets of a fixed real torus
list. In particular neither a translation nor the subsets have to be
chosen before compression. -/
theorem torus (D : Finset Compression.Torus) :
    ∃ (N : ℕ) (_ : 0 < N) (c : D → Fin 3 → ZMod N),
      Faithful Subtype.val c ∧ Function.Injective c ∧
      ∀ S T : Finset D, key Subtype.val S = key Subtype.val T ↔
        ∃ t, spin c S = Slice.shift t (spin c T) := by
  obtain ⟨N, hN, c, hc⟩ := Compression.compress_table D
  exact ⟨N, hN, c, hc, injective Subtype.val_injective hc,
    key_iff_shift (ι := Subtype.val) hc⟩

end
end PairLab.TransClass
