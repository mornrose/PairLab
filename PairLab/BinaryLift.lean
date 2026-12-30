module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Short binary lifts for the phase constraints. Each constraint is
already balanced in the odd part. Only the two-primary coordinates are
modified. Odd multipliers are attached to occurrences, not to labels. -/

namespace PairLab.BinaryLift
open scoped Classical
noncomputable section

abbrev Bit := ZMod 2
variable {P V S J : Type} [AddCommGroup P] [AddCommGroup V] [Module Bit V]

def total {X Y : Type} [AddCommMonoid Y] (f : X → Y) (l : List X) := (l.map f).sum

@[simp] theorem total_nil {X Y : Type} [AddCommMonoid Y] (f : X → Y) :
    total f [] = 0 := rfl

@[simp] theorem total_cons {X Y : Type} [AddCommMonoid Y] (f : X → Y) (x : X) (l : List X) :
    total f (x :: l) = f x + total f l := by simp [total]

@[simp] theorem total_append {X Y : Type} [AddCommMonoid Y] (f : X → Y) (l m : List X) :
    total f (l ++ m) = total f l + total f m := by simp [total]

theorem total_flatMap {Y : Type} [AddCommMonoid Y] (f : S → Y) (blocks : J → List S)
    (l : List J) : total f (l.flatMap blocks) = total (fun j => total f (blocks j)) l := by
  induction l <;> simp_all

def space {Y : Type} [AddCommGroup Y] (K : Type) [Ring K] [Module K Y]
    (f : S → Y) (l : List S) : Submodule K Y :=
  Submodule.span K (f '' {s | s ∈ l})

theorem space_cons {Y : Type} [AddCommGroup Y] (K : Type) [Ring K] [Module K Y]
    (f : S → Y) (s : S) (l : List S) :
    space K f (s :: l) = Submodule.span K (insert (f s) (f '' {x | x ∈ l})) := by
  unfold space
  rw [← Set.image_insert_eq]
  congr 2
  ext
  simp

theorem mem_space {Y : Type} [AddCommGroup Y] (K : Type) [Ring K] [Module K Y]
    (f : S → Y) {s : S} {l : List S} (hs : s ∈ l) : f s ∈ space K f l :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem total_mem_sub (f : S → V) (l : List S) (H : Submodule Bit V)
    (h : ∀ s ∈ l, f s ∈ H) : total f l ∈ H := by
  induction l with
  | nil => exact H.zero_mem
  | cons s l ih =>
    rw [total_cons]
    exact H.add_mem (h s (List.mem_cons_self ..))
      (ih fun t ht => h t (List.mem_cons_of_mem s ht))

theorem total_mem (f : S → V) (l : List S) : total f l ∈ space Bit f l :=
  total_mem_sub _ _ _ (fun _ hs => mem_space _ _ hs)

private theorem bit_cases : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

/-- An element in the span has a word no longer than the spanning list. -/
private theorem shorter (f : J → V) (l : List J) (x : V) (hx : x ∈ space Bit f l) :
    ∃ m : List J, m.length ≤ l.length ∧ total f m = x := by
  induction l generalizing x with
  | nil =>
    have e : x = 0 := by simpa [space] using hx
    exact ⟨[], le_rfl, e.symm⟩
  | cons j l ih =>
    rw [space_cons, Submodule.mem_span_insert] at hx
    obtain ⟨a, y, hy, rfl⟩ := hx
    obtain ⟨m, hm, em⟩ := ih y hy
    rcases bit_cases a with rfl | rfl
    · exact ⟨m, hm.trans (Nat.le_succ _), by simp [em]⟩
    · exact ⟨j :: m, Nat.succ_le_succ hm, by simp [em]⟩

private theorem double_card [Finite V] (H K : Submodule Bit V)
    (le : H ≤ K) (v : V) (out : v ∉ H) (mem : v ∈ K) :
    2 * Nat.card H ≤ Nat.card K := by
  let f : Bool × H → K := fun a => if a.1 then ⟨v + a.2.val, K.add_mem mem (le a.2.property)⟩
    else ⟨a.2.val, le a.2.property⟩
  have sep (x y : H) : x.val ≠ v + y.val := by
    intro h
    exact out (eq_sub_of_add_eq h.symm ▸ H.sub_mem x.property y.property)
  have inj : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have e := congrArg Subtype.val h
    cases a <;> cases b <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] at e
    · exact Prod.ext rfl (Subtype.ext e)
    · exact (sep x y e).elim
    · exact (sep y x e.symm).elim
    · exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by simp] using
    Nat.card_le_card_of_injective f inj

/-- Minimality is imposed in the augmented space (displacement, sign).
Every letter doubles the size of its span. -/
private theorem minimal_card [Finite V] (f : J → V) (l : List J)
    (min : ∀ m : List J, total f m = total f l → l.length ≤ m.length) :
    2 ^ l.length ≤ Nat.card (space Bit f l) := by
  induction l with
  | nil => exact Nat.card_pos
  | cons j l ih =>
    have sub : space Bit f l ≤ space Bit f (j :: l) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact mem_space _ _ (List.mem_cons_of_mem _ ha)
    have out : f j ∉ space Bit f l := by
      intro hj
      have mem : total f (j :: l) ∈ space Bit f l := by
        rw [total_cons]
        exact (space Bit f l).add_mem hj (total_mem f l)
      obtain ⟨m, hm, he⟩ := shorter f l _ mem
      have := min m he
      simp only [List.length_cons] at this
      omega
    have shorter_min (m : List J) (he : total f m = total f l) : l.length ≤ m.length :=
      Nat.le_of_succ_le_succ (min (j :: m) (by simp [he]))
    rw [List.length_cons, pow_succ']
    exact (Nat.mul_le_mul_left _ (ih shorter_min)).trans
      (double_card _ _ sub (f j) out (mem_space _ _ (List.mem_cons_self ..)))

private theorem sum_of_span (f : J → V) (x : V)
    (hx : x ∈ Submodule.span Bit (Set.range f)) : ∃ l : List J, total f l = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨[j], by simp⟩
  | zero => exact ⟨[], rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨l ++ m, by rw [total_append, hl, hm]⟩
  | smul a x _ hx =>
    rcases bit_cases a with rfl | rfl
    · exact ⟨[], by simp⟩
    · rwa [one_smul]

private theorem bad_word [Finite V] (u : J → V) (s : J → Bit)
    (bad : ¬ ∃ χ : V →+ Bit, ∀ j, χ (u j) = s j) :
    ∃ l : List J, total u l = 0 ∧ total s l = 1 ∧
      2 ^ l.length ≤ Nat.card (space Bit (fun j => (u j, s j)) l) := by
  let f := fun j => (u j, s j)
  have mem : (0, (1 : Bit)) ∈ Submodule.span Bit (Set.range f) := by
    by_contra hn
    obtain ⟨g, hg, ker⟩ := Submodule.exists_le_ker_of_notMem hn
    have one : g (0, 1) = 1 := (bit_cases _).resolve_left hg
    let χ : V →+ Bit :=
      { toFun := fun v => g (v, 0)
        map_zero' := map_zero g
        map_add' := fun a b => by simpa using map_add g (a, 0) (b, 0) }
    apply bad
    refine ⟨χ, ?_⟩
    intro j
    have e : g (u j, s j) = 0 := ker (Submodule.subset_span ⟨j, rfl⟩)
    change g (u j, 0) = s j
    rcases bit_cases (s j) with h | h
    · rw [h] at e ⊢; assumption
    · rw [h, show (u j, (1 : Bit)) = (u j, 0) + (0, 1) by simp, map_add, one] at e
      rw [h]
      exact (bit_cases _).resolve_left fun hh => by simp [hh] at e
  have ex : ∃ n : ℕ, ∃ l : List J, total f l = (0, 1) ∧ l.length = n := by
    obtain ⟨l, hl⟩ := sum_of_span f _ mem
    exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, len⟩ := Nat.find_spec ex
  have pair (m : List J) : total f m = (total u m, total s m) := by
    induction m with
    | nil => rfl
    | cons j m ih => simp only [total_cons, ih, f, Prod.mk_add_mk]
  have eq := (pair l).symm.trans hl
  refine ⟨l, congrArg Prod.fst eq, congrArg Prod.snd eq, minimal_card f l ?_⟩
  intro m hm
  rw [len]
  exact Nat.find_min' ex ⟨m, hm.trans hl, rfl⟩

def pad (opp : S → S) (extra : List S) := extra.flatMap fun s => [s, opp s]

theorem pad_length (opp : S → S) (l : List S) : (pad opp l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change (s :: opp s :: pad opp l).length = _
    simp only [List.length_cons, ih]
    omega

theorem pad_total (v : S → P) (opp : S → S) (hv : ∀ s, v (opp s) = -v s)
    (l : List S) : total v (pad opp l) = 0 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change total v (s :: opp s :: pad opp l) = _
    rw [total_cons, total_cons, ih, add_zero, hv, add_neg_cancel]

private theorem graph_le [Finite V] (v : S → V) (e : S → Bit) (blocks : J → List S)
    (l : List J) :
    Nat.card (space Bit (fun j => (total v (blocks j), total e (blocks j))) l) ≤
      2 * Nat.card (space Bit v (l.flatMap blocks)) := by
  let H := space Bit (fun j => (total v (blocks j), total e (blocks j))) l
  let K := space Bit v (l.flatMap blocks)
  have le : H ≤ K.comap (LinearMap.fst Bit V Bit) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change total v (blocks j) ∈ K
    apply total_mem_sub
    exact fun s hs => mem_space _ _ (List.mem_flatMap.mpr ⟨j, hj, hs⟩)
  let f : H → Bit × K := fun x => (x.val.2, ⟨x.val.1, le x.property⟩)
  have fi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Prod.ext (congrArg (fun p : Bit × K => p.2.val) h) (congrArg Prod.fst h))
  have bound := Nat.card_le_card_of_injective f fi
  rw [Nat.card_prod, show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]] at bound
  exact bound

private theorem count_le [Finite V] (H : Submodule Bit V) (small : Nat.card V ≤ 8)
    (m : ℕ) (h : 2 ^ m ≤ 2 * Nat.card H) : m ≤ 4 := by
  have hc := (Nat.card_le_card_of_injective (fun x : H => x.val) Subtype.val_injective).trans small
  by_contra! big
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ m by omega)
  omega

/-- Each extra pair doubles the span and leaves both totals unchanged. -/
private theorem complete [Finite V] (v : S → V) (opp : S → S) (small : Nat.card V ≤ 8)
    (gen : ∀ H : Submodule Bit V, (∀ s, v s ∈ H) → H = ⊤)
    (l : List S) (m : ℕ) (h : 2 ^ m ≤ 2 * Nat.card (space Bit v l)) :
    ∃ extra : List S, m + extra.length ≤ 4 ∧ space Bit v (l ++ pad opp extra) = ⊤ := by
  suffices aux : ∀ n m : ℕ, ∀ l : List S, m + n = 4 →
      2 ^ m ≤ 2 * Nat.card (space Bit v l) →
      ∃ extra : List S, m + extra.length ≤ 4 ∧ space Bit v (l ++ pad opp extra) = ⊤ by
    have := count_le _ small _ h
    exact aux (4 - m) m l (by omega) h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m l hn h
    by_cases hall : ∀ s, v s ∈ space Bit v l
    · exact ⟨[], by simp; omega, by simpa [pad] using gen _ hall⟩
    push Not at hall
    obtain ⟨s, hs⟩ := hall
    let l' := l ++ [s, opp s]
    have le : space Bit v l ≤ space Bit v l' := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact mem_space _ _ (List.mem_append_left _ ha)
    have grow := double_card _ _ le (v s) hs (mem_space _ _ (by simp [l']))
    have h' : 2 ^ (m+1) ≤ 2 * Nat.card (space Bit v l') := by
      rw [pow_succ]
      omega
    have := count_le _ small _ h'
    obtain ⟨extra, len, full⟩ := ih (n - 1) (by omega) (m+1) l' (by omega) h'
    refine ⟨s :: extra, by simp only [List.length_cons]; omega, ?_⟩
    simpa [l', pad, List.append_assoc] using full

private theorem length_flat (blocks : J → List S) (small : ∀ j, (blocks j).length ≤ 2)
    (l : List J) : (l.flatMap blocks).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := small j
    omega

def displacement (v : S → P) (z : S × ℤ) := z.2 • v z.1

private theorem odd_adjust (v : S → P) (l : List S) (x : P) (hx : x ∈ space ℤ v l) :
    ∃ w : List (S × ℤ), w.map Prod.fst = l ∧ (∀ z ∈ w, Odd z.2) ∧
      total (displacement v) w = total v l + (2 : ℕ) • x := by
  induction l generalizing x with
  | nil =>
    have zero : x = 0 := by simpa [space] using hx
    exact ⟨[], rfl, by simp, by simp [zero]⟩
  | cons s l ih =>
    rw [space_cons, Submodule.mem_span_insert] at hx
    obtain ⟨a, y, hy, rfl⟩ := hx
    obtain ⟨w, hw, odd, sum⟩ := ih y hy
    refine ⟨(s, 2*a+1) :: w, by simp [hw], ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨a, rfl⟩
      · exact odd z hz
    · rw [total_cons, total_cons, sum]
      simp only [displacement, add_smul, mul_smul, one_smul, two_zsmul, two_nsmul]
      abel

/-! Lift generation from the mod-two quotient without adding frequencies. -/

theorem lift_span (π : P →+ V) (ker : ∀ x, π x = 0 → ∃ z, (2 : ℕ) • z = x)
    (two : ∃ n : ℕ, ∀ x : P, (2 ^ n : ℕ) • x = 0) (v : S → P) (l : List S)
    (full : space Bit (π ∘ v) l = ⊤) : space ℤ v l = ⊤ := by
  let H := space ℤ v l
  have surj (x : P) : ∃ y ∈ H, π y = π x := by
    have covers (z : V) (hz : z ∈ space Bit (π ∘ v) l) : ∃ y ∈ H, π y = z := by
      unfold space at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨s, hs, rfl⟩ := hz
        exact ⟨v s, mem_space ℤ v hs, rfl⟩
      | zero => exact ⟨0, H.zero_mem, map_zero _⟩
      | add z w _ _ hz hw =>
        obtain ⟨a, ha, ea⟩ := hz
        obtain ⟨b, hb, eb⟩ := hw
        exact ⟨a+b, H.add_mem ha hb, by rw [map_add, ea, eb]⟩
      | smul a x _ hx =>
        rcases bit_cases a with rfl | rfl
        · exact ⟨0, H.zero_mem, by rw [map_zero, zero_smul]⟩
        · rwa [one_smul]
    exact covers _ (by rw [full]; trivial)
  obtain ⟨n, hn⟩ := two
  have descend (k : ℕ) (hk : ∀ x, (2 ^ k : ℕ) • x ∈ H) : ∀ x, x ∈ H := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      apply ih
      intro x
      obtain ⟨y, hy, he⟩ := surj x
      obtain ⟨z, hz⟩ := ker (x-y) (by rw [map_sub, he, sub_self])
      have h := hk z
      rw [pow_succ, mul_smul, hz, smul_sub] at h
      have hy' : (2 ^ k : ℕ) • y ∈ H := H.toAddSubgroup.nsmul_mem hy _
      simpa only [sub_add_cancel] using H.add_mem h hy'
  exact top_unique (fun x _ => descend n (fun y => by rw [hn]; exact H.zero_mem) x)

private theorem projected_gen (π : P →+ V) (onto : Function.Surjective π)
    (v : S → P) (gen : AddSubgroup.closure (Set.range v) = ⊤)
    (H : Submodule Bit V) (mem : ∀ s, (π ∘ v) s ∈ H) : H = ⊤ := by
  have le : AddSubgroup.closure (Set.range v) ≤ H.toAddSubgroup.comap π := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨s,rfl⟩
    exact mem s
  rw [gen] at le
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := onto x
  exact le (show p ∈ (⊤ : AddSubgroup P) from trivial)

omit [Module Bit V] in
theorem total_map (π : P →+ V) (v : S → P) (l : List S) :
    π (total v l) = total (π ∘ v) l := by
  induction l with
  | nil => exact map_zero _
  | cons s l ih => rw [total_cons, total_cons, map_add, ih]; rfl

def twice (P : Type) [AddCommGroup P] : P →+ P :=
  { toFun := fun x => (2 : ℕ) • x
    map_zero' := smul_zero _
    map_add' := fun x y => smul_add _ x y }

abbrev ModTwo (P : Type) [AddCommGroup P] := P ⧸ (twice P).range

theorem card_mod_two [Fintype P] :
    Nat.card (ModTwo P) = (Finset.univ.filter fun x : P => (2 : ℕ) • x = 0).card := by
  have eq := AddSubgroup.card_ker_mul_card_range (twice P)
  have eq' := (twice P).range.card_eq_card_quotient_mul_card_addSubgroup
  have pos : 0 < Nat.card (twice P).range := Nat.card_pos
  have aux : Nat.card (ModTwo P) = Nat.card (twice P).ker :=
    Nat.eq_of_mul_eq_mul_right pos (eq.trans eq').symm
  rw [aux, Nat.card_eq_fintype_card]
  change Fintype.card {x : P // x ∈ (twice P).ker} = _
  rw [Fintype.card_subtype]
  rfl

def Compatible (v : S → P) (e : S → Bit) (blocks : J → List S) : Prop :=
  ∃ χ : P →+ Bit, ∀ j, χ (total v (blocks j)) = total e (blocks j)

theorem short_quotient [Finite V] (π : P →+ V) (onto : Function.Surjective π)
    (ker : ∀ x, π x = 0 → ∃ z, (2 : ℕ) • z = x) (small : Nat.card V ≤ 8)
    (two : ∃ n : ℕ, ∀ x : P, (2 ^ n : ℕ) • x = 0)
    (v : S → P) (e : S → Bit) (gen : AddSubgroup.closure (Set.range v) = ⊤)
    (opp : S → S) (neg : ∀ s, v (opp s) = -v s) (even : ∀ s, e (opp s) = e s)
    (blocks : J → List S) (len : ∀ j, (blocks j).length ≤ 2)
    (bad : ¬ Compatible v e blocks) :
    ∃ (l : List J) (extra : List S) (w : List (S × ℤ)),
      w.map Prod.fst = l.flatMap blocks ++ pad opp extra ∧
      l.length + extra.length ≤ 4 ∧ w.length ≤ 8 ∧ (∀ z ∈ w, Odd z.2) ∧
      total (displacement v) w = 0 ∧ total (e ∘ Prod.fst) w = 1 := by
  let u := π ∘ v
  have fail : ¬ Compatible u e blocks := by
    rintro ⟨χ, hχ⟩
    apply bad
    exact ⟨χ.comp π, fun j => by rw [AddMonoidHom.comp_apply, total_map]; exact hχ j⟩
  obtain ⟨l, hsum, hsign, card⟩ := bad_word (fun j => total u (blocks j))
    (fun j => total e (blocks j)) fail
  obtain ⟨extra, bound, full⟩ := complete u opp small (projected_gen π onto v gen)
    (l.flatMap blocks) l.length (card.trans (graph_le u e blocks l))
  let L := l.flatMap blocks ++ pad opp extra
  have hu : π (total v L) = 0 := by
    unfold L
    rw [total_append, pad_total v opp neg, add_zero, total_map, total_flatMap]
    exact hsum
  obtain ⟨x, hx⟩ := ker _ hu
  have whole : space ℤ v L = ⊤ := lift_span π ker two v L full
  obtain ⟨w, hw, odd, zero⟩ := odd_adjust v L (-x) (by rw [whole]; trivial)
  refine ⟨l, extra, w, hw, bound, ?_, odd, ?_, ?_⟩
  · have he : w.length = (l.flatMap blocks).length + 2 * extra.length := by
      simpa [L, pad_length] using congrArg List.length hw
    have := length_flat blocks len l
    omega
  · rw [zero, smul_neg, hx, add_neg_cancel]
  · have ev (s : S) : e (opp s) = -e s := by
      rw [even]
      exact (show ∀ a : Bit, a = -a by decide) _
    rw [show total (e ∘ Prod.fst) w = total e (w.map Prod.fst) by simp [total, List.map_map],
      hw, total_append, pad_total e opp ev, add_zero, total_flatMap]
    exact hsign

/-- The concrete two-primary version. The sign sum is nonzero and the
length budget counts both occurrences of each auxiliary pair. -/
theorem short [Fintype P]
    (two : ∃ n : ℕ, ∀ x : P, (2 ^ n : ℕ) • x = 0)
    (rank : (Finset.univ.filter fun x : P => (2 : ℕ) • x = 0).card ≤ 8)
    (v : S → P) (e : S → Bit) (gen : AddSubgroup.closure (Set.range v) = ⊤)
    (opp : S → S) (neg : ∀ s, v (opp s) = -v s) (even : ∀ s, e (opp s) = e s)
    (blocks : J → List S) (len : ∀ j, (blocks j).length ≤ 2)
    (bad : ¬ Compatible v e blocks) :
    ∃ (l : List J) (extra : List S) (w : List (S × ℤ)),
      w.map Prod.fst = l.flatMap blocks ++ pad opp extra ∧
      l.length + extra.length ≤ 4 ∧ w.length ≤ 8 ∧ (∀ z ∈ w, Odd z.2) ∧
      total (displacement v) w = 0 ∧ total (e ∘ Prod.fst) w = 1 := by
  let inst : Module Bit (ModTwo P) := QuotientAddGroup.zmodModule
    (n := 2) (fun x => ⟨x, rfl⟩)
  let π := QuotientAddGroup.mk' (twice P).range
  have ker (x : P) (h : π x = 0) : ∃ z, (2 : ℕ) • z = x :=
    (QuotientAddGroup.eq_zero_iff x).mp h
  exact short_quotient π (QuotientAddGroup.mk'_surjective _) ker
    (card_mod_two.trans_le rank) two v e gen opp neg even blocks len bad

/-- Testing every short, odd-adjusted concatenation suffices for the
existence of one additive character satisfying all the constraints. -/
theorem character [Fintype P]
    (two : ∃ n : ℕ, ∀ x : P, (2 ^ n : ℕ) • x = 0)
    (rank : (Finset.univ.filter fun x : P => (2 : ℕ) • x = 0).card ≤ 8)
    (v : S → P) (e : S → Bit) (gen : AddSubgroup.closure (Set.range v) = ⊤)
    (opp : S → S) (neg : ∀ s, v (opp s) = -v s) (even : ∀ s, e (opp s) = e s)
    (blocks : J → List S) (len : ∀ j, (blocks j).length ≤ 2)
    (test : ∀ (l : List J) (extra : List S) (w : List (S × ℤ)),
      w.map Prod.fst = l.flatMap blocks ++ pad opp extra →
      l.length + extra.length ≤ 4 → w.length ≤ 8 → (∀ z ∈ w, Odd z.2) →
      total (displacement v) w = 0 → total (e ∘ Prod.fst) w = 0) :
    ∃ χ : P →+ Bit, ∀ j, χ (total v (blocks j)) = total e (blocks j) := by
  by_contra bad
  obtain ⟨l, extra, w, hw, b, hlen, odd, zero, one⟩ :=
    short two rank v e gen opp neg even blocks len bad
  exact zero_ne_one ((test l extra w hw b hlen odd zero).symm.trans one)

/-- When all residual signs are negative, the right side is
the parity of the block length, so the witness has odd length at most seven. -/
theorem short_odd [Fintype P]
    (two : ∃ n : ℕ, ∀ x : P, (2 ^ n : ℕ) • x = 0)
    (rank : (Finset.univ.filter fun x : P => (2 : ℕ) • x = 0).card ≤ 8)
    (v : S → P) (gen : AddSubgroup.closure (Set.range v) = ⊤)
    (opp : S → S) (neg : ∀ s, v (opp s) = -v s)
    (blocks : J → List S) (len : ∀ j, (blocks j).length ≤ 2)
    (bad : ¬ ∃ χ : P →+ Bit, ∀ j, χ (total v (blocks j)) = ((blocks j).length : Bit)) :
    ∃ (l : List J) (extra : List S) (w : List (S × ℤ)),
      w.map Prod.fst = l.flatMap blocks ++ pad opp extra ∧
      l.length + extra.length ≤ 4 ∧ w.length ≤ 7 ∧ Odd w.length ∧
      (∀ z ∈ w, Odd z.2) ∧ total (displacement v) w = 0 := by
  have ones {T : Type} (l : List T) : total (fun _ => (1 : Bit)) l = (l.length : Bit) := by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [total_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
  have fail : ¬ Compatible v (fun _ => 1) blocks := by
    rintro ⟨χ, hχ⟩
    exact bad ⟨χ, fun j => (hχ j).trans (ones _)⟩
  obtain ⟨l, extra, w, hw, b, hlen, odd, zero, one⟩ :=
    short two rank v _ gen opp neg (fun _ => rfl) blocks len fail
  have parity : (w.length : Bit) = 1 := (ones w).symm.trans one
  have isOdd : Odd w.length := by
    rcases Nat.even_or_odd w.length with ⟨k, hk⟩ | h
    · rw [hk, Nat.cast_add, ← two_mul, show (2 : Bit) = 0 by decide, zero_mul] at parity
      exact (zero_ne_one parity).elim
    · exact h
  exact ⟨l, extra, w, hw, b, by obtain ⟨k, hk⟩ := isOdd; omega, isOdd, odd, zero⟩

end
end PairLab.BinaryLift
