module

public import PairLab.SmoothAssembly
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Torsion

@[expose] public section

/-! Periodization of finite-table Möbius kernels on a disjoint union
of free translation orbits. Distinct images of the same cell site retain
distinct labels. A support is counted once, regardless of its number of
possible roots. -/

namespace PairLab.Periodize
open SmoothAssembly
open scoped Classical
noncomputable section

abbrev Site (I Λ : Type) := I × Λ
abbrev Support (I Λ : Type) := Finset (Site I Λ)
abbrev Law (I Λ : Type) := Site I Λ → Support I Λ → ℝ

variable {I Λ : Type} [AddCommGroup Λ]
local instance (priority := high) : DecidableEq (Site I Λ) :=
  fun x y => Classical.propDecidable (x = y)

def shift (t : Λ) : Site I Λ ≃ Site I Λ :=
  (Equiv.refl I).prodCongr (Equiv.addRight t)

def translate (t : Λ) (S : Support I Λ) : Support I Λ := S.map (shift t).toEmbedding

theorem shift_apply (t : Λ) (x : Site I Λ) : shift t x = (x.1, x.2 + t) := rfl

theorem mem_translate (t : Λ) (S : Support I Λ) (x : Site I Λ) :
    shift t x ∈ translate t S ↔ x ∈ S := by
  simp [translate]

@[simp] theorem translate_zero (S : Support I Λ) : translate 0 S = S := by
  ext x
  simpa [shift_apply] using mem_translate 0 S x

theorem translate_add (s t : Λ) (S : Support I Λ) :
    translate t (translate s S) = translate (s + t) S := by
  unfold translate
  rw [Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun x => by simp [shift_apply, add_assoc]

/-- The sum of second coordinates changes by card(S) times the shift.
In particular a finite nonempty support has trivial translation stabilizer. -/
theorem free [IsAddTorsionFree Λ] {S : Support I Λ} (hne : S.Nonempty) {t : Λ}
    (eq : translate t S = S) : t = 0 := by
  have h := congrArg (fun U : Support I Λ => ∑ x ∈ U, x.2) eq
  simp only [translate, Finset.sum_map, Equiv.coe_toEmbedding, shift_apply, Finset.sum_add_distrib,
    Finset.sum_const] at h
  exact (nsmul_eq_zero_iff_right (Finset.card_pos.mpr hne).ne').mp
    (add_left_cancel (h.trans (add_zero _).symm))

theorem shift_unique [IsAddTorsionFree Λ] {S : Support I Λ} (hne : S.Nonempty) {s t : Λ}
    (eq : translate s S = translate t S) : s = t := by
  have h := congrArg (translate (-t)) eq
  rw [translate_add, translate_add, add_neg_cancel, translate_zero] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact free hne h)

def Related (S T : Support I Λ) : Prop := ∃ t : Λ, translate t S = T

def orbitRel (I Λ : Type) [AddCommGroup Λ] : Setoid (Support I Λ) where
  r := Related
  iseqv := by
    constructor
    · exact fun S => ⟨0, translate_zero _⟩
    · rintro S _ ⟨t, rfl⟩
      exact ⟨-t, by rw [translate_add, add_neg_cancel, translate_zero]⟩
    · rintro S _ _ ⟨t, rfl⟩ ⟨u, rfl⟩
      exact ⟨t + u, (translate_add _ _ _).symm⟩

abbrev Orbit (I Λ : Type) [AddCommGroup Λ] := Quotient (orbitRel I Λ)

def key (S : Support I Λ) : Orbit I Λ := Quotient.mk _ S

theorem key_iff {S T : Support I Λ} : key S = key T ↔ Related S T :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := orbitRel I Λ) h⟩

theorem key_out (q : Orbit I Λ) : key q.out = q := Quotient.out_eq q

def Covariant (e : Law I Λ) : Prop :=
  ∀ t z S, e (shift t z) (translate t S) = e z S

/-- Only neighborhoods at cell roots are needed. We allow N i to omit
its own root. The root is inserted separately in the support enumeration. -/
def Local (e : Law I Λ) (N : I → Support I Λ) : Prop :=
  ∀ i S, e (i, 0) S = e (i, 0) (S ∩ N i)

def rooted (e : Law I Λ) (z : Site I Λ) (S : Support I Λ) :=
  if z ∈ S then e z S else 0

def atom (e : Law I Λ) (z : Site I Λ) (S : Support I Λ) :=
  coefficient (rooted e z) S

def energy (e : Law I Λ) (S : Support I Λ) := ∑ z ∈ S, e z S

variable {e : Law I Λ} {N : I → Support I Λ}

theorem energy_shift (cov : Covariant e) (t : Λ) (S : Support I Λ) :
    energy e (translate t S) = energy e S := by
  rw [energy, translate, Finset.sum_map, energy]
  exact Finset.sum_congr rfl fun z _ => cov t z S

theorem atom_shift (cov : Covariant e) (t : Λ) (z : Site I Λ) (S : Support I Λ) :
    atom e (shift t z) (translate t S) = atom e z S := by
  unfold atom translate
  rw [← coefficient_map]
  apply coefficient_congr
  intro T _
  change rooted e (shift t z) (translate t T) = rooted e z T
  simp only [rooted, mem_translate, cov t z T]

theorem coefficient_shift (cov : Covariant e) (t : Λ) (S : Support I Λ) :
    coefficient (energy e) (translate t S) = coefficient (energy e) S := by
  rw [translate, ← coefficient_map]
  exact coefficient_congr fun T _ => energy_shift cov t T

theorem coefficient_eq (cov : Covariant e) {S T : Support I Λ} (h : key S = key T) :
    coefficient (energy e) S = coefficient (energy e) T := by
  obtain ⟨t, rfl⟩ := key_iff.mp h
  exact (coefficient_shift cov t S).symm

omit [AddCommGroup Λ] in
theorem decompose (e : Law I Λ) (S : Support I Λ) :
    coefficient (energy e) S = ∑ z ∈ S, atom e z S := by
  have expand (T : Support I Λ) (sub : T ⊆ S) :
      energy e T = ∑ z ∈ S, rooted e z T := by
    rw [← Finset.sum_subset sub (f := fun z => rooted e z T)
      (by intro z _ hz; exact ite_eq_right hz)]
    exact Finset.sum_congr rfl fun z hz => (ite_eq_left hz).symm
  simp only [atom, coefficient]
  rw [Finset.sum_comm (s := S) (t := S.powerset)]
  apply Finset.sum_congr rfl
  intro T hT
  rw [expand T (Finset.mem_powerset.mp hT), Finset.mul_sum]

omit [AddCommGroup Λ] in
theorem atom_root {z : Site I Λ} {S : Support I Λ} (h : atom e z S ≠ 0) : z ∈ S := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro T ht
  have miss : z ∉ T := fun hz => hn (Finset.mem_powerset.mp ht hz)
  rw [rooted, ite_eq_right miss, mul_zero]

def window (N : I → Support I Λ) (i : I) := insert (i, (0 : Λ)) (N i)

theorem atom_local (loc : Local e N) {i : I} {S : Support I Λ}
    (h : atom e (i,0) S ≠ 0) : S ⊆ window N i := by
  intro z hz
  by_contra outside
  obtain ⟨ne, miss⟩ := not_or.mp (mt Finset.mem_insert.mpr outside)
  apply h
  rw [atom, ← Finset.insert_erase hz, coefficient_insert _ (Finset.notMem_erase _ _)]
  apply Finset.sum_eq_zero
  intro T _
  have eq : insert z T ∩ N i = T ∩ N i := by
    ext y
    by_cases hy : y = z <;> simp [hy, miss]
  have root : rooted e (i,0) (insert z T) = rooted e (i,0) T := by
    unfold rooted
    have same : (i, (0 : Λ)) ∈ insert z T ↔ (i, (0 : Λ)) ∈ T := by simp [Ne.symm ne]
    rw [loc i (insert z T), loc i T, eq]
    simp only [same]
  dsimp only
  rw [root, sub_self, mul_zero]

theorem anchored (loc : Local e N) (i : I) :
    (∑ S ∈ (window N i).powerset, atom e (i,0) S) = e (i,0) (N i) := by
  unfold atom
  have mem : (i, (0 : Λ)) ∈ window N i := Finset.mem_insert_self _ _
  have cut : window N i ∩ N i = N i := Finset.inter_eq_right.mpr (Finset.subset_insert _ _)
  rw [recover, rooted, ite_eq_left mem, loc i, cut]

/-! A root on a representative determines exactly one placement with
that root in the cell. The root and the support are moved together. -/

abbrev Marked (I Λ : Type) [AddCommGroup Λ] := Σ _ : Orbit I Λ, Site I Λ
abbrev Anchored (I Λ : Type) := Σ _ : I, Support I Λ

def align (p : Marked I Λ) : Anchored I Λ :=
  ⟨p.2.1, translate (-p.2.2) p.1.out⟩

theorem align_key (p : Marked I Λ) : key (align p).2 = p.1 := by
  have he : key p.1.out = key (align p).2 := key_iff.mpr ⟨-p.2.2, rfl⟩
  exact he.symm.trans (key_out _)

theorem align_weight (cov : Covariant e) (p : Marked I Λ) :
    atom e p.2 p.1.out = atom e ((align p).1,0) (align p).2 := by
  simpa only [shift_apply, add_neg_cancel, align] using
    (atom_shift cov (-p.2.2) p.2 p.1.out).symm

theorem align_inj [IsAddTorsionFree Λ] (p q : Marked I Λ) (hp : p.2 ∈ p.1.out)
    (he : align p = align q) : p = q := by
  have hk := (align_key p).symm.trans ((congrArg (fun y => key y.2) he).trans (align_key q))
  obtain ⟨a, i, s⟩ := p
  obtain ⟨b, j, t⟩ := q
  change a = b at hk
  subst b
  have ij : i = j := congrArg Sigma.fst he
  have ht : translate (-s) a.out = translate (-t) a.out := congrArg (fun z => z.2) he
  have st := neg_injective (shift_unique ⟨(i,s), hp⟩ ht)
  rw [ij, st]

theorem align_preimage (i : I) (T : Support I Λ) (hi : (i,0) ∈ T) :
    ∃ p : Marked I Λ, p.1 = key T ∧ p.2 ∈ p.1.out ∧ align p = ⟨i,T⟩ := by
  obtain ⟨s, hs⟩ := key_iff.mp (key_out (key T)).symm
  refine ⟨⟨key T, (i,s)⟩, rfl, ?_, ?_⟩
  · change (i,s) ∈ (key T).out
    rw [← hs]
    simpa only [shift_apply, zero_add] using (mem_translate s T (i,0)).mpr hi
  · change Sigma.mk i (translate (-s) (key T).out) = (⟨i,T⟩ : Anchored I Λ)
    rw [← hs, translate_add, add_neg_cancel, translate_zero]

variable [Fintype I]

def candidates (N : I → Support I Λ) : Finset (Support I Λ) :=
  Finset.univ.biUnion fun i => (window N i).powerset.filter fun T => (i,0) ∈ T

theorem mem_candidates {T : Support I Λ} :
    T ∈ candidates N ↔ ∃ i, T ⊆ window N i ∧ (i,0) ∈ T := by
  simp [candidates, Finset.mem_biUnion]

def classes (N : I → Support I Λ) : Finset (Orbit I Λ) :=
  (candidates N).image key

theorem atom_class (loc : Local e N) {i : I} {T : Support I Λ}
    (nz : atom e (i,0) T ≠ 0) : key T ∈ classes N :=
  Finset.mem_image_of_mem _ (mem_candidates.mpr ⟨i, atom_local loc nz, atom_root nz⟩)

theorem all_nonzero (cov : Covariant e) (loc : Local e N) {T : Support I Λ}
    (nz : coefficient (energy e) T ≠ 0) : key T ∈ classes N := by
  rw [decompose] at nz
  obtain ⟨z, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have ha : atom e (z.1,0) (translate (-z.2) T) ≠ 0 := by
    simpa only [shift_apply, add_neg_cancel] using (atom_shift cov (-z.2) z T).trans_ne h
  have eq : key T = key (translate (-z.2) T) := key_iff.mpr ⟨_, rfl⟩
  rw [eq]
  exact atom_class loc ha

def unordered (e : Law I Λ) (N : I → Support I Λ) :=
  ∑ q ∈ classes N, coefficient (energy e) q.out

def cell (e : Law I Λ) (N : I → Support I Λ) :=
  ∑ i, e (i,0) (N i)

variable [IsAddTorsionFree Λ]

/-- Double-count the nonzero incidences. In particular, opposite rooted
contributions are allowed to cancel on one unordered support. -/
theorem periodize (cov : Covariant e) (loc : Local e N) :
    unordered e N = cell e N := by
  have left : unordered e N =
      ∑ p ∈ (classes N).sigma (fun q => q.out), atom e p.2 p.1.out := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun q _ => decompose e q.out
  have right : cell e N =
      ∑ p ∈ Finset.univ.sigma (fun i => (window N i).powerset), atom e (p.1,0) p.2 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (anchored loc i).symm
  rw [left, right]
  refine Finset.sum_bij_ne_zero (fun p _ _ => align p) ?_ ?_ ?_ (fun p _ _ => align_weight cov p)
  · intro p _ h
    have nz := (align_weight cov p).symm.trans_ne h
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (atom_local loc nz)⟩
  · intro p hp _ q _ _ he
    exact align_inj p q (Finset.mem_sigma.mp hp).2 he
  · rintro ⟨i,T⟩ _ hn
    obtain ⟨p, hp, mem, eq⟩ := align_preimage i T (atom_root hn)
    refine ⟨p, Finset.mem_sigma.mpr ⟨hp.symm ▸ atom_class loc hn, mem⟩, ?_, eq⟩
    rw [align_weight cov p, eq]
    exact hn

/-- A finite list of orbit representatives may include additional
zero terms, but no orbit twice. Only nonzero coefficients need coverage. -/
def Representatives (f : Support I Λ → ℝ) (R : Finset (Support I Λ)) : Prop :=
  Set.InjOn key (R : Set (Support I Λ)) ∧
  ∀ S, coefficient f S ≠ 0 → ∃ T ∈ R, Related S T

omit [IsAddTorsionFree Λ] in
theorem choose_representatives (cov : Covariant e) (loc : Local e N) :
    ∃ R ⊆ candidates N, Representatives (energy e) R ∧
      ∀ T ∈ R, T.Nonempty ∧ coefficient (energy e) T ≠ 0 := by
  have avail (q : Orbit I Λ) (h : q ∈ classes N) : ∃ T ∈ candidates N, key T = q :=
    Finset.mem_image.mp h
  choose! pick hp eq using avail
  let R := ((classes N).image pick).filter fun T => coefficient (energy e) T ≠ 0
  have sub : R ⊆ candidates N := by
    intro T ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    exact hp q hq
  refine ⟨R, sub, ⟨?_, ?_⟩, ?_⟩
  · intro T ht U hu he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
    exact congrArg pick ((eq q hq).symm.trans (he.trans (eq r hr)))
  · intro S hs
    have h := all_nonzero cov loc hs
    have keyeq := eq _ h
    exact ⟨pick (key S), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h,
      (coefficient_eq cov keyeq).trans_ne hs⟩, key_iff.mp keyeq.symm⟩
  · intro T ht
    obtain ⟨i, _, hi⟩ := mem_candidates.mp (sub ht)
    exact ⟨⟨_, hi⟩, (Finset.mem_filter.mp ht).2⟩

/-- Sum over any valid representatives. This comparison is made after
summing all root contributions, so zero unordered coefficients may be omitted. -/
theorem sum_representatives (cov : Covariant e) (loc : Local e N)
    {R : Finset (Support I Λ)} (rep : Representatives (energy e) R) :
    (∑ T ∈ R, coefficient (energy e) T) = ∑ i, e (i,0) (N i) := by
  change _ = cell e N
  rw [← periodize cov loc, unordered]
  refine Finset.sum_bij_ne_zero (fun T _ _ => key T) (fun _ _ h => all_nonzero cov loc h)
    (fun _ ha _ _ hb _ he => rep.1 ha hb he) ?_ ?_
  · intro q _ h
    obtain ⟨T, ht, rel⟩ := rep.2 _ h
    have he := key_iff.mpr rel
    exact ⟨T, ht, (coefficient_eq cov he.symm).trans_ne h, he.symm.trans (key_out _)⟩
  · exact fun T _ _ => coefficient_eq cov (key_out _).symm

/-- External energy notation and a general finite candidate system.
There is no assumption that each incidence has nonzero weight. -/
theorem unordered_sum {f : Support I Λ → ℝ} (decomp : ∀ S, f S = ∑ z ∈ S, e z S)
    (cov : Covariant e) (loc : Local e N)
    {R : Finset (Support I Λ)} (rep : Representatives f R) :
    (∑ T ∈ R, coefficient f T) = ∑ i, e (i,0) (N i) := by
  have eq : f = energy e := funext decomp
  rw [eq] at rep ⊢
  exact sum_representatives cov loc rep

section Kernels
variable {E : Type*} (F : Family E) (x : Site I Λ → E)

def interaction (T : Support I Λ) : ℝ :=
  F.arity T.card (fun i => x (T.equivFin.symm i).val)

omit [Fintype I] [AddCommGroup Λ] [IsAddTorsionFree Λ] in
theorem interaction_eq (T : Support I Λ) :
    interaction F x T = coefficient (F.restrict x) T :=
  F.arity_on x T T.equivFin.symm

omit [Fintype I] [IsAddTorsionFree Λ] in
theorem interaction_shift (decomp : ∀ S, F.restrict x S = ∑ z ∈ S, e z S)
    (cov : Covariant e) (t : Λ) (T : Support I Λ) :
    interaction F x (translate t T) = interaction F x T := by
  have eq : F.restrict x = energy e := funext decomp
  rw [interaction_eq, interaction_eq, eq]
  exact coefficient_shift cov t T

theorem sum_interactions (decomp : ∀ S, F.restrict x S = ∑ z ∈ S, e z S)
    (cov : Covariant e) (loc : Local e N)
    {R : Finset (Support I Λ)} (rep : Representatives (F.restrict x) R) :
    (∑ T ∈ R, interaction F x T) = ∑ i, e (i,0) (N i) := by
  simp only [interaction_eq]
  exact unordered_sum decomp cov loc rep

/-- Every nonzero support of the uniformly assembled kernel occurs
exactly once in the finite representative set. The ambient crystal may
have infinitely many labels, including many images of one cell particle. -/
theorem kernel_periodization (order : F.HasOrder)
    (decomp : ∀ S, F.restrict x S = ∑ z ∈ S, e z S)
    (cov : Covariant e) (loc : Local e N) :
    ∃ R ⊆ candidates N,
      (∀ T ∈ R, 2 ≤ T.card ∧ T.card ≤ 105 ∧ interaction F x T ≠ 0) ∧
      (∀ S, interaction F x S ≠ 0 → ∃! T, T ∈ R ∧ Related S T) ∧
      (∑ T ∈ R, interaction F x T) = ∑ i, e (i,0) (N i) := by
  have eq : F.restrict x = energy e := funext decomp
  obtain ⟨R, sub, rep, nz⟩ := choose_representatives cov loc
  rw [← eq] at rep nz
  refine ⟨R, sub, ?_, ?_, sum_interactions F x decomp cov loc rep⟩
  · intro T ht
    have ne := (nz T ht).2
    have bounds : 2 ≤ T.card ∧ T.card ≤ 105 := by
      by_contra bad
      apply ne
      rw [F.local_coefficient]
      exact F.outside_order _ (order _ _) (by simpa using bad)
    exact ⟨bounds.1, bounds.2, (interaction_eq F x T).trans_ne ne⟩
  · intro S hn
    rw [interaction_eq] at hn
    obtain ⟨T, ht, hT⟩ := rep.2 S hn
    refine ⟨T, ⟨ht, hT⟩, ?_⟩
    rintro U ⟨hu, hU⟩
    exact rep.1 hu ht ((key_iff.mpr hU).symm.trans (key_iff.mpr hT))

end Kernels

end
end PairLab.Periodize
