module

public import PairLab.Recenter
public import PairLab.ApproxPatch

@[expose] public section

/-!
Pass from a local count at a physical beneficiary to the cell's slot
ledger. Each paid incidence chooses its own translating period. Two slots
with the same beneficiary residue must still count separately.
-/

namespace PairLab.Incidence
open Geometry FrameWindow Template Candidate Packing Certificate MvPolynomial
open scoped Classical
noncomputable section

variable {E B I Λ W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype B] {L : Module.Basis (Fin 3) ℝ E} {a : B → Space} {i : B}
    (s : FiveSystem.Setup L a i) (p : Plan L a s.u s.t)

def Budget (q : Degree.Poly Space) (δ : ℝ) : Prop :=
  letI := s.coordinateAction
  letI := s.enumeration
  ∀ (J : Type) [Fintype J] (X : Set E) (loc : Detection.FiniteBalls X),
    Detection.Apart X p.ε → ∀ (v : J → Frame E) (z : J → Space) (x : E) (r : ℝ),
    x ∈ X → Capacity.Separated (4*p.ε) v →
    (∀ k j, v k j ∈ X) → (∀ k, p.active r (v k)) →
    (∀ k, (Detection.scene p loc (v k)).penalty < δ) →
    (∀ k, ApproxPatch.GoodView s p loc (v k)) →
    (∀ k, eval (Detection.read p loc (v k)) q ≠ 0) →
    (∀ k, z k ∈ Periodic.anchors a) →
    (∀ k, dist x (Shadow.predict s p (v k) (z k)) < p.ε) →
    Fintype.card J ≤ Periodic.retainedCount a s.direction

theorem budget (full : PairStabilizer.Full (RealData.b a))
    (D : Finset Space) (sub : D ⊆ p.Q) (anchors : Periodic.anchors a ⊆ D)
    (q : Degree.Poly Space) (used : WindowInputs.used q ⊆ D) (select : Shadow.Selects s q)
    (room : 3*Shadow.scale s D + 6*p.ε ≤ p.R) :
    ∃ δ : ℝ, 0 < δ ∧ Budget s p q δ :=
  ApproxPatch.capacity s p full D sub anchors q used select room

variable [Fintype I] [AddCommGroup Λ] (C : Cell I Λ E)
    (sch : Scheme Space Space W)

def shifted (f : running p C) (l : Λ) : Frame E :=
  fun j => u C f.val j + C.shift l

omit [Fintype B] in
theorem shifted_mem (f : running p C) (l : Λ) (j : Fin 5) : shifted s p C f l j ∈ cloud C :=
  (Recenter.mem_shift C l _).mpr ⟨f.val.2 j, rfl⟩

omit [Fintype B] in
theorem shifted_active (f : running p C) (l : Λ) :
    p.active p.params.cutoffRad (shifted s p C f l) := by
  have h := ((running_iff p C _).mp f.property).2
  refine ⟨h.1, h.2.1, ?_⟩
  unfold shifted
  rw [Recenter.gate_shift]
  exact h.2.2

omit [Fintype B] in
theorem shifted_unique {f h : running p C} {l m : Λ}
    (eq : shifted s p C f l = shifted s p C h m) : f = h ∧ l = m := by
  have move : u C f.val = fun j => u C h.val j + C.shift (m-l) := by
    funext j
    have he : u C f.val j + C.shift l = u C h.val j + C.shift m := congrFun eq j
    rw [map_sub, ← add_sub_assoc, ← he, add_sub_cancel_right]
  obtain ⟨hz, hf⟩ := Recenter.shift_unique p C move
  exact ⟨hf, (sub_eq_zero.mp hz).symm⟩

omit [Fintype B] in
theorem one_label (apart : Detection.Apart (cloud C) p.ε) (f : running p C)
    {z w : Space} (hz : z ∈ p.Q) (hw : w ∈ p.Q) {x : E}
    (h₁ : dist x (T p.basis (u C f.val) (L.equivFun.symm z)) < p.ε)
    (h₂ : dist x (T p.basis (u C f.val) (L.equivFun.symm w)) < p.ε) : z = w := by
  by_contra ne
  have lower : 4*p.ε ≤ dist (T p.basis (u C f.val) (L.equivFun.symm z))
      (T p.basis (u C f.val) (L.equivFun.symm w)) :=
    (scan_spaced p C apart f).labels ⟨z, hz⟩ ⟨w, hw⟩ (fun h => ne (congrArg Subtype.val h))
  have upper := dist_triangle_left (T p.basis (u C f.val) (L.equivFun.symm z))
    (T p.basis (u C f.val) (L.equivFun.symm w)) x
  linarith [p.positive]

variable (g : slot p C sch → I × Λ)

def paidFrame (k : I) (t : paid g k) : Frame E :=
  shifted s p C t.val.1 (-(g t.val).2)

def assigned : Prop :=
  ∀ t : slot p C sch,
    dist (C.y (g t)) (T p.basis (u C t.1.val) (L.equivFun.symm t.2.val)) < p.ε

theorem label_mem (t : slot p C sch) : t.2.val ∈ Periodic.anchors a :=
  (Finset.mem_filter.mp (slot_spec t).2).1

theorem paid_injective (give : assigned s p C sch g)
    (apart : Detection.Apart (cloud C) p.ε) (anchors : Periodic.anchors a ⊆ p.Q) (k : I) :
    Function.Injective (paidFrame s p C sch g k) := by
  rintro ⟨⟨f,z⟩, hz⟩ ⟨⟨h,w⟩, hw⟩ eq
  have he := shifted_unique s p C (f := f) (h := h)
    (l := -(g ⟨f,z⟩).2) (m := -(g ⟨h,w⟩).2) eq
  obtain ⟨rfl, periods⟩ := he
  have same : g ⟨f,z⟩ = g ⟨f,w⟩ := Prod.ext (hz.trans hw.symm) (neg_injective periods)
  have h₁ := give ⟨f,z⟩
  rw [same] at h₁
  have hzw := one_label s p C apart f (anchors (label_mem s p C sch ⟨f,z⟩))
    (anchors (label_mem s p C sch ⟨f,w⟩)) h₁ (give ⟨f,w⟩)
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext hzw)))

theorem paid_separated (give : assigned s p C sch g)
    (apart : Detection.Apart (cloud C) p.ε) (anchors : Periodic.anchors a ⊆ p.Q) (k : I) :
    Capacity.Separated (4*p.ε) (paidFrame s p C sch g k) := by
  intro l m ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ((paid_injective s p C sch g give apart anchors k).ne ne)
  have bound := apart _ (shifted_mem s p C l.val.1 (-(g l.val).2) j) _
    (shifted_mem s p C m.val.1 (-(g m.val).2) j) hj
  exact bound.trans (dist_le_pi_dist (paidFrame s p C sch g k l) (paidFrame s p C sch g k m) j)

theorem serves (give : assigned s p C sch g) (k : I) (l : paid g k) :
    dist (C.y (k,0)) (Shadow.predict s p (paidFrame s p C sch g k l) l.val.2.val) < p.ε := by
  have at_origin : C.y (k,0) = C.y (g l.val) + C.shift (-(g l.val).2) := by
    simp [Cell.y, l.property, add_assoc]
  unfold Shadow.predict paidFrame shifted
  rw [Recenter.predict_shift, at_origin, dist_add_right]
  exact give l.val

/-- Recenter a complete fiber of paid incidences at the representative
of its beneficiary. The candidate intersections of the different outer
balls are never assumed to be the same finite sets. -/
theorem test_count [DecidableEq I] (q : Degree.Poly Space) {δ : ℝ}
    (cap : Budget s p q δ) (limit : sch.ε ≤ δ)
    (apart : Detection.Apart (cloud C) p.ε) (anchors : Periodic.anchors a ⊆ p.Q) :
    letI := s.coordinateAction
    letI := s.enumeration
    sch.g = Periodic.retainedCount a s.direction →
    (∀ f : running p C, passes p C sch f →
      LocalModel.View s.group RealData.q (RealData.b a) a p.Q (measure p C f) ∧
      eval (measure p C f) q ≠ 0) →
    Candidate.TestCount p C sch := by
  let _ := s.coordinateAction
  let _ := s.enumeration
  intro count apt g give k
  have cert (l : paid g k) := apt l.val.1 (slot_spec l.val).1
  have rebase (l : paid g k) :
      Detection.read p (finite C) (paidFrame s p C sch g k l) = measure p C l.val.1 ∧
      (Detection.scene p (finite C) (paidFrame s p C sch g k l)).penalty =
        (scan p C l.val.1).penalty :=
    Recenter.transport p C (-(g l.val).2) (u C l.val.1.val)
  rw [count]
  refine cap (paid g k) (cloud C) (finite C) apart (paidFrame s p C sch g k)
    (fun l => l.val.2.val) (C.y (k,0)) p.params.cutoffRad
    ⟨(k,0), rfl⟩ (paid_separated s p C sch g give apart anchors k)
    (fun l => shifted_mem s p C _ _) (fun l => shifted_active s p C _ _) ?_ ?_ ?_
    (fun l => label_mem s p C sch l.val) (serves s p C sch g give k)
  · intro l
    rw [(rebase l).2]
    exact (slot_spec l.val).1.1.trans_le limit
  · intro l
    change LocalModel.View s.group RealData.q (RealData.b a) a p.Q
      (Detection.read p (finite C) (paidFrame s p C sch g k l))
    rw [(rebase l).1]
    exact (cert l).1
  · intro l
    rw [(rebase l).1]
    exact (cert l).2

end
end PairLab.Incidence
