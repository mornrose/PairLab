module

public import PairLab.FiberGate
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
Simultaneous sign coordinates for a permutation representation. We retain
all sign assignments on N as a redundant index set. Any assignment that
is not a character has identically zero projection. This avoids choosing a
basis for the elementary abelian subgroup or its character group.
-/

namespace PairLab.Characters
open MvPolynomial Degree GroupLayers
open scoped Classical
noncomputable section

variable {G I U : Type*} [Group G]

def Elementary (N : Subgroup G) : Prop := ∀ n : N, n * n = 1

private theorem Elementary.inv {N : Subgroup G} (h : Elementary N) (n : N) :
    (n : G)⁻¹ = (n : G) :=
  inv_eq_of_mul_eq_one_right (congrArg Subtype.val (h n))

private theorem Elementary.comm {N : Subgroup G} (h : Elementary N) (n m : N) :
    (n : G) * m = (m : G) * n := by
  have hm := h.inv (n * m)
  rw [Subgroup.coe_mul, mul_inv_rev, h.inv, h.inv] at hm
  exact hm.symm

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

abbrev Label (N : Subgroup G) := N → Bool
abbrev Index (N : Subgroup G) (I : Type*) := Label N × I

variable [MulAction G I]

/-- Pull back a coordinate table by the inverse permutation. -/
def act (g : G) (x : I → ℝ) : I → ℝ := fun i => x (g⁻¹ • i)

theorem act_mul (g k : G) (x : I → ℝ) :
    act (g * k) x = act g (act k x) := by
  funext i
  simp only [act, mul_inv_rev, mul_smul]

theorem act_one (x : I → ℝ) : act (1 : G) x = x := by
  funext i
  simp [act]

variable {N : Subgroup G}

private def eig (n : N) (b : Bool) (x : I → ℝ) : Prop :=
  ∀ i, act (n : G) x i = sign b * x i

def piece (n : N) (b : Bool) (x : I → ℝ) : I → ℝ :=
  fun i => (x i + sign b * act (n : G) x i) / 2

private theorem piece_sum (n : N) (x : I → ℝ) :
    piece n false x + piece n true x = x := by
  funext i
  simp only [Pi.add_apply, piece, sign, Bool.false_eq_true, ite_false, ite_true]
  ring

private theorem piece_eig (h : Elementary N) (n : N) (b : Bool) (x : I → ℝ) :
    eig n b (piece n b x) := by
  intro i
  have h2 : act (n : G) (act (n : G) x) = x := by
    rw [← act_mul, ← Subgroup.coe_mul, h n, Subgroup.coe_one, act_one]
  change (act (n : G) x i + sign b * act (n : G) (act (n : G) x) i) / 2 =
    sign b * ((x i + sign b * act (n : G) x i) / 2)
  rw [h2]
  cases b <;> simp [sign] <;> ring

private theorem piece_preserves (h : Elementary N) (n : N) (b : Bool)
    {m : N} {c : Bool} {x : I → ℝ} (hx : eig m c x) : eig m c (piece n b x) := by
  intro i
  have swap : act (m : G) (act (n : G) x) = act (n : G) (act (m : G) x) := by
    rw [← act_mul, h.comm m n, act_mul]
  change (act (m : G) x i + sign b * act (m : G) (act (n : G) x) i) / 2 =
    sign c * ((x i + sign b * act (n : G) x i) / 2)
  rw [swap, hx i]
  change (sign c * x i + sign b * act (m : G) x ((n : G)⁻¹ • i)) / 2 = _
  rw [hx]
  unfold act
  ring

def project (χ : Label N) (x : I → ℝ) (l : List N) : I → ℝ :=
  l.foldr (fun n => piece n (χ n)) x

private theorem project_add (χ : Label N) (x y : I → ℝ) (l : List N) :
    project χ (x + y) l = project χ x l + project χ y l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    change piece n (χ n) (project χ (x+y) l) =
      piece n (χ n) (project χ x l) + piece n (χ n) (project χ y l)
    rw [ih]
    funext i
    simp only [piece, Pi.add_apply, act]
    ring

private theorem project_smul (χ : Label N) (x : I → ℝ) (c : ℝ) (l : List N) :
    project χ (c • x) l = c • project χ x l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    change piece n (χ n) (project χ (c • x) l) = c • piece n (χ n) (project χ x l)
    rw [ih]
    funext i
    simp only [piece, Pi.smul_apply, smul_eq_mul, act]
    ring

private theorem project_eigen {ψ : Label N} {x : I → ℝ}
    (hx : ∀ n, eig n (ψ n) x) (χ : Label N) (l : List N) :
    project χ x l = if ∀ n ∈ l, χ n = ψ n then x else 0 := by
  induction l with
  | nil => simp [project]
  | cons n l ih =>
    change piece n (χ n) (project χ x l) = _
    rw [ih]
    by_cases hl : ∀ m ∈ l, χ m = ψ m
    · rw [ite_eq_left hl]
      have iff' : (∀ m ∈ n :: l, χ m = ψ m) ↔ χ n = ψ n :=
        ⟨fun h => h n (List.mem_cons_self ..), fun h => List.forall_mem_cons.mpr ⟨h, hl⟩⟩
      simp only [iff']
      funext i
      unfold piece
      rw [hx n]
      cases χ n <;> cases ψ n <;> simp [sign]
    · have hm : ¬ ∀ m ∈ n :: l, χ m = ψ m := fun h => hl (List.forall_mem_cons.mp h).2
      rw [ite_eq_right hl, ite_eq_right hm]
      funext i
      simp [piece, act]

variable [Fintype G]

/-- Additive properties of simultaneous eigenvectors extend to all vectors.
At each step the two projections preserve all previously fixed signs. -/
private theorem eigen_induction (h : Elementary N) (T : (I → ℝ) → Prop)
    (add : ∀ x y, T x → T y → T (x+y))
    (eigen : ∀ (ψ : Label N) x, (∀ n, eig n (ψ n) x) → T x) :
    ∀ x, T x := by
  have go (l : List N) (hl : l.Nodup) :
      ∀ x (ψ : Label N), (∀ n, n ∉ l → eig n (ψ n) x) → T x := by
    induction l with
    | nil => exact fun x ψ hx => eigen ψ x (fun n => hx n (by simp))
    | cons n l ih =>
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
      intro x ψ hx
      have nextPiece (b : Bool) : T (piece n b x) := by
        apply ih hd _ (Function.update ψ n b)
        intro m hm
        by_cases eq : m = n
        · subst m
          rw [Function.update_self]
          exact piece_eig h n b x
        rw [Function.update_of_ne eq]
        exact piece_preserves h n b (hx m (by simp [eq, hm]))
      rw [← piece_sum n x]
      exact add _ _ (nextPiece false) (nextPiece true)
  intro x
  exact go _ (Finset.nodup_toList Finset.univ) x (fun _ => false) (by simp)

def encode (N : Subgroup G) (x : I → ℝ) : Index N I → ℝ :=
  fun a => project a.1 x Finset.univ.toList a.2

theorem encode_add (N : Subgroup G) (x y : I → ℝ) :
    encode N (x+y) = encode N x + encode N y :=
  funext fun a => congrFun (project_add a.1 x y _) a.2

theorem encode_smul (N : Subgroup G) (x : I → ℝ) (r : ℝ) :
    encode N (r • x) = r • encode N x :=
  funext fun a => congrFun (project_smul a.1 x r _) a.2

private theorem encode_eigen {ψ : Label N} {x : I → ℝ}
    (hx : ∀ n, eig n (ψ n) x) (χ : Label N) (i : I) :
    encode N x (χ,i) = if χ = ψ then x i else 0 := by
  change project χ x Finset.univ.toList i = _
  rw [project_eigen hx]
  simp only [Finset.mem_toList, Finset.mem_univ, forall_const, ← funext_iff]
  split <;> rfl

def decode (N : Subgroup G) (x : Index N I → ℝ) : I → ℝ := fun i => ∑ χ, x (χ,i)

theorem decode_encode (h : Elementary N) (x : I → ℝ) : decode N (encode N x) = x := by
  refine eigen_induction h (fun v : I → ℝ => decode N (encode N v) = v) ?_ ?_ x
  · intro v w hv hw
    funext i
    rw [encode_add]
    exact (Finset.sum_add_distrib).trans (congrArg₂ (· + ·) (congrFun hv i) (congrFun hw i))
  · intro ψ v hv
    funext i
    simp [decode, encode_eigen hv]

theorem encode_injective (h : Elementary N) : Function.Injective (encode (I := I) N) :=
  (show Function.LeftInverse (decode N) (encode (I := I) N) from decode_encode h).injective

def linear (N : Subgroup G) : (I → ℝ) →ₗ[ℝ] (Index N I → ℝ) where
  toFun := encode N
  map_add' := encode_add N
  map_smul' r x := encode_smul N x r

theorem encode_subgroup (h : Elementary N) (n : N) (x : I → ℝ) (χ : Label N) (i : I) :
    encode N (act (n : G) x) (χ,i) = sign (χ n) * encode N x (χ,i) := by
  refine eigen_induction h (fun v : I → ℝ =>
    encode N (act (n : G) v) (χ,i) = sign (χ n) * encode N v (χ,i)) ?_ ?_ x
  · intro v w hv hw
    have ha : act (n : G) (v+w) = act (n : G) v + act (n : G) w := rfl
    simp only [ha, encode_add, Pi.add_apply, hv, hw, mul_add]
  · intro ψ v hv
    have he : act (n : G) v = sign (ψ n) • v := funext (hv n)
    rw [he, encode_smul, Pi.smul_apply, smul_eq_mul, encode_eigen hv]
    split
    next hχ => rw [hχ]
    next => simp

/-- Nonzero blocks really are indexed by real characters. -/
theorem genuine (h : Elementary N) {x : I → ℝ} {χ : Label N} {i : I}
    (nz : encode N x (χ,i) ≠ 0) (n m : N) :
    sign (χ (n*m)) = sign (χ n) * sign (χ m) := by
  apply mul_right_cancel₀ nz
  rw [← encode_subgroup h, Subgroup.coe_mul, act_mul, encode_subgroup h,
    encode_subgroup h, mul_assoc]

/-! ## Permutations of the blocks -/

variable [N.Normal]

def pull (N : Subgroup G) [N.Normal] (g : G) : Equiv.Perm (Label N) :=
  Equiv.arrowCongr (MulAut.conjNormal g : MulAut N).toEquiv.symm (Equiv.refl Bool)

def permutation (N : Subgroup G) [N.Normal] (g : G) : Equiv.Perm (Index N I) :=
  (pull N g).prodCongr (MulAction.toPerm g⁻¹)

def transport (N : Subgroup G) [N.Normal] (g : G) :
    Equiv.Perm (Index N I → ℝ) :=
  Equiv.arrowCongr (permutation N g).symm (Equiv.refl ℝ)

omit [Fintype G] in
private theorem act_eig (g : G) {ψ : Label N} {x : I → ℝ}
    (h : ∀ n, eig n (ψ n) x) (n : N) :
    eig n ((pull N g).symm ψ n) (act g x) := by
  let m := (MulAut.conjNormal g : MulAut N).symm n
  have rel : (n : G) * g = g * (m : G) := by
    rw [show (m : G) = g⁻¹ * n * g from MulAut.conjNormal_symm_apply g n,
      ← mul_assoc, mul_inv_cancel_left]
  intro i
  rw [← act_mul, rel, act_mul]
  exact h m (g⁻¹ • i)

theorem encode_act (h : Elementary N) (g : G) (x : I → ℝ) :
    encode N (act g x) = transport N g (encode N x) := by
  refine eigen_induction h (fun v : I → ℝ =>
    encode N (act g v) = transport N g (encode N v)) ?_ ?_ x
  · intro v w hv hw
    have ha : act g (v+w) = act g v + act g w := rfl
    rw [ha, encode_add, encode_add, hv, hw]
    rfl
  · intro ψ v hv
    funext ⟨χ,i⟩
    change encode N (act g v) (χ,i) = encode N v (pull N g χ, g⁻¹ • i)
    simp only [encode_eigen (act_eig g hv), encode_eigen hv, (pull N g).eq_symm_apply, act]

omit [Fintype G] in
theorem transport_signed (g : G) (x : Index N I → ℝ) (ε : Label N → ℝ) :
    transport N g (signed Prod.fst ε x) =
      signed Prod.fst (ε ∘ pull N g) (transport N g x) := rfl

variable [Fintype I]

theorem transport_norm (g : G) (x : Index N I → ℝ) :
    norm2 (transport N g x) = norm2 x :=
  Fintype.sum_equiv (permutation N g) _ _ (fun _ => rfl)

theorem transport_block_norm (g : G) (x : Index N I → ℝ) :
    norm2 (read (block Prod.fst) (transport N g x)) = norm2 (read (block Prod.fst) x) := by
  unfold norm2
  apply Fintype.sum_equiv ((permutation N g).prodCongr (permutation N g))
  rintro ⟨i,j⟩
  have eq : (permutation N g i).1 = (permutation N g j).1 ↔ i.1 = j.1 :=
    (pull N g).injective.eq_iff
  change (read (block Prod.fst) (transport N g x) (i,j)) ^ 2 =
    (read (block Prod.fst) x (permutation N g i, permutation N g j)) ^ 2
  simp only [GroupLayers.read, block, eq]
  split
  · rw [map_mul, map_mul, eval_X, eval_X, eval_X, eval_X]
    rfl
  · simp

/-! ## The orbit and its quadratic layers -/

def orbit (G : Type*) [Group G] [Fintype G] [MulAction G I] (x : I → ℝ) :
    Finset (I → ℝ) := Finset.univ.image (fun g : G => act g x)

def encodedOrbit (N : Subgroup G) (x : I → ℝ) : Finset (Index N I → ℝ) :=
  (orbit G x).image (encode N)

omit [N.Normal] in
theorem mem_encoded {x : I → ℝ} {y : Index N I → ℝ} :
    y ∈ encodedOrbit N x ↔ ∃ g : G, encode N (act g x) = y := by
  simp only [encodedOrbit, orbit, Finset.image_image, Finset.mem_image, Finset.mem_univ,
    true_and, Function.comp_apply]

omit [N.Normal] in
theorem encoded_card (h : Elementary N) (x : I → ℝ) :
    (encodedOrbit N x).card = (orbit G x).card :=
  Finset.card_image_of_injective _ (encode_injective h)

theorem coset_cover (h : Elementary N) (hi : N.index ≤ 6) (x : I → ℝ) :
    ∃ A : Finset (Index N I → ℝ), A.card ≤ 6 ∧ ∀ y ∈ encodedOrbit N x,
      ∃ z ∈ A, ∃ ε : Label N → ℝ, (∀ χ, ε χ ^ 2 = 1) ∧ y = signed Prod.fst ε z := by
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  let rep (q : G ⧸ N) := encode N (act q.out x)
  refine ⟨Finset.univ.image rep, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← N.index_eq_card]
    exact hi
  intro y hy
  obtain ⟨g, rfl⟩ := mem_encoded.mp hy
  let q : G ⧸ N := g
  have hm : g / q.out ∈ N := QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq q).symm
  let n : N := ⟨g / q.out, hm⟩
  have he : act g x = act (n : G) (act q.out x) := by
    rw [← act_mul, show (n : G) * q.out = g from div_mul_cancel _ _]
  refine ⟨rep q, Finset.mem_image_of_mem rep (Finset.mem_univ q),
    fun χ => sign (χ n), fun _ => sign_sq _, ?_⟩
  rw [he]
  funext ⟨χ,i⟩
  exact encode_subgroup h n _ χ i

/-- The group action supplies every hypothesis of character_layers.
No freeness of the action on the table and no bound on multiplicities
of character spaces is required. -/
theorem character_layers (h : Elementary N) (hi : N.index ≤ 6)
    (hg : Fintype.card G ≤ 48) (x : I → ℝ) :
    Layers (encodedOrbit N x) (block Prod.fst) := by
  apply GroupLayers.character_layers Prod.fst _ _ (coset_cover h hi x)
  · intro y hy z hz
    obtain ⟨a, rfl⟩ := mem_encoded.mp hy
    obtain ⟨b, rfl⟩ := mem_encoded.mp hz
    let g := b * a⁻¹
    refine ⟨transport N g, ?_, ?_, transport_norm g, transport_block_norm g, ?_⟩
    · rw [← encode_act h, ← act_mul, show g * a = b from inv_mul_cancel_right b a]
    · intro v hv
      obtain ⟨c, rfl⟩ := mem_encoded.mp hv
      exact mem_encoded.mpr ⟨g*c, by rw [act_mul, encode_act h g]⟩
    · intro v ε hε
      exact ⟨ε ∘ pull N g, fun c => hε _, transport_signed g v ε⟩
  · rw [encoded_card h]
    exact Finset.card_image_le.trans ((Finset.card_univ).le.trans hg)

/-! ## A polynomial change of coordinates, with a left inverse -/

section
omit [N.Normal]

def coordinate (N : Subgroup G) (j : Index N I) : Poly I :=
  readout Finset.univ (fun i => encode N (Pi.single i 1) j)

theorem coordinate_degree (N : Subgroup G) (j : Index N I) :
    (coordinate N j).totalDegree ≤ 1 := readout_le ..

theorem coordinate_eval (N : Subgroup G) (x : I → ℝ) (j : Index N I) :
    eval x (coordinate N j) = encode N x j := by
  have hx : (∑ i, x i • (Pi.single i 1 : I → ℝ)) = x := by
    funext k
    simp [Pi.single_apply]
  have eq := congrArg (linear N) hx
  rw [map_sum] at eq
  simp only [map_smul] at eq
  have hj := congrFun eq j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  simp only [coordinate, readout, map_sum, map_mul, eval_C, eval_X]
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hj

theorem pullback (N : Subgroup G) (p : Poly (Index N I)) :
    (substReads (coordinate N) p).totalDegree ≤ p.totalDegree ∧
    ∀ x : I → ℝ, eval x (substReads (coordinate N) p) = eval (encode N x) p := by
  refine ⟨(subst_le _ _ 1 (coordinate_degree N)).trans (Nat.mul_one _).le, ?_⟩
  intro x
  simp only [eval_subst, coordinate_eval]

def projected (N : Subgroup G) (V : I → Poly U) (j : Index N I) : Poly U :=
  substReads V (coordinate N j)

theorem projected_degree (N : Subgroup G) {V : I → Poly U} {d : ℕ}
    (hV : ∀ i, (V i).totalDegree ≤ d) (j : Index N I) :
    (projected N V j).totalDegree ≤ d :=
  (subst_le _ _ _ hV).trans ((Nat.mul_le_mul_right _ (coordinate_degree N j)).trans
    (Nat.one_mul d).le)

theorem projected_eval (N : Subgroup G) (V : I → Poly U) (x : U → ℝ) :
    GroupLayers.read (projected N V) x = encode N (GroupLayers.read V x) := by
  funext j
  exact (eval_subst V _ x).trans (coordinate_eval N (GroupLayers.read V x) j)

def recover (N : Subgroup G) (P : Index N I → Poly U) (i : I) : Poly U :=
  ∑ χ, P (χ, i)

omit [MulAction G I] [Fintype I] in
theorem recover_degree {P : Index N I → Poly U} {d : ℕ}
    (hp : ∀ j, (P j).totalDegree ≤ d) (i : I) :
    (recover N P i).totalDegree ≤ d := totalDegree_finsetSum_le fun _ _ => hp _

theorem recover_projected (h : Elementary N) (V : I → Poly U) (x : U → ℝ) :
    GroupLayers.read (recover N (projected N V)) x = GroupLayers.read V x := by
  have eq := decode_encode h (GroupLayers.read V x)
  rw [← projected_eval] at eq
  funext i
  simp only [GroupLayers.read, recover, map_sum]
  exact congrFun eq i

theorem encoded_mem_iff (h : Elementary N) {x y : I → ℝ} :
    encode N y ∈ encodedOrbit N x ↔ y ∈ orbit G x := by
  constructor
  · intro hy
    obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp hy
    exact encode_injective h eq ▸ hz
  · exact fun hy => Finset.mem_image_of_mem _ hy

end

/-- Point indicators on the original permutation orbit, with no increase
in total degree for introducing or eliminating character coordinates. -/
theorem orbit_interpolation (h : Elementary N) (hi : N.index ≤ 6)
    (hg : Fintype.card G ≤ 48) (x : I → ℝ) :
    Interpolates (orbit G x) (cost (orbit G x).card) := by
  intro y hy
  have ey : encode N y ∈ encodedOrbit N x := (encoded_mem_iff h).mpr hy
  obtain ⟨p, hp, ep⟩ := layer_interpolation (character_layers h hi hg x) _ ey
  rw [encoded_card h] at hp
  refine ⟨substReads (coordinate N) p, (pullback N p).1.trans hp, ?_⟩
  intro z hz
  rw [(pullback N p).2, ep _ ((encoded_mem_iff h).mpr hz)]
  by_cases hz' : z = y
  · rw [ite_eq_left hz', ite_eq_left (congrArg (encode N) hz')]
  · have ne : encode N z ≠ encode N y := fun he => hz' (encode_injective h he)
    rw [ite_eq_right hz', ite_eq_right ne]

/-- A finite-candidate gate in the original coordinates. It handles
impostors inside and outside the quadratic orbit. -/
theorem gate12 (h : Elementary N) (hi : N.index ≤ 6)
    (hg : Fintype.card G ≤ 48) (x : I → ℝ) (Z : Finset (I → ℝ)) :
    ∃ p : Poly I, p.totalDegree ≤ 12 ∧ (∀ y ∈ orbit G x, eval y p = 0) ∧
      ∀ y ∈ Z, y ∉ orbit G x → 1 ≤ eval y p := by
  obtain ⟨p, hp, hz, ho⟩ := FiberGate.gate12 (character_layers h hi hg x) (Z.image (encode N))
  refine ⟨substReads (coordinate N) p, (pullback N p).1.trans hp, ?_, ?_⟩
  · intro y hy
    rw [(pullback N p).2]
    exact hz _ ((encoded_mem_iff h).mpr hy)
  · intro y hy hn
    rw [(pullback N p).2]
    exact ho _ (Finset.mem_image_of_mem _ hy) (mt (encoded_mem_iff h).mp hn)

/-- For a fourth-order table with a coordinate permutation action,
only the candidate-to-target fiber bound and the eighth-order splits
are external inputs to the finite selector construction. -/
theorem selector48 {α : Type*} [Fintype α] (h : Elementary N) (hi : N.index ≤ 6)
    (hg : Fintype.card G ≤ 48) (x : I → ℝ) (points : α → U → ℝ) (T : Finset α)
    (V : I → Poly U) (deg : ∀ i, (V i).totalDegree ≤ 4)
    (targets : ∀ i ∈ T, GroupLayers.read V (points i) ∈ orbit G x)
    (size : ∀ b ∈ orbit G x, (orbit G x).card *
      (Splitting.fiberTargets (GroupLayers.read V ∘ points) b T).card ≤ 48)
    (split : ∀ b ∈ orbit G x, Splitting.Splits (Splitting.polynomials
      (fun i : {i // GroupLayers.read V (points i) = b} => points i.val)) 8) :
    ∃ p : Poly U, p.totalDegree ≤ 48 ∧
      (∀ i ∈ T, eval (points i) p = 0) ∧ ∀ i, i ∉ T → 1 ≤ eval (points i) p := by
  obtain ⟨F, hF, hz, ho⟩ :=
    gate12 h hi hg x (Finset.univ.image (GroupLayers.read V ∘ points))
  refine Splitting.global_selector48 points T (GroupLayers.read V ∘ points) (orbit G x)
    targets size split (t := cost (orbit G x).card) (min_le_left _ _) (min_le_right _ _)
    ?_ (substReads V F) ((subst_le _ _ 4 deg).trans (by omega)) ?_ ?_
  · intro b hb
    obtain ⟨p, hp, ep⟩ := orbit_interpolation h hi hg x _ hb
    refine ⟨substReads V p, (subst_le _ _ 4 deg).trans (by omega), ?_⟩
    intro i hi
    rw [eval_subst]
    exact ep _ hi
  · intro i hi
    rw [eval_subst]
    exact hz _ hi
  · intro i hi
    rw [eval_subst]
    exact zero_lt_one.trans_le (ho _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi)

end
end PairLab.Characters
