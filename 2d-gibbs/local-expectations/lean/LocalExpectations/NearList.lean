import LocalExpectations.BranchDecay

/-!
# Section 7.2: reducing a branch vector to a neighbourhood

A branch vector is an ordered product of gates on a word. For the mean of an operator near a set `X` only the
gates near `X` matter, up to an exponentially small error. This file proves it for lists of gates that come in
layers.

* `PartsDecay dist ξ w gs`: correlations decay with the length `ξ` in the vectors of all ordered parts of the
  list `gs`. By `exists_partsDecay` this is Lemma 4 for the list of a branch.
* `Layers dist reg G Ls`: the entries of `Ls` are layers of indices, and the gate `G i` acts on a part of the
  region `reg i`. The regions do not depend on the gates. So a family of gates that depends on input bits can
  be treated with one choice of regions.
* `nearLayers dist reg X R Ls` keeps in every layer the gates whose regions are near `X`. The distance is `R`
  in the layer that acts last, and it grows by the diameter of every layer.
* `norm_vecMean_sub_nearLayers_le` is the main statement: the other gates can be deleted.
* `norm_vecMean_sub_short_le`: the long corrections can be omitted. They act last, and their product is close
  to the identity.

**The proof.** The gates are deleted one by one, the one that acts last first. A gate `D` that is not near `X`
commutes with all gates that are kept and act later, because these are closer to `X`. So the vector is `D v`
with the vector `v` of the other gates. The mean of `O` changes by the correlation of `D† D` with `O` in the
state `v`, divided by the mean of `D† D`. This is Eq. (42), and Lemma 4 bounds it. The conjugation of gates
through others, and the tails of cones, do not appear.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open BranchDecay

section Parts
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ξ : ℝ} {w : Word V q}

/-- Correlations decay with the length `ξ` in the vectors of all ordered parts of the list `gs`. -/
def PartsDecay (dist : V → V → ℕ) (ξ : ℝ) (w : Word V q) (gs : List (Gate V q)) : Prop :=
  ∀ hs : List (Gate V q), hs.Sublist gs → ∀ (X Y : Finset V) (A B : Op V q) (l : ℕ),
    SupportedOn X A → SupportedOn Y B → (∀ x ∈ X, ∀ y ∈ Y, l ≤ dist x y) →
      ‖vecCov (gprod hs *ᵥ Pi.single w 1) A B‖ ≤ (2 + 3 * #Y) * ‖A‖ * ‖B‖ * Real.exp (-(l / ξ))

theorem PartsDecay.sublist {gs hs : List (Gate V q)} (h : PartsDecay dist ξ w gs) (hs' : hs.Sublist gs) :
    PartsDecay dist ξ w hs := fun _ hl => h _ (hl.trans hs')

/-- **Lemma 4** for all ordered parts of the list of a branch. -/
theorem exists_partsDecay (dim : ℕ) {c : ℝ} (hc : 0 < c) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M k D s R : ℕ} {η : ℝ}
      {Ts : List (ℕ × List (Gate V q))} {Bs : List (List (Gate V q))}, IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) → s₀ ≤ s → 1 ≤ R → 0 ≤ η →
      BranchList dist K M k s R c η Ts Bs → decayLength K M k D dim R * η ≤ 1 →
      decayLength K M k D dim R * Real.exp (-(c / 2 * (s * Real.log s))) ≤ 1 →
      ∀ w : Word V q, PartsDecay dist (decayLength K M k D dim R) w (branchGates Ts Bs) := by
  obtain ⟨s₀, h1, h2⟩ := exists_branch_decay dim hc
  exact ⟨s₀, h1, fun hd hball hs hR hη h h3 h4 w _ hs' _ _ _ _ _ hA hB hl =>
    h2 hd hball hs hR hη h h3 h4 hs' w hA hB hl⟩

end Parts

namespace NearList

section Delete
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem gprod_mulVec_ne (l : List (Gate V q)) (w : Word V q) : gprod l *ᵥ Pi.single w 1 ≠ 0 :=
  gprod_mulVec_ne_zero l w

/-- The mean after one more gate that commutes with the observable. -/
theorem vecMean_gate_mulVec {g : Gate V q} {X : Finset V} {O : Op V q} (hO : SupportedOn X O)
    (hX : Disjoint g.supp X) {φ : Word V q → ℂ} (hφ : φ ≠ 0) :
    vecMean (g.op *ᵥ φ) O - vecMean φ O = vecCov φ (g.opᴴ * g.op) O / vecMean φ (g.opᴴ * g.op) := by
  have hc : g.op * O = O * g.op := (g.supp_op.commute hO hX).eq
  have h0 : star φ ⬝ᵥ φ ≠ 0 := by
    rw [star_dotProduct_self]
    exact_mod_cast pow_ne_zero 2 fun h => hφ (vnorm_eq_zero.mp h)
  have h1 : ∀ M : Op V q, star (g.op *ᵥ φ) ⬝ᵥ (M *ᵥ (g.op *ᵥ φ)) = star φ ⬝ᵥ ((g.opᴴ * M * g.op) *ᵥ φ) :=
    fun M => by rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h2 := h1 1
  rw [one_mulVec, Matrix.mul_one] at h2
  have h3 : g.op *ᵥ φ ≠ 0 := fun h => hφ (by
    have := congrArg (g.inv *ᵥ ·) h
    simpa [mulVec_mulVec, g.inv_op] using this)
  have h4 : star φ ⬝ᵥ ((g.opᴴ * g.op) *ᵥ φ) ≠ 0 := by
    rw [← h2, star_dotProduct_self]
    exact_mod_cast pow_ne_zero 2 fun h => h3 (vnorm_eq_zero.mp h)
  have e : g.opᴴ * O * g.op = g.opᴴ * g.op * O := by rw [Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
  rw [vecCov, vecMean, vecMean, vecMean, vecMean, h1, h2, e]
  field_simp

/-- The mean of `g† g` is at least `‖g⁻¹‖⁻²`. -/
theorem inv_sq_le_norm_vecMean (g : Gate V q) {φ : Word V q → ℂ} (hφ : φ ≠ 0) :
    1 ≤ ‖g.inv‖ ^ 2 * ‖vecMean φ (g.opᴴ * g.op)‖ := by
  have h0 : 0 < vnorm φ := lt_of_le_of_ne (vnorm_nonneg φ) fun h => hφ (vnorm_eq_zero.mp h.symm)
  have h1 : star φ ⬝ᵥ ((g.opᴴ * g.op) *ᵥ φ) = ((vnorm (g.op *ᵥ φ) ^ 2 : ℝ) : ℂ) := by
    rw [← star_dotProduct_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h2 : vnorm φ ≤ ‖g.inv‖ * vnorm (g.op *ᵥ φ) := by
    have := vnorm_mulVec_le g.inv (g.op *ᵥ φ)
    rwa [mulVec_mulVec, g.inv_op, one_mulVec] at this
  rw [vecMean, h1, star_dotProduct_self, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ h0.le h2 2

theorem norm_le_of_weak {g : Gate V q} (h : g.size ≤ 1 / 2) : ‖g.op‖ ≤ 3 / 2 ∧ ‖g.inv‖ ≤ 3 / 2 := by
  have h1 : ∀ A : Op V q, ‖A - 1‖ ≤ g.size → ‖A‖ ≤ 3 / 2 := fun A hA => by
    have h2 : ‖A‖ ≤ ‖A - 1‖ + ‖(1 : Op V q)‖ := by simpa using norm_add_le (A - 1) (1 : Op V q)
    have h3 : ‖(1 : Op V q)‖ ≤ 1 := LocalProjection.norm_unitary_le_one (one_mem _)
    linarith
  exact ⟨h1 _ g.norm_op_sub_one_le, h1 _ g.norm_inv_sub_one_le⟩

/-- **One gate is deleted.** The gate acts last, and it is far from the observable. -/
theorem norm_vecMean_gate_sub_le {dist : V → V → ℕ} {ξ : ℝ} {w : Word V q} {l : List (Gate V q)}
    (h : PartsDecay dist ξ w l) {g : Gate V q} (hg : g.IsUnitary ∨ g.size ≤ 1 / 2) {X : Finset V} {O : Op V q}
    (hO : SupportedOn X O) (hX : Disjoint g.supp X) {R : ℕ} (hR : ∀ x ∈ g.supp, ∀ y ∈ X, R ≤ dist x y) :
    ‖vecMean (g.op *ᵥ (gprod l *ᵥ Pi.single w 1)) O - vecMean (gprod l *ᵥ Pi.single w 1) O‖ ≤
      6 * (2 + 3 * #X) * ‖O‖ * Real.exp (-(R / ξ)) := by
  have hφ := gprod_mulVec_ne l w
  rw [vecMean_gate_mulVec hO hX hφ]
  by_cases hu : g.IsUnitary
  · have h1 : g.opᴴ * g.op = 1 := Unitary.star_mul_self_of_mem hu
    have h2 : star (gprod l *ᵥ Pi.single w 1) ⬝ᵥ (gprod l *ᵥ (Pi.single w 1 : Word V q → ℂ)) ≠ 0 := by
      rw [star_dotProduct_self]
      exact_mod_cast pow_ne_zero 2 fun h => hφ (vnorm_eq_zero.mp h)
    have h3 : vecMean (gprod l *ᵥ Pi.single w 1) (1 : Op V q) = 1 := by
      rw [vecMean, one_mulVec, div_self h2]
    rw [vecCov, h1, Matrix.one_mul, h3, one_mul, sub_self, zero_div, norm_zero]
    positivity
  · obtain ⟨h1, h2⟩ := norm_le_of_weak (hg.resolve_left hu)
    have h3 := h l (List.Sublist.refl l) g.supp X (g.opᴴ * g.op) O R
      (g.supp_op.conjTranspose.mul g.supp_op) hO hR
    rw [l2_opNorm_conjTranspose_mul_self] at h3
    have h4 := inv_sq_le_norm_vecMean g hφ
    set a := ‖vecMean (gprod l *ᵥ Pi.single w 1) (g.opᴴ * g.op)‖ with ha
    have ha0 : 0 < a := by
      by_contra hneg
      have : a = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
      rw [this, mul_zero] at h4
      linarith
    rw [norm_div, ← ha, div_le_iff₀ ha0]
    have h5 : 4 / 9 ≤ a := by
      have h6 : ‖g.inv‖ ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    have h7 : ‖g.op‖ * ‖g.op‖ ≤ 9 / 4 := by nlinarith [norm_nonneg g.op]
    have h8 : 0 ≤ (2 + 3 * (#X : ℝ)) * ‖O‖ * Real.exp (-(R / ξ)) := by positivity
    calc _ ≤ (2 + 3 * (#X : ℝ)) * (‖g.op‖ * ‖g.op‖) * ‖O‖ * Real.exp (-(R / ξ)) := h3
      _ = (‖g.op‖ * ‖g.op‖) * ((2 + 3 * (#X : ℝ)) * ‖O‖ * Real.exp (-(R / ξ))) := by ring
      _ ≤ (6 * a) * ((2 + 3 * (#X : ℝ)) * ‖O‖ * Real.exp (-(R / ξ))) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
      _ = _ := by ring

theorem commute_gprod {m : List (Gate V q)} {g : Gate V q} (h : ∀ a ∈ m, Disjoint a.supp g.supp) :
    Commute (gprod m) g.op := by
  induction m with
  | nil => rw [gprod_nil]; exact Commute.one_left _
  | cons a m ih =>
    rw [gprod_cons]
    exact (Gate.commute (h a List.mem_cons_self)).mul_left (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Deleting marked gates.** The entries `(g, false)` are deleted. Each of them is far from the observable,
and it commutes with the gates that are kept and act later. -/
theorem norm_vecMean_sub_filter_le {dist : V → V → ℕ} {ξ : ℝ} {w : Word V q} {X : Finset V} {O : Op V q}
    (hO : SupportedOn X O) {R : ℕ} (l : List (Gate V q × Bool)) (K : List (Gate V q))
    (h : PartsDecay dist ξ w (K ++ l.map Prod.fst))
    (hg : ∀ p ∈ l, p.1.IsUnitary ∨ p.1.size ≤ 1 / 2)
    (hK : ∀ g ∈ K, ∀ p ∈ l, p.2 = false → Disjoint g.supp p.1.supp)
    (hl : l.Pairwise fun a b => a.2 = true → b.2 = false → Disjoint a.1.supp b.1.supp)
    (hX : ∀ p ∈ l, p.2 = false → Disjoint p.1.supp X ∧ ∀ x ∈ p.1.supp, ∀ y ∈ X, R ≤ dist x y) :
    ‖vecMean (gprod (K ++ l.map Prod.fst) *ᵥ Pi.single w 1) O -
        vecMean (gprod (K ++ (l.filter Prod.snd).map Prod.fst) *ᵥ Pi.single w 1) O‖ ≤
      l.length * (6 * (2 + 3 * #X) * ‖O‖ * Real.exp (-(R / ξ))) := by
  set ε := 6 * (2 + 3 * (#X : ℝ)) * ‖O‖ * Real.exp (-(R / ξ)) with hε
  have hε0 : 0 ≤ ε := by positivity
  induction l generalizing K with
  | nil => simp
  | cons p l ih =>
    obtain ⟨g, b⟩ := p
    obtain ⟨hl1, hl2⟩ := List.pairwise_cons.mp hl
    have hg' : ∀ p ∈ l, p.1.IsUnitary ∨ p.1.size ≤ 1 / 2 := fun p hp => hg p (List.mem_cons_of_mem _ hp)
    have hX' := fun p hp => hX p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons] at h ⊢
    rw [List.length_cons]
    push_cast
    cases b with
    | true =>
      rw [List.filter_cons_of_pos (by rfl), List.map_cons]
      have e : ∀ m : List (Gate V q), K ++ g :: m = (K ++ [g]) ++ m := fun m => by simp
      have e1 := e (l.map Prod.fst)
      have e2 := e ((l.filter Prod.snd).map Prod.fst)
      rw [e1] at h
      change ‖vecMean (gprod (K ++ g :: l.map Prod.fst) *ᵥ Pi.single w 1) O -
        vecMean (gprod (K ++ g :: (l.filter Prod.snd).map Prod.fst) *ᵥ Pi.single w 1) O‖ ≤ _
      rw [e1, e2]
      have hK' : ∀ g' ∈ K ++ [g], ∀ p ∈ l, p.2 = false → Disjoint g'.supp p.1.supp := by
        intro g' hg' p hp hp2
        rcases List.mem_append.mp hg' with h1 | h1
        · exact hK g' h1 p (List.mem_cons_of_mem _ hp) hp2
        · rw [List.mem_singleton.mp h1]; exact hl1 p hp rfl hp2
      refine (ih (K ++ [g]) h hg' hK' hl2 hX').trans ?_
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right hε0
    | false =>
      rw [List.filter_cons_of_neg (by simp)]
      have hs : (K ++ l.map Prod.fst).Sublist (K ++ g :: l.map Prod.fst) :=
        (List.Sublist.refl K).append (List.sublist_cons_self _ _)
      have h' := h.sublist hs
      obtain ⟨h1, h2⟩ := hX (g, false) List.mem_cons_self rfl
      have h3 := norm_vecMean_gate_sub_le h' (hg (g, false) List.mem_cons_self) hO h1 h2
      have h4 : gprod (K ++ g :: l.map Prod.fst) = g.op * gprod (K ++ l.map Prod.fst) := by
        have h5 : Commute (gprod K) g.op :=
          commute_gprod fun a ha => hK a ha (g, false) List.mem_cons_self rfl
        rw [gprod_append, gprod_cons, gprod_append, ← Matrix.mul_assoc, h5.eq, Matrix.mul_assoc]
      rw [h4, ← mulVec_mulVec]
      have h5 := ih K h' hg' (fun a ha p hp => hK a ha p (List.mem_cons_of_mem _ hp)) hl2 hX'
      calc _ ≤ ‖vecMean (g.op *ᵥ (gprod (K ++ l.map Prod.fst) *ᵥ Pi.single w 1)) O -
            vecMean (gprod (K ++ l.map Prod.fst) *ᵥ Pi.single w 1) O‖ +
            ‖vecMean (gprod (K ++ l.map Prod.fst) *ᵥ Pi.single w 1) O -
              vecMean (gprod (K ++ (l.filter Prod.snd).map Prod.fst) *ᵥ Pi.single w 1) O‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε + l.length * ε := add_le_add h3 h5
        _ = _ := by ring

end Delete
end NearList

section DistNbhd
variable {V : Type*} [Fintype V] {dist : V → V → ℕ}

/-- The points at a distance at most `r` from `X`. -/
def distNbhd (dist : V → V → ℕ) (X : Finset V) (r : ℕ) : Finset V :=
  univ.filter fun y => ∃ x ∈ X, dist x y ≤ r

theorem mem_distNbhd {X : Finset V} {r : ℕ} {y : V} : y ∈ distNbhd dist X r ↔ ∃ x ∈ X, dist x y ≤ r := by
  simp [distNbhd]

theorem distNbhd_mono {X Y : Finset V} (h : X ⊆ Y) {r r' : ℕ} (hr : r ≤ r') :
    distNbhd dist X r ⊆ distNbhd dist Y r' := fun y hy => by
  obtain ⟨x, hx, h1⟩ := mem_distNbhd.mp hy
  exact mem_distNbhd.mpr ⟨x, h hx, h1.trans hr⟩

theorem subset_distNbhd (hd : IsDist dist) (X : Finset V) (r : ℕ) : X ⊆ distNbhd dist X r := fun x hx =>
  mem_distNbhd.mpr ⟨x, hx, by rw [hd.self]; exact Nat.zero_le _⟩

theorem distNbhd_distNbhd (hd : IsDist dist) (X : Finset V) (r r' : ℕ) :
    distNbhd dist (distNbhd dist X r) r' ⊆ distNbhd dist X (r + r') := fun y hy => by
  obtain ⟨z, hz, h1⟩ := mem_distNbhd.mp hy
  obtain ⟨x, hx, h2⟩ := mem_distNbhd.mp hz
  exact mem_distNbhd.mpr ⟨x, hx, (hd.triangle x z y).trans (add_le_add h2 h1)⟩

theorem distNbhd_singleton (x : V) (r : ℕ) : distNbhd dist {x} r = distBall dist x r := by
  ext y; simp [mem_distNbhd, mem_distBall]

theorem distNbhd_distBall_subset (hd : IsDist dist) (x : V) (r r' : ℕ) :
    distNbhd dist (distBall dist x r) r' ⊆ distBall dist x (r + r') := by
  rw [← distNbhd_singleton, ← distNbhd_singleton]; exact distNbhd_distNbhd hd _ _ _

/-- A set of diameter at most `d` that meets `distNbhd dist X r` lies in `distNbhd dist X (r + d)`. -/
theorem subset_distNbhd_of_meets (hd : IsDist dist) {S X : Finset V} {d r : ℕ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d) (h : ¬ Disjoint S (distNbhd dist X r)) :
    S ⊆ distNbhd dist X (r + d) := fun y hy => by
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨x, hx, h1⟩ := mem_distNbhd.mp hz2
  exact mem_distNbhd.mpr ⟨x, hx, (hd.triangle x z y).trans (add_le_add h1 (hS z hz1 y hy))⟩

end DistNbhd

section Defs
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {reg : ι → Finset V}
  {G : ι → Gate V q} {X : Finset V}

/-- **Layers of gates with regions.** The entries of `Ls` are layers of indices, and the first layer acts
last. The gate `G i` acts on a part of the region `reg i`. An entry `(d, l)` has regions of diameter at most
`d`. In one layer the supports of the gates are disjoint, but the regions may overlap. -/
structure Layers (dist : V → V → ℕ) (reg : ι → Finset V) (G : ι → Gate V q) (Ls : List (ℕ × List ι)) :
    Prop where
  disjoint : ∀ p ∈ Ls, DisjointLayer (p.2.map G)
  supp : ∀ p ∈ Ls, ∀ i ∈ p.2, (G i).supp ⊆ reg i
  diam : ∀ p ∈ Ls, ∀ i ∈ p.2, ∀ x ∈ reg i, ∀ y ∈ reg i, dist x y ≤ p.1

theorem Layers.tail {p : ℕ × List ι} {Ls : List (ℕ × List ι)} (h : Layers dist reg G (p :: Ls)) :
    Layers dist reg G Ls :=
  ⟨fun p' hp' => h.disjoint p' (List.mem_cons_of_mem _ hp'),
    fun p' hp' => h.supp p' (List.mem_cons_of_mem _ hp'),
    fun p' hp' => h.diam p' (List.mem_cons_of_mem _ hp')⟩

/-- All indices of the layers in one list. -/
def allOf (Ls : List (ℕ × List ι)) : List ι := (Ls.map Prod.snd).flatten

theorem allOf_cons (p : ℕ × List ι) (Ls : List (ℕ × List ι)) : allOf (p :: Ls) = p.2 ++ allOf Ls := by
  simp [allOf]

theorem mem_allOf {Ls : List (ℕ × List ι)} {i : ι} : i ∈ allOf Ls ↔ ∃ p ∈ Ls, i ∈ p.2 := by
  simp only [allOf, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨l, ⟨p, hp, h⟩, hg⟩ => ⟨p, hp, h ▸ hg⟩, fun ⟨p, hp, hg⟩ => ⟨p.2, ⟨p, hp, rfl⟩, hg⟩⟩

/-- **The gates near a set `X`.** In the layer that acts last the gates are kept whose regions come within the
distance `R` of `X`. The distance grows by the diameter of every layer. The choice depends only on the
regions. -/
def nearLayers (dist : V → V → ℕ) (reg : ι → Finset V) (X : Finset V) :
    ℕ → List (ℕ × List ι) → List (ℕ × List ι)
  | _, [] => []
  | R, p :: Ls => (p.1, p.2.filter fun i => ¬ Disjoint (reg i) (distNbhd dist X R)) ::
      nearLayers dist reg X (R + p.1) Ls

theorem nearLayers_sublist (X : Finset V) (R : ℕ) (Ls : List (ℕ × List ι)) :
    List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) (nearLayers dist reg X R Ls) Ls := by
  induction Ls generalizing R with
  | nil => exact .nil
  | cons p Ls ih => exact .cons ⟨rfl, List.filter_sublist⟩ (ih _)

theorem allOf_sublist {Ls' Ls : List (ℕ × List ι)}
    (h : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Ls' Ls) :
    (allOf Ls').Sublist (allOf Ls) := by
  induction h with
  | nil => exact List.Sublist.refl _
  | cons h _ ih => rw [allOf_cons, allOf_cons]; exact h.2.append ih

theorem Layers.sublist {Ls' Ls : List (ℕ × List ι)} (h : Layers dist reg G Ls)
    (hs : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Ls' Ls) : Layers dist reg G Ls' := by
  induction hs with
  | nil => exact h
  | @cons p' p _ _ h1 _ ih =>
    have ih := ih h.tail
    refine ⟨fun r hr => ?_, fun r hr g hg => ?_, fun r hr g hg => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact (h.disjoint p List.mem_cons_self).sublist (h1.2.map G)
      · exact ih.disjoint r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact h.supp p List.mem_cons_self g (h1.2.subset hg)
      · exact ih.supp r hr g hg
    · rcases List.mem_cons.mp hr with rfl | hr
      · rw [h1.1]; exact h.diam p List.mem_cons_self g (h1.2.subset hg)
      · exact ih.diam r hr g hg

/-- The near gates come in layers with the same bounds. -/
theorem Layers.near {Ls : List (ℕ × List ι)} (h : Layers dist reg G Ls) (X : Finset V) (R : ℕ) :
    Layers dist reg G (nearLayers dist reg X R Ls) := h.sublist (nearLayers_sublist X R Ls)

theorem allOf_nearLayers_sublist (X : Finset V) (R : ℕ) (Ls : List (ℕ × List ι)) :
    (allOf (nearLayers dist reg X R Ls)).Sublist (allOf Ls) := allOf_sublist (nearLayers_sublist X R Ls)

/-- The regions of the near gates lie near `X`. -/
theorem region_nearLayers_subset (hd : IsDist dist) {Ls : List (ℕ × List ι)} (h : Layers dist reg G Ls)
    (X : Finset V) (R : ℕ) : ∀ i ∈ allOf (nearLayers dist reg X R Ls),
      reg i ⊆ distNbhd dist X (R + (Ls.map Prod.fst).sum) := by
  induction Ls generalizing R with
  | nil => intro i hi; simp [nearLayers, allOf] at hi
  | cons p Ls ih =>
    intro i hi
    rw [nearLayers, allOf_cons] at hi
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
      exact (subset_distNbhd_of_meets hd (h.diam p List.mem_cons_self i h1) (by simpa using h2)).trans
        (distNbhd_mono Subset.rfl (by omega))
    · refine (ih h.tail (R + p.1) i hi).trans (distNbhd_mono Subset.rfl (by omega))

/-- The number of near gates, if in every layer at most `m` regions contain a given point. -/
theorem length_nearLayers_le {Ls : List (ℕ × List ι)} {m : ℕ}
    (hm : ∀ p ∈ Ls, ∀ y : V, (p.2.filter fun i => y ∈ reg i).length ≤ m) (X : Finset V) (R : ℕ) :
    (allOf (nearLayers dist reg X R Ls)).length ≤
      Ls.length * (m * #(distNbhd dist X (R + (Ls.map Prod.fst).sum))) := by
  have key : ∀ (l : List ι) (Z : Finset V), (∀ y : V, (l.filter fun i => y ∈ reg i).length ≤ m) →
      (l.filter fun i => ¬ Disjoint (reg i) Z).length ≤ m * #Z := fun l Z hl => by
    have h1 : (l.filter fun i => ¬ Disjoint (reg i) Z).length ≤
        ∑ y ∈ Z, (l.filter fun i => y ∈ reg i).length := by
      clear hl
      induction l with
      | nil => simp
      | cons i l ih =>
        have e : ∀ y, ((i :: l).filter fun i => y ∈ reg i).length =
            (l.filter fun i => y ∈ reg i).length + if y ∈ reg i then 1 else 0 := fun y => by
          rw [List.filter_cons]
          by_cases hy : y ∈ reg i <;> simp [hy]
        simp only [e, sum_add_distrib]
        rw [List.filter_cons]
        by_cases hd : Disjoint (reg i) Z
        · simp only [hd, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
          exact ih.trans (Nat.le_add_right _ _)
        · obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hd
          have h2 : 1 ≤ ∑ y ∈ Z, if y ∈ reg i then 1 else 0 := by
            refine le_trans ?_ (single_le_sum (f := fun y => if y ∈ reg i then 1 else 0)
              (fun _ _ => Nat.zero_le _) hy2)
            simp [hy1]
          simp only [hd, not_false_eq_true, decide_true, if_true, List.length_cons]
          exact Nat.add_le_add ih h2
    refine h1.trans ((sum_le_card_nsmul Z _ m fun y _ => hl y).trans_eq ?_)
    rw [smul_eq_mul, mul_comm]
  induction Ls generalizing R with
  | nil => simp [nearLayers, allOf]
  | cons p Ls ih =>
    rw [nearLayers, allOf_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons, add_mul,
      one_mul, add_comm (Ls.length * _)]
    refine Nat.add_le_add ((key p.2 _ (hm p List.mem_cons_self)).trans
      (Nat.mul_le_mul_left m (card_le_card (distNbhd_mono Subset.rfl (by omega)))))
      ((ih (fun p' hp' => hm p' (List.mem_cons_of_mem _ hp')) (R + p.1)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (card_le_card (distNbhd_mono Subset.rfl (by omega))))))

end Defs

namespace NearList
section Main
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {reg : ι → Finset V}
  {G : ι → Gate V q} {X : Finset V}

/-- The gates with a mark that tells whether they are kept. -/
def marked (dist : V → V → ℕ) (reg : ι → Finset V) (G : ι → Gate V q) (X : Finset V) :
    ℕ → List (ℕ × List ι) → List (Gate V q × Bool)
  | _, [] => []
  | R, p :: Ls => (p.2.map fun i => (G i, decide (¬ Disjoint (reg i) (distNbhd dist X R)))) ++
      marked dist reg G X (R + p.1) Ls

theorem map_fst_marked (R : ℕ) (Ls : List (ℕ × List ι)) :
    (marked dist reg G X R Ls).map Prod.fst = (allOf Ls).map G := by
  induction Ls generalizing R with
  | nil => rfl
  | cons p Ls ih => rw [marked, List.map_append, ih, allOf_cons, List.map_append, List.map_map]; rfl

theorem filter_marked (R : ℕ) (Ls : List (ℕ × List ι)) :
    ((marked dist reg G X R Ls).filter Prod.snd).map Prod.fst =
      (allOf (nearLayers dist reg X R Ls)).map G := by
  induction Ls generalizing R with
  | nil => rfl
  | cons p Ls ih =>
    rw [marked, List.filter_append, List.map_append, ih, nearLayers, allOf_cons, List.filter_map,
      List.map_map, List.map_append]
    rfl

theorem marked_far (R : ℕ) {Ls : List (ℕ × List ι)} (h : Layers dist reg G Ls) :
    ∀ p ∈ marked dist reg G X R Ls, p.2 = false → Disjoint p.1.supp (distNbhd dist X R) := by
  induction Ls generalizing R with
  | nil => intro p hp; simp [marked] at hp
  | cons p Ls ih =>
    intro a ha h2
    rw [marked] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact (show Disjoint (reg i) (distNbhd dist X R) by simpa using h2).mono_left
        (h.supp p List.mem_cons_self i hi)
    · exact (ih (R + p.1) h.tail a ha h2).mono_right (distNbhd_mono Subset.rfl (Nat.le_add_right _ _))

theorem marked_pairwise (hd : IsDist dist) (R : ℕ) {Ls : List (ℕ × List ι)} (h : Layers dist reg G Ls) :
    (marked dist reg G X R Ls).Pairwise fun a b => a.2 = true → b.2 = false → Disjoint a.1.supp b.1.supp := by
  induction Ls generalizing R with
  | nil => exact List.Pairwise.nil
  | cons p Ls ih =>
    rw [marked]
    refine List.pairwise_append.mpr ⟨?_, ih _ h.tail, fun a ha b hb ha2 hb2 => ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_map.mp (h.disjoint p List.mem_cons_self)).imp fun hdis _ _ => hdis
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have h1 := subset_distNbhd_of_meets hd (h.diam p List.mem_cons_self i hi) (by simpa using ha2)
      exact ((marked_far (R + p.1) h.tail b hb hb2).symm).mono_left
        ((h.supp p List.mem_cons_self i hi).trans h1)

end Main
end NearList

open NearList

/-- **Reducing to a neighbourhood** (Section 7.2). The mean of an operator on the set `X` changes by an
exponentially small number if the gates that are not near `X` are deleted. -/
theorem norm_vecMean_sub_nearLayers_le {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ}
    (hd : IsDist dist) {reg : ι → Finset V} {G : ι → Gate V q} {Ls : List (ℕ × List ι)}
    (h : Layers dist reg G Ls) {w : Word V q} {ξ : ℝ} (hdec : PartsDecay dist ξ w ((allOf Ls).map G))
    (hg : ∀ i ∈ allOf Ls, (G i).IsUnitary ∨ (G i).size ≤ 1 / 2) {X : Finset V} {O : Op V q}
    (hO : SupportedOn X O) (R : ℕ) :
    ‖vecMean (gprod ((allOf Ls).map G) *ᵥ Pi.single w 1) O -
        vecMean (gprod ((allOf (nearLayers dist reg X R Ls)).map G) *ᵥ Pi.single w 1) O‖ ≤
      (allOf Ls).length * (6 * (2 + 3 * #X) * ‖O‖ * Real.exp (-(R / ξ))) := by
  have e1 := map_fst_marked (dist := dist) (reg := reg) (G := G) (X := X) R Ls
  have h1 := norm_vecMean_sub_filter_le (R := R) (dist := dist) (ξ := ξ) (w := w) hO
    (marked dist reg G X R Ls) [] (by rwa [List.nil_append, e1])
    (fun p hp => by
      have h2 : p.1 ∈ (allOf Ls).map G := e1 ▸ List.mem_map_of_mem hp
      obtain ⟨i, hi, h3⟩ := List.mem_map.mp h2
      rw [← h3]; exact hg i hi) (by simp) (marked_pairwise hd R h) fun p hp hp2 => by
      have h2 := marked_far R h p hp hp2
      refine ⟨h2.mono_right (subset_distNbhd hd X R), fun x hx y hy => ?_⟩
      by_contra h3
      exact Finset.disjoint_left.mp h2 hx (mem_distNbhd.mpr ⟨y, hy, by rw [hd.comm]; omega⟩)
  rw [List.nil_append, List.nil_append, e1, filter_marked] at h1
  have h3 : (marked dist reg G X R Ls).length = (allOf Ls).length := by
    rw [← List.length_map (f := Prod.fst), e1, List.length_map]
  rwa [h3] at h1

/-! ### Gates of large scales -/

section Large
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_vecMean_le {φ : n → ℂ} (O : Matrix n n ℂ) : ‖vecMean φ O‖ ≤ ‖O‖ := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp [vecMean]
  have h0 : 0 < vnorm φ := lt_of_le_of_ne (vnorm_nonneg φ) fun h => hφ (vnorm_eq_zero.mp h.symm)
  rw [vecMean, star_dotProduct_self, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  calc _ ≤ vnorm φ * vnorm (O *ᵥ φ) := abs_inner_le _ _
    _ ≤ vnorm φ * (‖O‖ * vnorm φ) := mul_le_mul_of_nonneg_left (vnorm_mulVec_le O φ) h0.le
    _ = _ := by ring

theorem norm_dot_sub_le {u v : n → ℂ} (hu : vnorm u ≤ 1) (hv : vnorm v ≤ 1) (O : Matrix n n ℂ) :
    ‖star u ⬝ᵥ (O *ᵥ u) - star v ⬝ᵥ (O *ᵥ v)‖ ≤ 2 * vnorm (u - v) * ‖O‖ := by
  have e : star u ⬝ᵥ (O *ᵥ u) - star v ⬝ᵥ (O *ᵥ v) =
      star (u - v) ⬝ᵥ (O *ᵥ u) + star v ⬝ᵥ (O *ᵥ (u - v)) := by
    rw [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
  have h1 := (abs_inner_le (u - v) (O *ᵥ u)).trans
    (mul_le_mul_of_nonneg_left (vnorm_mulVec_le O u) (vnorm_nonneg _))
  have h2 := (abs_inner_le v (O *ᵥ (u - v))).trans
    (mul_le_mul_of_nonneg_left (vnorm_mulVec_le O (u - v)) (vnorm_nonneg _))
  have h3 := vnorm_nonneg (u - v)
  have h4 := norm_nonneg O
  have h5 : vnorm (u - v) * (‖O‖ * vnorm u) ≤ vnorm (u - v) * (‖O‖ * 1) := by gcongr
  have h6 : vnorm v * (‖O‖ * vnorm (u - v)) ≤ 1 * (‖O‖ * vnorm (u - v)) := by gcongr
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **An operator near the identity in front of a vector** changes the means a little. -/
theorem norm_vecMean_mulVec_sub_le (T : Matrix n n ℂ) {φ : n → ℂ} (hφ : φ ≠ 0) (O : Matrix n n ℂ) :
    ‖vecMean (T *ᵥ φ) O - vecMean φ O‖ ≤ 4 * ‖T - 1‖ * ‖O‖ := by
  have h0 : 0 < vnorm φ := lt_of_le_of_ne (vnorm_nonneg φ) fun h => hφ (vnorm_eq_zero.mp h.symm)
  have hdiff : vnorm (T *ᵥ φ - φ) ≤ ‖T - 1‖ * vnorm φ := by
    have := vnorm_mulVec_le (T - 1) φ
    rwa [sub_mulVec, one_mulVec] at this
  by_cases h1 : T *ᵥ φ = 0
  · rw [h1, zero_sub, vnorm_neg] at hdiff
    have h2 : 1 ≤ ‖T - 1‖ := by
      by_contra h3
      push Not at h3
      nlinarith
    have h3 : vecMean (0 : n → ℂ) O = 0 := by simp [vecMean]
    rw [h1, h3, zero_sub, norm_neg]
    refine (norm_vecMean_le O).trans ?_
    nlinarith [norm_nonneg O]
  have h2 : 0 < vnorm (T *ᵥ φ) := lt_of_le_of_ne (vnorm_nonneg _) fun h => h1 (vnorm_eq_zero.mp h.symm)
  set a : ℝ := (vnorm φ)⁻¹ with ha
  set b : ℝ := (vnorm (T *ᵥ φ))⁻¹ with hb
  have ha0 : 0 < a := inv_pos.mpr h0
  have hb0 : 0 < b := inv_pos.mpr h2
  have ha' : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : ((b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  have hu : vnorm (((b : ℝ) : ℂ) • (T *ᵥ φ)) = 1 := by
    rw [vnorm_smul, Complex.norm_real, Real.norm_of_nonneg hb0.le, hb, inv_mul_cancel₀ h2.ne']
  have hv : vnorm (((a : ℝ) : ℂ) • φ) = 1 := by
    rw [vnorm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le, ha, inv_mul_cancel₀ h0.ne']
  rw [← vecMean_smul hb' (T *ᵥ φ), ← vecMean_smul ha' φ, vecMean_of_unit hu, vecMean_of_unit hv]
  refine (norm_dot_sub_le hu.le hv.le O).trans ?_
  -- the distance of the normalized vectors
  have h3 : vnorm (((b : ℝ) : ℂ) • (T *ᵥ φ) - ((a : ℝ) : ℂ) • φ) ≤ 2 * ‖T - 1‖ := by
    have e : ((b : ℝ) : ℂ) • (T *ᵥ φ) - ((a : ℝ) : ℂ) • φ =
        ((b - a : ℝ) : ℂ) • (T *ᵥ φ) + ((a : ℝ) : ℂ) • (T *ᵥ φ - φ) := by
      rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
    have h4 : vnorm (((b - a : ℝ) : ℂ) • (T *ᵥ φ)) ≤ a * vnorm (T *ᵥ φ - φ) := by
      rw [vnorm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h5 : (b - a) * vnorm (T *ᵥ φ) = a * (vnorm φ - vnorm (T *ᵥ φ)) := by
        rw [ha, hb]; field_simp
      calc |b - a| * vnorm (T *ᵥ φ) = |(b - a) * vnorm (T *ᵥ φ)| := by rw [abs_mul, abs_of_pos h2]
        _ = a * |vnorm φ - vnorm (T *ᵥ φ)| := by rw [h5, abs_mul, abs_of_pos ha0]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ ha0.le
          rw [vnorm_sub_comm]; exact abs_vnorm_sub_vnorm_le _ _
    have h6 : vnorm (((a : ℝ) : ℂ) • (T *ᵥ φ - φ)) = a * vnorm (T *ᵥ φ - φ) := by
      rw [vnorm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have h7 : a * vnorm (T *ᵥ φ - φ) ≤ ‖T - 1‖ := by
      calc a * vnorm (T *ᵥ φ - φ) ≤ a * (‖T - 1‖ * vnorm φ) := mul_le_mul_of_nonneg_left hdiff ha0.le
        _ = _ := by rw [ha]; field_simp
    rw [e]
    refine (vnorm_add_le _ _).trans ?_
    linarith
  have := norm_nonneg O
  nlinarith

end Large

/-- The distance of an ordered product of weak gates from the identity. -/
theorem norm_gprod_sub_one_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (l : List (Gate V q)) :
    ‖gprod l - 1‖ ≤ Real.exp (l.map Gate.size).sum - 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have h1 : ‖(1 : Op V q)‖ ≤ 1 := LocalProjection.norm_unitary_le_one (one_mem _)
    have h2 := g.norm_op_sub_one_le
    have h3 := g.size_nonneg
    have h4 := Real.add_one_le_exp g.size
    have h5 : 0 ≤ Real.exp (l.map Gate.size).sum - 1 := (norm_nonneg _).trans ih
    have e : g.op * gprod l - 1 = (g.op - 1) * (gprod l - 1) + (g.op - 1) + (gprod l - 1) := by noncomm_ring
    rw [gprod_cons, e, List.map_cons, List.sum_cons, Real.exp_add]
    have h6 := (norm_mul_le (g.op - 1) (gprod l - 1)).trans
      (mul_le_mul h2 ih (norm_nonneg _) h3)
    have h7 := norm_add_le ((g.op - 1) * (gprod l - 1) + (g.op - 1)) (gprod l - 1)
    have h8 := norm_add_le ((g.op - 1) * (gprod l - 1)) (g.op - 1)
    nlinarith

/-! ### The list of a branch as a list of layers -/

section Branch
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {reg : ι → Finset V}
  {G : ι → Gate V q} {K M k s R : ℕ} {c η : ℝ} {Ts : List (ℕ × List ι)} {Bs : List (List ι)}

/-- The layers of a branch with bounds for the diameters of the regions: `K r` for a correction of the length
`r`, and `R` for the first layers. -/
def branchLayers (K R : ℕ) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) : List (ℕ × List ι) :=
  Ts.map (fun p => (K * p.1, p.2)) ++ Bs.map fun l => (R, l)

theorem allOf_branchLayers (K R : ℕ) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) :
    allOf (branchLayers K R Ts Bs) = (Ts.map Prod.snd).flatten ++ Bs.flatten := by
  rw [allOf, branchLayers, List.map_append, List.flatten_append, List.map_map, List.map_map]
  congr 2
  exact List.map_id _

theorem map_allOf_branchLayers (K R : ℕ) (G : ι → Gate V q) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) :
    (allOf (branchLayers K R Ts Bs)).map G =
      branchGates (Ts.map fun p => (p.1, p.2.map G)) (Bs.map fun l => l.map G) := by
  rw [allOf_branchLayers, List.map_append, List.map_flatten, List.map_flatten, branchGates, List.map_map,
    List.map_map]
  rfl

/-- The sum of the bounds for the diameters is the radius of the cones. -/
theorem sum_branchLayers (K R : ℕ) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) :
    ((branchLayers K R Ts Bs).map Prod.fst).sum = K * (Ts.map Prod.fst).sum + Bs.length * R := by
  rw [branchLayers, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · rw [show (Prod.fst ∘ fun p : ℕ × List ι => (K * p.1, p.2)) = fun p => K * p.1 from rfl,
      List.sum_map_mul_left]
  · rw [show (Prod.fst ∘ fun l : List ι => (R, l)) = fun _ => R from rfl, List.map_const', List.sum_replicate,
      smul_eq_mul]

/-- **The list of a branch comes in layers.** -/
theorem BranchList.layers
    (h : BranchList dist K M k s R c η (Ts.map fun p => (p.1, p.2.map G)) (Bs.map fun l => l.map G))
    (hT : ∀ p ∈ Ts, ∀ i ∈ p.2, (G i).supp ⊆ reg i ∧ ∀ x ∈ reg i, ∀ y ∈ reg i, dist x y ≤ K * p.1)
    (hB : ∀ l ∈ Bs, ∀ i ∈ l, (G i).supp ⊆ reg i ∧ ∀ x ∈ reg i, ∀ y ∈ reg i, dist x y ≤ R) :
    Layers dist reg G (branchLayers K R Ts Bs) := by
  have hmem : ∀ p ∈ branchLayers K R Ts Bs, (∃ p' ∈ Ts, p = (K * p'.1, p'.2)) ∨ ∃ l ∈ Bs, p = (R, l) :=
    fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp; exact Or.inl ⟨p', hp', rfl⟩
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp; exact Or.inr ⟨l, hl, rfl⟩
  refine ⟨fun p hp => ?_, fun p hp i hi => ?_, fun p hp i hi => ?_⟩
  · rcases hmem p hp with ⟨p', hp', rfl⟩ | ⟨l, hl, rfl⟩
    · exact h.corrections.disjoint _ (List.mem_map_of_mem hp')
    · exact h.disjoint _ (List.mem_map_of_mem hl)
  · rcases hmem p hp with ⟨p', hp', rfl⟩ | ⟨l, hl, rfl⟩
    exacts [(hT p' hp' i hi).1, (hB l hl i hi).1]
  · rcases hmem p hp with ⟨p', hp', rfl⟩ | ⟨l, hl, rfl⟩
    exacts [(hT p' hp' i hi).2, (hB l hl i hi).2]

/-- In a list with decreasing lengths the long layers come first. -/
theorem filter_long_append {Ts : List (ℕ × List ι)} (h : Ts.Pairwise fun p p' => p'.1 ≤ p.1) (t : ℕ) :
    (Ts.filter fun p => t < p.1) ++ (Ts.filter fun p => p.1 ≤ t) = Ts := by
  induction Ts with
  | nil => rfl
  | cons p Ts ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases hp : t < p.1
    · rw [List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_neg (by simpa using hp),
        List.cons_append, ih h2]
    · have h3 : Ts.filter (fun p => t < p.1) = [] :=
        List.filter_eq_nil_iff.mpr fun p' hp' => by simpa using (h1 p' hp').trans (not_lt.mp hp)
      have h4 : Ts.filter (fun p => p.1 ≤ t) = Ts :=
        List.filter_eq_self.mpr fun p' hp' => by simpa using (h1 p' hp').trans (not_lt.mp hp)
      rw [List.filter_cons_of_neg (by simpa using hp),
        List.filter_cons_of_pos (by simpa using not_lt.mp hp), h3, h4, List.nil_append]

/-- **Omitting the long corrections.** The corrections of lengths above `t` act last, so they form one
operator in front of the rest of the vector. -/
theorem norm_vecMean_sub_short_le (hs : Ts.Pairwise fun p p' => p'.1 ≤ p.1) (G : ι → Gate V q) (t K R : ℕ)
    (w : Word V q) (O : Op V q) :
    ‖vecMean (gprod ((allOf (branchLayers K R Ts Bs)).map G) *ᵥ Pi.single w 1) O -
        vecMean (gprod ((allOf (branchLayers K R (Ts.filter fun p => p.1 ≤ t) Bs)).map G) *ᵥ
          Pi.single w 1) O‖ ≤
      4 * (Real.exp (((allOf (Ts.filter fun p => t < p.1)).map fun i => (G i).size).sum) - 1) * ‖O‖ := by
  have e : allOf (branchLayers K R Ts Bs) = allOf (Ts.filter fun p => t < p.1) ++
      allOf (branchLayers K R (Ts.filter fun p => p.1 ≤ t) Bs) := by
    have e0 : (Ts.map Prod.snd).flatten = ((Ts.filter fun p => t < p.1).map Prod.snd).flatten ++
        ((Ts.filter fun p => p.1 ≤ t).map Prod.snd).flatten := by
      rw [← List.flatten_append, ← List.map_append, filter_long_append hs]
    rw [allOf_branchLayers, allOf_branchLayers, e0, List.append_assoc]
    rfl
  rw [e, List.map_append, gprod_append, ← mulVec_mulVec]
  refine (norm_vecMean_mulVec_sub_le _ (NearList.gprod_mulVec_ne _ w) O).trans ?_
  have h1 := norm_gprod_sub_one_le ((allOf (Ts.filter fun p => t < p.1)).map G)
  rw [List.map_map] at h1
  gcongr
  exact h1

end Branch

end LocalExpectations
