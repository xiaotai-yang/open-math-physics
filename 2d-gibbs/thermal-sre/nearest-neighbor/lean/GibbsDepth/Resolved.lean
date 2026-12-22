import GibbsDepth.ScaleForm
import GibbsDepth.BlockGrouping

/-!
# Local operations in a prescribed order

The change of scale (Sections 17 and 18) replaces the old product by local operations, one patch after the
other. `Resolved η 𝒜 Ps A` records the result: `A` is a positive combination of operators
`B₁ W₁ ⋯ Bₙ Wₙ A' (B₁ W₁ ⋯ Bₙ Wₙ)ᴴ` with `A'` in the class `𝒜`. Here `Wᵢ` is unitary, `Bᵢ` is a weak change of
size at most `η`, and both are supported on the `i`-th patch of the list `Ps`. All operations and the
operator `A'` may depend on the branch.

* `Resolved.append`: composition of two resolutions.
* `branchSum_of_resolved`: if the patches come in rounds of pairwise disjoint sets, the result is a branch
  sum with two layers per round.
* `exists_cone_split`: only the gates in the light cone of a region `I` matter for a change of the input
  on `I`, and for a deletion of gates that meet `I`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

section General
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- `A` is a positive combination of operators obtained from the class `𝒜` by one weak change times one
unitary on every patch of the list, the first patch acting last. -/
def Resolved (η : ℝ) (𝒜 : Op V q → Prop) : List (Finset V) → Op V q → Prop
  | [], A => 𝒜 A
  | P :: Ps, A => ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (B W : E → Gate V q) (A' : E → Op V q),
      (∀ e, 0 ≤ p e) ∧
      (∀ e, (B e).supp ⊆ P ∧ (B e).size ≤ η ∧ (W e).supp ⊆ P ∧ (W e).IsUnitary) ∧
      (∀ e, Resolved η 𝒜 Ps (A' e)) ∧
      A = ∑ e, (p e : ℂ) • ((B e).op * (W e).op * A' e * ((B e).op * (W e).op)ᴴ)

variable {η η' : ℝ} {𝒜 ℬ : Op V q → Prop} {Ps Ps' : List (Finset V)} {A : Op V q}

theorem Resolved.mono (h : Resolved η 𝒜 Ps A) (h𝒜 : ∀ A, 𝒜 A → ℬ A) (hη : η ≤ η') :
    Resolved η' ℬ Ps A := by
  induction Ps generalizing A with
  | nil => exact h𝒜 A h
  | cons P Ps ih =>
    obtain ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩ := h
    exact ⟨E, _, p, B, W, A', hp, fun e => ⟨(hBW e).1, (hBW e).2.1.trans hη, (hBW e).2.2⟩,
      fun e => ih (hA' e), hA⟩

theorem Resolved.append_iff :
    Resolved η 𝒜 (Ps ++ Ps') A ↔ Resolved η (fun A' => Resolved η 𝒜 Ps' A') Ps A := by
  induction Ps generalizing A with
  | nil => exact Iff.rfl
  | cons P Ps ih =>
    constructor
    · rintro ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩
      exact ⟨E, _, p, B, W, A', hp, hBW, fun e => ih.mp (hA' e), hA⟩
    · rintro ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩
      exact ⟨E, _, p, B, W, A', hp, hBW, fun e => ih.mpr (hA' e), hA⟩

/-- Composition of two resolutions. -/
theorem Resolved.append (h : Resolved η (fun A' => Resolved η 𝒜 Ps' A') Ps A) :
    Resolved η 𝒜 (Ps ++ Ps') A := Resolved.append_iff.mpr h

/-- One more step in front. -/
theorem Resolved.step {P : Finset V} {E : Type} [Fintype E] {p : E → ℝ} {B W : E → Gate V q}
    {A' : E → Op V q} (hp : ∀ e, 0 ≤ p e)
    (hBW : ∀ e, (B e).supp ⊆ P ∧ (B e).size ≤ η ∧ (W e).supp ⊆ P ∧ (W e).IsUnitary)
    (hA' : ∀ e, Resolved η 𝒜 Ps (A' e))
    (hA : A = ∑ e, (p e : ℂ) • ((B e).op * (W e).op * A' e * ((B e).op * (W e).op)ᴴ)) :
    Resolved η 𝒜 (P :: Ps) A := ⟨E, inferInstance, p, B, W, A', hp, hBW, hA', hA⟩

/-- The operations of one round act on disjoint patches, so they form one layer of weak changes and one
layer of unitaries. -/
theorem Resolved.round (hd : Ps.Pairwise Disjoint) (h : Resolved η 𝒜 Ps A) :
    ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (Bs Ws : E → List (Gate V q)) (A' : E → Op V q),
      (∀ e, 0 ≤ p e) ∧
      (∀ e, DisjointLayer (Bs e) ∧ DisjointLayer (Ws e) ∧
        (∀ g ∈ Bs e, (∃ P ∈ Ps, g.supp ⊆ P) ∧ g.size ≤ η) ∧
        ∀ g ∈ Ws e, (∃ P ∈ Ps, g.supp ⊆ P) ∧ g.IsUnitary) ∧
      (∀ e, 𝒜 (A' e)) ∧
      A = ∑ e, (p e : ℂ) • (gprod (Bs e) * gprod (Ws e) * A' e * (gprod (Bs e) * gprod (Ws e))ᴴ) := by
  induction Ps generalizing A with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => [], fun _ => A, fun _ => zero_le_one,
      fun _ => ⟨List.Pairwise.nil, List.Pairwise.nil, by simp, by simp⟩, fun _ => h, by simp⟩
  | cons P Ps ih =>
    obtain ⟨hP, hd'⟩ := List.pairwise_cons.mp hd
    obtain ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩ := h
    choose E' hE' p' Bs' Ws' A'' hp' hL' hA'' hsum using fun e => ih hd' (hA' e)
    have hfar : ∀ (g : Gate V q), g.supp ⊆ P → ∀ g' : Gate V q, (∃ P' ∈ Ps, g'.supp ⊆ P') →
        Disjoint g.supp g'.supp := fun g hg g' ⟨P', hP', hg'⟩ =>
      disjoint_of_subset_left hg (disjoint_of_subset_right hg' (hP P' hP'))
    have hcomm : ∀ e e', Commute (W e).op (gprod (Bs' e e')) := fun e e' =>
      commute_gprod_of_disjoint (W e).supp_op fun g hg =>
        (hfar _ (hBW e).2.2.1 g ((hL' e e').2.2.1 g hg).1).symm
    refine ⟨Σ e, E' e, inferInstance, fun x => p x.1 * p' x.1 x.2, fun x => B x.1 :: Bs' x.1 x.2,
      fun x => W x.1 :: Ws' x.1 x.2, fun x => A'' x.1 x.2, fun x => mul_nonneg (hp _) (hp' _ _),
      fun x => ⟨?_, ?_, ?_, ?_⟩, fun x => hA'' _ _, ?_⟩
    · exact List.pairwise_cons.mpr ⟨fun g hg => hfar _ (hBW x.1).1 g ((hL' x.1 x.2).2.2.1 g hg).1,
        (hL' x.1 x.2).1⟩
    · exact List.pairwise_cons.mpr ⟨fun g hg => hfar _ (hBW x.1).2.2.1 g ((hL' x.1 x.2).2.2.2 g hg).1,
        (hL' x.1 x.2).2.1⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨⟨P, List.mem_cons_self, (hBW x.1).1⟩, (hBW x.1).2.1⟩
      · obtain ⟨⟨P', hP', h1⟩, h2⟩ := (hL' x.1 x.2).2.2.1 g hg
        exact ⟨⟨P', List.mem_cons_of_mem _ hP', h1⟩, h2⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨⟨P, List.mem_cons_self, (hBW x.1).2.2.1⟩, (hBW x.1).2.2.2⟩
      · obtain ⟨⟨P', hP', h1⟩, h2⟩ := (hL' x.1 x.2).2.2.2 g hg
        exact ⟨⟨P', List.mem_cons_of_mem _ hP', h1⟩, h2⟩
    · rw [hA, Fintype.sum_sigma]
      refine sum_congr rfl fun e _ => ?_
      rw [hsum e, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
      refine sum_congr rfl fun e' _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul]
      congr 1
      have e1 : gprod (B e :: Bs' e e') * gprod (W e :: Ws' e e') =
          (B e).op * (W e).op * (gprod (Bs' e e') * gprod (Ws' e e')) := by
        rw [gprod_cons, gprod_cons]
        calc (B e).op * gprod (Bs' e e') * ((W e).op * gprod (Ws' e e'))
            = (B e).op * (gprod (Bs' e e') * (W e).op) * gprod (Ws' e e') := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [← (hcomm e e').eq]; simp only [Matrix.mul_assoc]
      rw [e1, conjTranspose_mul (_ * _) (gprod _ * gprod _)]
      simp only [Matrix.mul_assoc]

end General

section Torus
variable {L : ℕ} [NeZero L] {q : ℕ} {k k' r r' : ℕ} {η η' : ℝ} {A : Op (Site L) q}

/-! ### Branch sums -/

theorem BranchSum.mono (h : BranchSum k r η A) (hk : k ≤ k') (hr : r ≤ r') (hη : η ≤ η') :
    BranchSum k' r' η' A := by
  obtain ⟨Z, _, c, G, w, R, hc, hG, hR, hA⟩ := h
  refine ⟨Z, _, c, G, w, R, hc, fun z => ⟨⟨(hG z).1.1.trans hk, fun l hl =>
    ⟨((hG z).1.2 l hl).1, fun g hg => (((hG z).1.2 l hl).2 g hg).mono hr⟩⟩, fun g hg =>
      ((hG z).2 g hg).imp_right fun h => h.trans hη⟩, fun z x => ?_, hA⟩
  obtain ⟨y, hy, hxy⟩ := hR z x
  exact ⟨y, hy, hxy.trans hr⟩

/-- Positive combinations of branch sums. -/
theorem branchSum_sum {E : Type} [Fintype E] {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) {A : E → Op (Site L) q}
    (h : ∀ e, BranchSum k r η (A e)) : BranchSum k r η (∑ e, (p e : ℂ) • A e) := by
  choose Z hZ c G w R hc hG hR hA using h
  refine ⟨Σ e, Z e, inferInstance, fun x => p x.1 * c x.1 x.2, fun x => G x.1 x.2, fun x => w x.1 x.2,
    fun x => R x.1 x.2, fun x => mul_nonneg (hp _) (hc _ _), fun x => hG _ _, fun x => hR _ _, ?_⟩
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  rw [hA e, smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul]

/-- More layers in front of every branch. -/
theorem BranchSum.conj {m : ℕ} {ls : List (List (Gate (Site L) q))} (hls : Layered m r ls)
    (hg : ∀ g ∈ ls.flatten, g.IsUnitary ∨ g.size ≤ η) (h : BranchSum k r η A) :
    BranchSum (m + k) r η (gprod ls.flatten * A * (gprod ls.flatten)ᴴ) := by
  obtain ⟨Z, _, c, G, w, R, hc, hG, hR, hA⟩ := h
  have hb : ∀ z, IsBranch (m + k) r η (ls ++ G z) := by
    intro z
    refine ⟨⟨?_, fun l hl => ?_⟩, fun g hg' => ?_⟩
    · rw [List.length_append]; exact Nat.add_le_add hls.1 (hG z).1.1
    · rcases List.mem_append.mp hl with hl | hl
      · exact hls.2 l hl
      · exact (hG z).1.2 l hl
    · rw [List.flatten_append] at hg'
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact hg g hg'
      · exact (hG z).2 g hg'
  refine ⟨Z, inferInstance, c, fun z => ls ++ G z, w, R, hc, hb, hR, ?_⟩
  rw [hA, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [List.flatten_append, gprod_append, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- **From local operations to layers.** If the patches come in rounds of pairwise disjoint sets of
diameter at most `r`, every round gives two layers. -/
theorem branchSum_of_resolved {rounds : List (List (Finset (Site L)))}
    (hd : ∀ Ps ∈ rounds, Ps.Pairwise Disjoint) (hr : ∀ Ps ∈ rounds, ∀ P ∈ Ps, DiamLE P r)
    (h : Resolved η (BranchSum k r η) rounds.flatten A) :
    BranchSum (2 * rounds.length + k) r η A := by
  induction rounds generalizing A with
  | nil => simpa using h
  | cons Ps rounds ih =>
    rw [List.flatten_cons, Resolved.append_iff] at h
    have h1 := h.mono (ℬ := BranchSum (2 * rounds.length + k) r η) (fun A' hA' =>
      ih (fun Ps' hPs' => hd Ps' (List.mem_cons_of_mem _ hPs'))
        (fun Ps' hPs' => hr Ps' (List.mem_cons_of_mem _ hPs')) hA') le_rfl
    obtain ⟨E, _, p, Bs, Ws, A', hp, hL, hA', hA⟩ := h1.round (hd Ps List.mem_cons_self)
    rw [hA, List.length_cons, show 2 * (rounds.length + 1) + k = 2 + (2 * rounds.length + k) by ring]
    refine branchSum_sum hp fun e => ?_
    have hdiam : ∀ g : Gate (Site L) q, (∃ P ∈ Ps, g.supp ⊆ P) → DiamLE g.supp r :=
      fun g ⟨P, hP, hg⟩ => (hr Ps List.mem_cons_self P hP).subset hg
    have h2 := (hA' e).conj (m := 2) (ls := [Bs e, Ws e]) ⟨le_rfl, fun l hl => ?_⟩ fun g hg => ?_
    · simpa [gprod_append] using h2
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨(hL e).1, fun g hg => hdiam g ((hL e).2.2.1 g hg).1⟩
      · rw [List.mem_singleton] at hl
        subst hl
        exact ⟨(hL e).2.1, fun g hg => hdiam g ((hL e).2.2.2 g hg).1⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hg
      rcases hg with hg | hg
      · exact Or.inr ((hL e).2.2.1 g hg).2
      · exact Or.inl ((hL e).2.2.2 g hg).2

/-- A layer of block unitaries as a list of gates. -/
theorem exists_gates_of_isBlockLayer {U : Op (Site L) q} (h : IsBlockLayer r U) :
    ∃ l : List (Gate (Site L) q), DisjointLayer l ∧ (∀ g ∈ l, DiamLE g.supp r ∧ g.IsUnitary) ∧
      gprod l = U := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  induction gates with
  | nil => exact ⟨[], List.Pairwise.nil, by simp, by simp⟩
  | cons g gates ih =>
    obtain ⟨hg1, hp'⟩ := List.pairwise_cons.mp hp
    obtain ⟨hdg, hsg, hug⟩ := hg g List.mem_cons_self
    let g₀ : Gate (Site L) q :=
      { supp := g.1, op := g.2, inv := g.2ᴴ, supp_op := hsg, supp_inv := hsg.conjTranspose
        op_inv := hug.2, inv_op := hug.1 }
    -- keep the supports of the list for the disjointness
    have key : ∀ gs : List (Finset (Site L) × Op (Site L) q), gs.Pairwise (fun g h => Disjoint g.1 h.1) →
        (∀ g ∈ gs, DiamLE g.1 r ∧ SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op (Site L) q)) →
        ∃ l : List (Gate (Site L) q), l.map Gate.supp = gs.map Prod.fst ∧
          l.map Gate.op = gs.map Prod.snd := by
      intro gs _ hgs
      induction gs with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons a gs ih' =>
        obtain ⟨l, h1, h2⟩ := ih' (List.Pairwise.of_cons ‹_›) fun b hb => hgs b (List.mem_cons_of_mem _ hb)
        obtain ⟨-, hs, hu⟩ := hgs a List.mem_cons_self
        exact ⟨{ supp := a.1, op := a.2, inv := a.2ᴴ, supp_op := hs, supp_inv := hs.conjTranspose
                 op_inv := hu.2, inv_op := hu.1 } :: l, by simp [h1], by simp [h2]⟩
    clear ih
    obtain ⟨l, h1, h2⟩ := key gates hp' fun b hb => hg b (List.mem_cons_of_mem _ hb)
    have hmem : ∀ g' ∈ l, ∃ b ∈ gates, g'.supp = b.1 ∧ g'.op = b.2 := by
      intro g' hg'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg'
      have hlen : l.length = gates.length := by simpa using congrArg List.length h1
      refine ⟨gates[i]'(hlen ▸ hi), List.getElem_mem _, ?_, ?_⟩
      · have := congrArg (fun m => m[i]?) h1
        simpa [hi, hlen ▸ hi] using this
      · have := congrArg (fun m => m[i]?) h2
        simpa [hi, hlen ▸ hi] using this
    refine ⟨g₀ :: l, List.pairwise_cons.mpr ⟨fun g' hg' => ?_, ?_⟩, fun g' hg' => ?_, ?_⟩
    · obtain ⟨b, hb, h3, -⟩ := hmem g' hg'
      rw [h3]; exact hg1 b hb
    · have : (l.map Gate.supp).Pairwise Disjoint := by
        rw [h1, List.pairwise_map]; exact hp'
      rwa [List.pairwise_map] at this
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact ⟨hdg, hug⟩
      · obtain ⟨b, hb, h3, h4⟩ := hmem g' hg'
        obtain ⟨h5, -, h6⟩ := hg b (List.mem_cons_of_mem _ hb)
        exact ⟨h3 ▸ h5, by rw [Gate.IsUnitary, h4]; exact h6⟩
    · rw [gprod, List.map_cons, h2, List.map_cons]

/-! ### The light cone of an input region -/

/-- Deleting marked gates is the same as replacing them by the identity. -/
theorem wprod_filter_not (l : List (WGate L q)) (mark : WGate L q → Prop) [DecidablePred mark] :
    wprod (l.filter fun e => ¬ mark e) =
      gprod (l.map fun e => if mark e then Gate.idle e.gate.supp else e.gate) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, gprod_cons, ← ih]
    by_cases h : mark e
    · rw [List.filter_cons_of_neg (by simpa using h), if_pos h]
      exact (Matrix.one_mul _).symm
    · rw [List.filter_cons_of_pos (by simpa using h), if_neg h, wprod, List.map_cons, gprod_cons, wprod]

/-- **The light cone of an input region.** A weak product is the product of the gates reached from `I` and
of the other gates, which act first and do not meet `I`. A deletion of gates that meet `I` changes the first
factor only. -/
theorem exists_cone_split (l : List (WGate L q)) (I : Finset (Site L)) (mark : WGate L q → Prop)
    [DecidablePred mark] (hm : ∀ e ∈ l, mark e → ¬ Disjoint e.gate.supp I) :
    ∃ ln lr : List (WGate L q), ln.Sublist l ∧ lr.Sublist l ∧ wprod l = wprod ln * wprod lr ∧
      wprod (l.filter fun e => ¬ mark e) = wprod (ln.filter fun e => ¬ mark e) * wprod lr ∧
      SupportedOn Iᶜ (wprod lr) ∧
      (∀ e ∈ ln, e.gate.supp ⊆ cone (l.map WGate.gate).reverse I) := by
  classical
  let S : WGate L q → Finset (Site L) := fun e => e.gate.supp
  let D : WGate L q → Prop := fun _ => False
  refine ⟨reachedRev S D l I, unreachedRev S D l I, reachedRev_sublist S D l I, unreachedRev_sublist S D l I,
    gprod_eq_reachedRev_mul_unreachedRev D (fun i _ => Finset.Subset.rfl) I, ?_, ?_, ?_⟩
  · rw [wprod_filter_not, wprod_filter_not, gprod_eq_reachedRev_mul_unreachedRev (S := S) D
      (G := fun e => if mark e then Gate.idle e.gate.supp else e.gate) (fun i _ => ?_) I]
    · congr 1
      refine gprod_map_congr fun e he => ?_
      rw [if_neg fun h => hm e ((unreachedRev_sublist S D l I).subset he) h (of_mem_unreachedRev he).2]
    · dsimp only
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.Subset.rfl
  · refine supportedOn_gprod fun g hg => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact subset_compl_iff_disjoint_right.mpr (of_mem_unreachedRev he).2
  · intro e he
    rw [← List.map_reverse, cone_map]
    exact (subset_suppUnion (S := S) (List.mem_reverse.mp he)).trans subset_union_right

end Torus

end GibbsDepth
