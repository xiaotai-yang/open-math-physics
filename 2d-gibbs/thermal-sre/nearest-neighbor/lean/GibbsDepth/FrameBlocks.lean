import GibbsDepth.FrameSteps
import GibbsDepth.BlockRegistersAux

/-!
# Circuits for operators that are conjugated by steps of the frame

An operation `X` on few spins is conjugated by `s` steps `S(u)` of the product formula. Only the gates in the
cone matter, and they form `s F` layers of disjoint gates, where `F` is the number of stages.

* `freeDepthOn_layers`: a list of layers of disjoint unitary gates in a region is a circuit on the region.
* `Terms.exists_cone_circuit`: the gates of `s` steps that meet the cone.
* `Terms.hasBlock_conj_pow`: blocks of the family `(S(u)^s)† X S(u)^s` on all spins.
* `Terms.hasBlock_conj_restrict`: the same on every region that contains the cone.
* `Terms.hasBlock_conj_family`: the number `s` of the steps is a function of a few digits of the register.
* `torusLabels.card_supp_le`, `torusLabels.iterate_reach_subset`: the constants on the torus.

All costs are independent of the terms: `TermLabels.frameStepDepth q n F` is the depth of one step for `F`
stages and for supports with at most `n` sites.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase GateBlocks

/-! ### Layers of disjoint gates on a region -/

section Layers
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- A circuit that uses only the spins of a region is a circuit on the region. -/
theorem FreeDepthOn.freeDepth_restrict {S : Finset V} {d : ℕ} {U : Op V q} (h : FreeDepthOn S d U) :
    FreeDepth d (restrict S U) := by
  have h1 : univ.map (Function.Embedding.subtype (· ∈ S)) = S := by ext x; simp
  refine FreeDepthOn.of_extend (e := Function.Embedding.subtype (· ∈ S)) ?_
  rwa [h1, extendOp_subtype, embed_restrict h.supportedOn]

theorem freeDepthOn_layers {S : Finset V} {n : ℕ} {ls : List (List (Gate V q))}
    (h : ∀ l ∈ ls, DisjointLayer l ∧ ∀ g ∈ l, g.supp ⊆ S ∧ #g.supp ≤ n ∧ g.IsUnitary) :
    FreeDepthOn S (ls.length * synthDepth q n) (gprod ls.flatten) := by
  rw [gprod_flatten, ← List.length_map (f := gprod)]
  refine FreeDepthOn.list_prod fun U hU => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hU
  obtain ⟨h1, h2⟩ := h l hl
  exact FreeDepthOn.parallel_map (R := Gate.supp) (F := Gate.op) h1 (fun g hg => (h2 g hg).1) fun g hg =>
    (freeDepthOn_of_unitary (h2 g hg).2.2 g.supp_op).mono_depth (synthDepth_mono (h2 g hg).2.1)

omit [NeZero q] in
/-- The gates of a list of layers that meet the cone of `Z` are again a list of layers. -/
theorem exists_hit_layers (ls : List (List (Gate V q))) (Z : Finset V) : ∃ ls' : List (List (Gate V q)),
    ls'.length = ls.length ∧ ls'.flatten = hit ls.flatten Z ∧ ∀ l' ∈ ls', ∃ l ∈ ls, l'.Sublist l := by
  induction ls generalizing Z with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons l ls ih =>
    obtain ⟨ls', h1, h2, h3⟩ := ih (cone l Z)
    refine ⟨hit l Z :: ls', by rw [List.length_cons, List.length_cons, h1], ?_, fun l' hl' => ?_⟩
    · rw [List.flatten_cons, List.flatten_cons, hit_append, h2]
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · exact ⟨l, List.mem_cons_self, hit_sublist l Z⟩
      · obtain ⟨l'', h4, h5⟩ := h3 l' hl'
        exact ⟨l'', List.mem_cons_of_mem l h4, h5⟩

/-- **Conjugation of a family by a circuit.** -/
theorem HasBlock.choice_conj {B : Type*} [Fintype B] [DecidableEq B] {X : Word B q → Op V q} {d w D : ℕ}
    {α : ℝ} (h : HasBlock d w α (GibbsDepth.choice X)) {U : Op V q} (hU : FreeDepth D U) :
    HasBlock (d + 2 * D) w α (GibbsDepth.choice fun x => Uᴴ * X x * U) := by
  have h1 : FreeDepth D (extendOp (Function.Embedding.inl : V ↪ V ⊕ B) U) := hU.along _
  have h2 := (h.circuit_mul h1.conjTranspose).mul_circuit h1
  rw [← extendOp_star, ← choice_const, ← choice_const, choice_mul, choice_mul] at h2
  exact h2.mono (by omega) le_rfl

end Layers

/-! ### Steps of the frame -/

namespace TermLabels

/-- The depth of one step of the frame with `F` stages, for supports with at most `n` sites. -/
def frameStepDepth (q n F : ℕ) : ℕ := F * synthDepth q n

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {l : Stages Λ} {A S : Finset V} {n : ℕ}

/-- The layers of `s` steps of the frame. -/
def Terms.stepLayers (hh : G.Terms h b) (l : Stages Λ) (u : ℝ) (s : ℕ) : List (List (Gate V q)) :=
  (List.replicate s (l.map (hh.stageGates u))).flatten

theorem Terms.length_stepLayers (hh : G.Terms h b) (l : Stages Λ) (u : ℝ) (s : ℕ) :
    (hh.stepLayers l u s).length = s * l.length := by
  rw [Terms.stepLayers, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map,
    smul_eq_mul]

theorem Terms.gprod_stepLayers (hh : G.Terms h b) (l : Stages Λ) (u : ℝ) (s : ℕ) :
    gprod (hh.stepLayers l u s).flatten = G.frame h l u ^ s := by
  induction s with
  | zero => simp [Terms.stepLayers, gprod]
  | succ s ih =>
    have e : (hh.stepLayers l u (s + 1)).flatten = hh.frameGates l u ++ (hh.stepLayers l u s).flatten := by
      rw [Terms.stepLayers, List.replicate_succ, List.flatten_cons, List.flatten_append]
      rfl
    rw [e, gprod_append, ih, hh.gprod_frameGates, pow_succ']

theorem Terms.cone_stepLayers (hh : G.Terms h b) (l : Stages Λ) (u : ℝ) (s : ℕ) (A : Finset V) :
    cone (hh.stepLayers l u s).flatten A ⊆ (G.reach l)^[s] A := by
  induction s generalizing A with
  | zero => exact Subset.rfl
  | succ s ih =>
    have e : (hh.stepLayers l u (s + 1)).flatten = hh.frameGates l u ++ (hh.stepLayers l u s).flatten := by
      rw [Terms.stepLayers, List.replicate_succ, List.flatten_cons, List.flatten_append]
      rfl
    rw [e, cone_append, Function.iterate_succ_apply]
    exact (cone_mono (hh.cone_frameGates l u A).1).trans (ih _)

theorem Terms.stepLayers_spec (hh : G.Terms h b) {l : Stages Λ} {u : ℝ} {s : ℕ} {m : List (Gate V q)}
    (hm : m ∈ hh.stepLayers l u s) : DisjointLayer m ∧ ∀ g ∈ m, (∃ i, g.supp = G.supp i) ∧ g.IsUnitary := by
  obtain ⟨ms, h1, h2⟩ := List.mem_flatten.mp hm
  rw [List.eq_of_mem_replicate h1] at h2
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
  refine ⟨hh.disjointLayer_stageGates u f, fun g hg => ⟨?_, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨i, rfl⟩
  · exact hh.isUnitary_of_mem_frameGates (l := l) (s := u)
      (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hf, hg⟩)

variable [NeZero q]

/-- The frame as a circuit on all spins. -/
theorem Terms.freeDepth_frame (hh : G.Terms h b) (hn : ∀ i, #(G.supp i) ≤ n) (l : Stages Λ) (u : ℝ) (s : ℕ) :
    FreeDepth (s * frameStepDepth q n l.length) (G.frame h l u ^ s) := by
  have h1 := freeDepthOn_layers (S := univ) (n := n) (ls := hh.stepLayers l u s) fun m hm => by
    obtain ⟨h2, h3⟩ := hh.stepLayers_spec hm
    refine ⟨h2, fun g hg => ?_⟩
    obtain ⟨⟨i, hi⟩, h4⟩ := h3 g hg
    exact ⟨subset_univ _, hi ▸ hn i, h4⟩
  rwa [hh.length_stepLayers, hh.gprod_stepLayers, mul_assoc] at h1

/-- **The conjugation by `s` steps of the frame**, on all spins. -/
theorem Terms.hasBlock_conj_pow (hh : G.Terms h b) (hn : ∀ i, #(G.supp i) ≤ n) (l : Stages Λ) (u : ℝ) (s : ℕ)
    {B : Type*} [Fintype B] [DecidableEq B] {X : Word B q → Op V q} {d w : ℕ} {α : ℝ}
    (hB : HasBlock d w α (choice X)) : HasBlock (d + 2 * (s * frameStepDepth q n l.length)) w α
      (choice fun x => (G.frame h l u ^ s)ᴴ * X x * G.frame h l u ^ s) :=
  hB.choice_conj (hh.freeDepth_frame hn l u s)

/-- The gates of `s` steps that meet the cone of `A`, as a circuit on a region. -/
theorem Terms.exists_cone_circuit (hh : G.Terms h b) (hn : ∀ i, #(G.supp i) ≤ n) (l : Stages Λ) (u : ℝ)
    (s : ℕ) (hS : (G.reach l)^[s] A ⊆ S) : ∃ U : Op V q, SupportedOn S U ∧
      FreeDepth (s * frameStepDepth q n l.length) (restrict S U) ∧
      ∀ X : Op V q, SupportedOn A X → (G.frame h l u ^ s)ᴴ * X * G.frame h l u ^ s = Uᴴ * X * U := by
  set gs := (hh.stepLayers l u s).flatten with hgs
  obtain ⟨ls', h1, h2, h3⟩ := exists_hit_layers (hh.stepLayers l u s) A
  have hU : ∀ g ∈ gs, g.IsUnitary := fun g hg => by
    obtain ⟨m, hm, hg⟩ := List.mem_flatten.mp hg
    exact ((hh.stepLayers_spec hm).2 g hg).2
  have hcone : ∀ g ∈ hit gs A, g.supp ⊆ S := fun g hg =>
    (supp_subset_cone hg).trans ((hh.cone_stepLayers l u s A).trans hS)
  have h4 : FreeDepthOn S (s * frameStepDepth q n l.length) (gprod (hit gs A)) := by
    have h5 := freeDepthOn_layers (S := S) (n := n) (ls := ls') fun m' hm' => by
      obtain ⟨m, hm, h6⟩ := h3 m' hm'
      obtain ⟨h7, h8⟩ := hh.stepLayers_spec hm
      refine ⟨h7.sublist h6, fun g hg => ?_⟩
      obtain ⟨⟨i, hi⟩, h9⟩ := h8 g (h6.subset hg)
      exact ⟨hcone g (h2 ▸ List.mem_flatten.mpr ⟨m', hm', hg⟩), hi ▸ hn i, h9⟩
    rwa [h1, hh.length_stepLayers, h2, mul_assoc] at h5
  refine ⟨gprod (hit gs A), h4.supportedOn, h4.freeDepth_restrict, fun X hX => ?_⟩
  rw [← hh.gprod_stepLayers, ← ginv_eq_conjTranspose hU, conj_eq_hit gs hX,
    ginv_eq_conjTranspose fun g hg => hU g ((hit_sublist gs A).subset hg)]

/-- **The conjugation by `s` steps of the frame, in the cone.** The family `X` acts on `A`, and the region `S`
contains the cone of `A` for `s` steps. -/
theorem Terms.hasBlock_conj_restrict (hh : G.Terms h b) (hn : ∀ i, #(G.supp i) ≤ n) (l : Stages Λ) (u : ℝ)
    (s : ℕ) (hS : (G.reach l)^[s] A ⊆ S) {B : Type*} [Fintype B] [DecidableEq B] {X : Word B q → Op V q}
    (hX : ∀ x, SupportedOn A (X x)) {d w : ℕ} {α : ℝ}
    (hB : HasBlock d w α (choice fun x => restrict A (X x))) :
    HasBlock (d + 2 * (s * frameStepDepth q n l.length)) w α
      (choice fun x => restrict S ((G.frame h l u ^ s)ᴴ * X x * G.frame h l u ^ s)) := by
  obtain ⟨U, hUS, hU, hconj⟩ := hh.exists_cone_circuit hn l u s hS
  have hAS : A ⊆ S := (iterate_reach_mono l (Nat.zero_le s) A).trans hS
  have h1 := hB.extend ((incl hAS).sumMap (Function.Embedding.refl B))
  rw [← choice_extendOp] at h1
  simp only [← restrict_of_subset hAS (hX _)] at h1
  have h2 := h1.choice_conj hU
  refine (congrArg (HasBlock _ _ _) (congrArg choice (funext fun x => ?_))).mp h2
  rw [hconj _ (hX x), restrict_mul_left (hUS.conjTranspose.mul ((hX x).mono hAS)),
    restrict_mul_left hUS.conjTranspose, restrict_conjTranspose]

/-- The cost of `s₀` steps of the frame, where `c` digits control the number of the steps, on a region with
`N` sites. -/
def controlDepth (q n F s₀ c N : ℕ) : ℕ :=
  q ^ c * (s₀ * frameStepDepth q n F) * ((N + 1) * synthDepth q (c + 2))

/-- **The number of the steps is chosen by the register.** It is a function `σ ≤ s₀` of the digits `e`. The
family `X` acts on `A`, and the region `S` contains the cone of `A` for `s₀` steps. The cost is a power of the
number of the values of the digits `e`, and the size of the register does not enter. -/
theorem Terms.hasBlock_conj_family (hh : G.Terms h b) (hn : ∀ i, #(G.supp i) ≤ n) (l : Stages Λ) (u : ℝ)
    {s₀ : ℕ} (hS : (G.reach l)^[s₀] A ⊆ S) {B B' : Type*} [Fintype B] [DecidableEq B] [Fintype B']
    [DecidableEq B'] (e : B' ↪ B) {σ : Word B' q → ℕ} (hσ : ∀ y, σ y ≤ s₀) {X : Word B q → Op V q}
    (hX : ∀ x, SupportedOn A (X x)) {d w : ℕ} {α : ℝ}
    (hB : HasBlock d w α (choice fun x => restrict A (X x))) :
    HasBlock (d + 2 * controlDepth q n l.length s₀ (Fintype.card B') #S) w α
      (choice fun x => restrict S ((G.frame h l u ^ σ fun y => x (e y))ᴴ * X x *
        G.frame h l u ^ σ fun y => x (e y))) := by
  have hU (y : Word B' q) := hh.exists_cone_circuit hn l u (σ y)
    ((iterate_reach_mono l (hσ y) A).trans hS)
  choose U hU1 hU2 hU3 using hU
  have hAS : A ⊆ S := (iterate_reach_mono l (Nat.zero_le s₀) A).trans hS
  have h1 := hB.extend ((incl hAS).sumMap (Function.Embedding.refl B))
  rw [← choice_extendOp] at h1
  simp only [← restrict_of_subset hAS (hX _)] at h1
  -- the controlled circuits
  have h2 : HasBlock (controlDepth q n l.length s₀ (Fintype.card B') #S) 0 1
      (choice fun y => restrict S (U y)) := by
    refine (HasBlock.choice one_pos fun y => HasBlock.of_circuit (hU2 y)).mono ?_ le_rfl
    rw [controlDepth, Fintype.card_coe, add_zero]
    refine Nat.mul_le_mul_right _ ((sum_le_card_nsmul _ _ (s₀ * frameStepDepth q n l.length) fun y _ =>
      Nat.mul_le_mul_right _ (hσ y)).trans (le_of_eq ?_))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  have h3 := h2.extend ((Function.Embedding.refl S).sumMap e)
  rw [← choice_comp] at h3
  have h4 := (h3.conjTranspose.mul h1).mul h3
  rw [choice_conjTranspose, choice_mul, choice_mul, one_mul, mul_one] at h4
  refine (congrArg (HasBlock _ _ _) (congrArg choice (funext fun x => ?_))).mp (h4.mono (by omega) (by omega))
  rw [hU3 _ _ (hX x), restrict_mul_left ((hU1 _).conjTranspose.mul ((hX x).mono hAS)),
    restrict_mul_left (hU1 _).conjTranspose, restrict_conjTranspose]

end TermLabels

/-- The supports of the labels on the torus have at most `(2 r₀ + 1) ^ 2` sites. -/
theorem torusLabels.card_supp_le {L r₀ : ℕ} [NeZero L] (Z : Finset (Site L)) :
    #((torusLabels L r₀).supp Z) ≤ (2 * r₀ + 1) ^ 2 := card_le_of_diamLE (diamLE_supp Z)

end GibbsDepth
