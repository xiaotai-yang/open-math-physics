import GibbsDepth.Visits
import GibbsDepth.GramMatch

/-!
# Codes on tiles for the change of scale (Section 18.6)

During one change of scale every tile `b` of the torus carries an input of one of three kinds.
* `Setup.Product`: the noisy product input `⨂ τ x` of the branch.
* `Setup.Coded j`: a code with `j` visits left. The messages are a seed for the current labels and the
  digits `Msg n₀ q j` of the later visits, and the code hides the labelled densities of Eq. (438) with
  centers within `(9 - j) σ₉` of the input, see `tileDens` and `CenterOK`.
* `Setup.Final`: one maximally mixed spin `site b`, and the letter `0` on the other sites.

`Setup V 𝓑 q π` collects the data that are fixed during one change of scale for the tiles `π`: the
generators of the labels of Lemma 28 on every tile, the input, the spreads `σ j` and the hiding error
`dt` of one tile, together with the hiding codes of `exists_hiding_code` for all centers near the input.

* `Setup.glue_old` writes the inputs of the tiles of a block as one code on the block, with the messages
  in the form of the local replacement: a seed, a next seed, and the later digits.
* `Setup.glue_codes` glues new codes of the tiles of a block, as an ensemble with the exact average.
* `Setup.visitOK_final` is the last stage: on every tile the code with no visits left is resolved into
  its maximally mixed spin by Lemma 23 (`final_resolution`).
* `exists_setup` chooses the parameters (`Params`) for the tiles of the torus and a noisy input, for all
  large `X`. The numerical facts are collected in `Params.Nums`.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

-- the decidable equality of the message types needs a larger instance size
set_option synthInstance.maxSize 1024

namespace GibbsDepth
namespace TileCodes

/-! ### Messages -/

/-- The digits of a tile with `j` visits left after the current one: a seed for every later visit and a
final letter. -/
abbrev Msg (n₀ q j : ℕ) := (Fin j → Fin n₀ → ZMod q) × Fin q

/-- The messages of a tile: the seed of the current labels and the digits of the later visits. -/
abbrev TileMsg (n₀ q j : ℕ) := (Fin n₀ → ZMod q) × Msg n₀ q j

section Equivs
variable {𝓑 : Type*} (A : Finset 𝓑) (n₀ q j : ℕ)

/-- The messages of the tiles of `A` before a visit, in the form of the local replacement: the current
seed, the next seed, and the later digits of all tiles. -/
def oldEquiv :
    (A × Fin n₀ → ZMod q) × ((A × Fin n₀ → ZMod q) × (A → Msg n₀ q j)) ≃
      (A → TileMsg n₀ q (j + 1)) where
  toFun L b := (fun i => L.1 (b, i), (Fin.cons (fun i => L.2.1 (b, i)) (L.2.2 b).1, (L.2.2 b).2))
  invFun L := (fun p => (L p.1).1 p.2,
    (fun p => (L p.1).2.1 0 p.2, fun b => (Fin.tail (L b).2.1, (L b).2.2)))
  left_inv L := by
    obtain ⟨l, l', d⟩ := L
    simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  right_inv L := by
    funext b
    exact Prod.ext rfl (Prod.ext (Fin.cons_self_tail (L b).2.1) rfl)

/-- The messages of the tiles of `A` after a visit, in the form of the local replacement. -/
def newEquiv : (A × Fin n₀ → ZMod q) × (A → Msg n₀ q j) ≃ (A → TileMsg n₀ q j) where
  toFun L b := (fun i => L.1 (b, i), L.2 b)
  invFun L := (fun p => (L p.1).1 p.2, fun b => (L b).2)
  left_inv L := by
    obtain ⟨l, d⟩ := L
    rfl
  right_inv L := by
    funext b
    rfl

theorem oldEquiv_seed (L : (A × Fin n₀ → ZMod q) × ((A × Fin n₀ → ZMod q) × (A → Msg n₀ q j)))
    (b : A) : (oldEquiv A n₀ q j L b).1 = fun i => L.1 (b, i) := rfl

theorem newEquiv_seed (L : (A × Fin n₀ → ZMod q) × (A → Msg n₀ q j)) (b : A) :
    (newEquiv A n₀ q j L b).1 = fun i => L.1 (b, i) := rfl

end Equivs

/-! ### Densities with centers near the input -/

section Centers
variable {V : Type*} {q : ℕ}

theorem posSemidef_of_quad {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (h : ∀ v, 0 ≤ quad A v) : A.PosSemidef :=
  hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => by
    have := h (eigvec hA i)
    rwa [quad_eigvec] at this

theorem isHermitian_finsetSum {n ι : Type*} (s : Finset ι) {h : ι → Matrix n n ℂ}
    (hh : ∀ a ∈ s, (h a).IsHermitian) : (∑ a ∈ s, h a).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun a ha => hh a ha

theorem isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- The centers after `9 - j` visits: Hermitian, of trace one, and within `(9 - j) σ₉` of the input. -/
def CenterOK (τ : V → Matrix (Fin q) (Fin q) ℂ) (σ₉ : ℝ) (j : ℕ) (c : Matrix (Fin q) (Fin q) ℂ)
    (x : V) : Prop :=
  c.IsHermitian ∧ trace c = 1 ∧ ‖c - τ x‖ ≤ ((9 - j : ℕ) : ℝ) * σ₉

/-- The labelled densities of Eq. (438) on the tile `b`, for the messages with seed `L.1`. -/
def tileDens {𝓑 : Type*} {m n₀ : ℕ} [NeZero q] (π : V → 𝓑)
    (Mg : V → Matrix (Fin (m + 2)) (Fin n₀) (ZMod q)) (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q) (b : 𝓑) {R : Type*}
    (L : (Fin n₀ → ZMod q) × R) (y : {x // π x = b}) : Matrix (Fin q) (Fin q) ℂ :=
  labelled (fun y : {x // π x = b} => c y) σ
    (shortLabel (fun y : {x // π x = b} => Mg y) (fun y => a y) L.1 fun y => s y) y

variable {τ : V → Matrix (Fin q) (Fin q) ℂ} {σ₉ : ℝ}

/-- A density near the input, with a small Hermitian perturbation of norm at most `σ₉`. -/
theorem posSemidef_of_centerOK {j : ℕ} {c : Matrix (Fin q) (Fin q) ℂ} {x : V}
    (hc : CenterOK τ σ₉ j c x) (hτ : ∀ v, 12 * σ₉ * vnorm v ^ 2 ≤ quad (τ x) v)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ₉ : σ ≤ σ₉) {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHermitian)
    (hH1 : ‖H‖ ≤ 1) : (c + (σ : ℂ) • H).PosSemidef := by
  obtain ⟨hc1, -, hc3⟩ := hc
  refine posSemidef_of_quad (hc1.add (isHermitian_real_smul hH σ)) fun v => ?_
  have e : c + (σ : ℂ) • H = τ x + (c - τ x) + (σ : ℂ) • H := by abel
  rw [e, quad_add, quad_add, quad_real_smul]
  have h1 := abs_quad_le (c - τ x) v
  have h2 := abs_quad_le H v
  have h3 : ((9 - j : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.sub_le 9 j
  have h4 : 0 ≤ σ₉ := hσ.trans hσ₉
  have h5 : ‖c - τ x‖ * vnorm v ^ 2 ≤ 9 * σ₉ * vnorm v ^ 2 :=
    mul_le_mul_of_nonneg_right (hc3.trans (mul_le_mul_of_nonneg_right h3 h4)) (sq_nonneg _)
  have h6 : ‖H‖ * vnorm v ^ 2 ≤ vnorm v ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hH1
  have h7 := hτ v
  have h8 := abs_le.mp h1
  have h9 := abs_le.mp h2
  nlinarith [sq_nonneg (vnorm v)]

/-- The centers dominate twice the largest spread. -/
theorem sub_posSemidef_of_centerOK {j : ℕ} {c : Matrix (Fin q) (Fin q) ℂ} {x : V}
    (hc : CenterOK τ σ₉ j c x) (hτ : ∀ v, 12 * σ₉ * vnorm v ^ 2 ≤ quad (τ x) v) (hσ₉ : 0 ≤ σ₉)
    {σ : ℝ}
    (hσ : σ ≤ σ₉) : (c - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef := by
  have e : c - ((2 * σ : ℝ) : ℂ) • 1 =
      c + ((-(2 * σ) : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  rw [e]
  obtain ⟨hc1, -, hc3⟩ := hc
  refine posSemidef_of_quad (hc1.add (isHermitian_real_smul isHermitian_one _)) fun v => ?_
  have e2 : c + ((-(2 * σ) : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) =
      τ x + (c - τ x) + ((-(2 * σ) : ℝ) : ℂ) • 1 := by abel
  rw [e2, quad_add, quad_add, quad_real_smul, quad_one]
  have h1 := abs_quad_le (c - τ x) v
  have h3 : ((9 - j : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.sub_le 9 j
  have h5 : ‖c - τ x‖ * vnorm v ^ 2 ≤ 9 * σ₉ * vnorm v ^ 2 :=
    mul_le_mul_of_nonneg_right (hc3.trans (mul_le_mul_of_nonneg_right h3 hσ₉)) (sq_nonneg _)
  have h7 := hτ v
  have h8 := abs_le.mp h1
  nlinarith [sq_nonneg (vnorm v)]

variable [NeZero q]

/-- The labelled densities of centers near the input are densities. -/
theorem labelled_density {j : ℕ} {c : Matrix (Fin q) (Fin q) ℂ} {x : V} (hc : CenterOK τ σ₉ j c x)
    (hτ : ∀ v, 12 * σ₉ * vnorm v ^ 2 ≤ quad (τ x) v) {σ : ℝ} (hσ : 0 ≤ σ) (hσ₉ : σ ≤ σ₉)
    (z : Fin q × Fin q) :
    (c + (σ : ℂ) • ProductLaws.simplex z).PosSemidef ∧
      trace (c + (σ : ℂ) • ProductLaws.simplex z) = 1 :=
  ⟨posSemidef_of_centerOK hc hτ hσ hσ₉ (ProductLaws.simplex_isHermitian z)
    (ProductLaws.norm_simplex_le z), by rw [trace_add, trace_smul, ProductLaws.trace_simplex, smul_zero,
      add_zero, hc.2.1]⟩

theorem nextCenter_eq {m : ℕ} (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (a : V → Fin q × Fin q)
    (x : V) : nextCenter m c σ a x =
      c x + (σ : ℂ) • ∑ z : Fin q × Fin q,
        (labelLaw q m (a x) z : ℂ) • ProductLaws.simplex z := by
  rw [nextCenter]
  simp only [smul_add, sum_add_distrib]
  congr 1
  · rw [← sum_smul, ← Complex.ofReal_sum, sum_labelLaw, Complex.ofReal_one, one_smul]
  · rw [Finset.smul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [smul_smul, smul_smul, mul_comm]

/-- The mean of the labelled densities under the label law moves the center by at most `σ`. -/
theorem norm_nextCenter_sub_le {m : ℕ} (c : V → Matrix (Fin q) (Fin q) ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (a : V → Fin q × Fin q) (x : V) : ‖nextCenter m c σ a x - c x‖ ≤ σ := by
  rw [nextCenter_eq, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ]
  refine mul_le_of_le_one_right hσ ((norm_sum_le _ _).trans ?_)
  calc ∑ z, ‖(labelLaw q m (a x) z : ℂ) • ProductLaws.simplex z‖ ≤
        ∑ z, labelLaw q m (a x) z := by
        refine sum_le_sum fun z _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (labelLaw_pos _ _).le]
        exact mul_le_of_le_one_right (labelLaw_pos _ _).le (ProductLaws.norm_simplex_le z)
    _ = 1 := sum_labelLaw _

/-- A visit moves the centers to the means of the labelled densities, Eq. (458). -/
theorem centerOK_nextCenter {m j : ℕ} {c : V → Matrix (Fin q) (Fin q) ℂ} {x : V}
    (hc : CenterOK τ σ₉ (j + 1) (c x) x) (hj : j < 9) {σ : ℝ} (hσ : 0 ≤ σ) (hσ₉ : σ ≤ σ₉)
    (a : V → Fin q × Fin q) : CenterOK τ σ₉ j (nextCenter m c σ a x) x := by
  obtain ⟨hc1, hc2, hc3⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · rw [nextCenter_eq]
    exact hc1.add (isHermitian_real_smul (isHermitian_finsetSum _ fun z _ =>
      isHermitian_real_smul (ProductLaws.simplex_isHermitian z) _) σ)
  · rw [nextCenter_eq, trace_add, trace_smul, trace_sum]
    simp only [trace_smul, ProductLaws.trace_simplex, smul_zero, sum_const_zero, add_zero]
    exact hc2
  · have h1 := norm_nextCenter_sub_le c hσ a x (m := m)
    have h2 : ((9 - j : ℕ) : ℝ) = ((9 - (j + 1) : ℕ) : ℝ) + 1 := by
      have : 9 - j = 9 - (j + 1) + 1 := by omega
      rw [this]
      push_cast
      ring
    calc ‖nextCenter m c σ a x - τ x‖ ≤ ‖nextCenter m c σ a x - c x‖ + ‖c x - τ x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ σ₉ + ((9 - (j + 1) : ℕ) : ℝ) * σ₉ := add_le_add (h1.trans hσ₉) hc3
      _ = ((9 - j : ℕ) : ℝ) * σ₉ := by rw [h2]; ring

end Centers

/-! ### Gluing the codes of several tiles -/

theorem codeDensity_comp_equiv {W M M' : Type*} {q : ℕ} [Fintype M] [Fintype M'] (e : M' ≃ M)
    (v : M → Word W q → ℂ) : codeDensity (fun L => v (e L)) = codeDensity v := by
  unfold codeDensity
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun L => vecMulVec (v L) (star (v L)))]

section Glue
variable {V 𝓑 : Type*} [Fintype V] [DecidableEq 𝓑] {q : ℕ} [NeZero q]
  (π : V → 𝓑) {m n₀ : ℕ} (Mg : V → Matrix (Fin (m + 2)) (Fin n₀) (ZMod q)) (A : Finset 𝓑)

/-- The labelled densities on the block of the tiles in `A`, with the block generator of Lemma 28. -/
def blockDens (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (a : V → Fin q × Fin q)
    (s : V → Fin (m + 2) → ZMod q) {R : Type*} (L : (A × Fin n₀ → ZMod q) × R)
    (x : tileSites π A) :
    Matrix (Fin q) (Fin q) ℂ :=
  labelled (fun x : tileSites π A => c x) σ
    (shortLabel (blockGenOn π A fun _ y => Mg y) (fun x => a x) L.1 fun x => s x) x

/-- The labelled densities of the tiles in `A`, glued, are the labelled densities of the block generator
of Lemma 28 for the seed of the glued message. -/
theorem glued_tileDens {j : ℕ} {Rest : Type*}
    (e : (A × Fin n₀ → ZMod q) × Rest ≃ (A → TileMsg n₀ q j))
    (he : ∀ L b, (e L b).1 = fun i => L.1 (b, i)) (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q) (L : (A × Fin n₀ → ZMod q) × Rest) :
    (fun x : tileSites π A => tileDens π Mg c σ a s (⟨π x, (mem_tileSites π).mp x.2⟩ : A)
        (e L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩) =
      labelled (fun x : tileSites π A => c x) σ
        (shortLabel (blockGenOn π A fun _ y => Mg y) (fun x => a x) L.1 fun x => s x) := by
  funext x
  simp only [tileDens, labelled]
  rw [shortLabel_blockGenOn, he]

omit [NeZero q] in
/-- A uniform mixture of glued codes is the product of the mixtures on the tiles. -/
theorem embed_codeDensity_glue [DecidableEq V] [Fintype 𝓑] {M M' : Type*} [Fintype M] [Fintype M']
    (e : M' ≃ (A → M)) (v : ∀ b : A, M → Word {x // π x = b} q → ℂ)
    (ρ : ∀ b, Op {x // π x = b} q) (hρ : ∀ b : A, ρ b = codeDensity (v b)) :
    embed (tileSites π A) (codeDensity fun L => fiberVecOn π A fun b => v b (e L b)) =
      fiberOpOn π A ρ := by
  rw [codeDensity_comp_equiv e (fun L : A → M => fiberVecOn π A fun b => v b (L b)),
    codeDensity_fiberVecOn π (M := fun _ => M) v, fiberOpOn_eq_embed]
  congr 2
  funext b
  exact (hρ b).symm

/-- **Gluing codes.** Codes on the tiles in `A` that hide the labelled densities with common centers,
letters and shifts give a code on the block that hides the labelled densities of the block generator. -/
theorem hides_glue [DecidableEq V] {k j : ℕ} {Rest : Type*} [DecidableEq Rest]
    (e : (A × Fin n₀ → ZMod q) × Rest ≃ (A → TileMsg n₀ q j))
    (he : ∀ L b, (e L b).1 = fun i => L.1 (b, i)) (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q)
    (hξ : ∀ x, π x ∈ A → ∀ z : Fin q × Fin q, (c x + (σ : ℂ) • ProductLaws.simplex z).PosSemidef ∧
      trace (c x + (σ : ℂ) • ProductLaws.simplex z) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (v : ∀ b : A, TileMsg n₀ q j → Word {x // π x = b} q → ℂ)
    (hv : ∀ b : A, Hides k δ (tileDens π Mg c σ a s ↑b) (v b)) :
    Hides k ((q : ℝ) ^ (2 * k) * 2 ^ #A * δ)
      (fun L (x : tileSites π A) => labelled (fun x : tileSites π A => c x) σ
        (shortLabel (blockGenOn π A fun _ y => Mg y) (fun x => a x) L.1 fun x => s x) x)
      (fun L => fiberVecOn π A fun b => v b (e L b)) := by
  have h1 := hides_fiberVecOn π (ξ := fun b : A => tileDens π Mg c σ a s ↑b) (v := v)
    (δ' := fun _ => δ)
    (fun b L y => hξ y (by rw [y.2]; exact b.2) _) hδ hδ1 (fun _ => le_rfl) hv
  have h2 := h1.comp_injective e.injective
  convert h2 using 1
  funext L
  exact (glued_tileDens π Mg A e he c σ a s L).symm

end Glue

/-! ### Operators on one tile -/

section Slot
variable {Λ 𝓑 : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype 𝓑] [DecidableEq 𝓑] {q : ℕ}
  (π : Λ → 𝓑)

omit [Fintype Λ] [DecidableEq Λ] in
theorem fiberOp_update_apply (ρ : ∀ b, Op {x // π x = b} q) (b : 𝓑) (A : Op {x // π x = b} q)
    (i j : Word Λ q) :
    fiberOp π (Function.update ρ b A) i j =
      A (fun x => i x) (fun x => j x) * ∏ b' ∈ univ.erase b, ρ b' (fun x => i x) (fun x => j x) := by
  rw [fiberOp_apply, ← mul_prod_erase univ _ (mem_univ b), Function.update_self]
  congr 1
  refine prod_congr rfl fun b' hb' => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hb')]

/-- An operator on the tile `b` tensored with the factors `ρ` on the other tiles. -/
def slot (ρ : ∀ b, Op {x // π x = b} q) (b : 𝓑) : Op {x // π x = b} q →ₗ[ℂ] Op Λ q where
  toFun A := fiberOp π (Function.update ρ b A)
  map_add' A A' := by
    ext i j
    simp only [fiberOp_update_apply, Matrix.add_apply, add_mul]
  map_smul' z A := by
    ext i j
    simp only [fiberOp_update_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]

omit [Fintype Λ] [DecidableEq Λ] in
theorem slot_apply (ρ : ∀ b, Op {x // π x = b} q) (b : 𝓑) (A : Op {x // π x = b} q) :
    slot π ρ b A = fiberOp π (Function.update ρ b A) := rfl

/-- An operator on the tile `b`, as an operator on all sites. -/
def tileOp (b : 𝓑) (A : Op {x // π x = b} q) : Op Λ q := slot π (fun _ => 1) b A

omit [DecidableEq Λ] in
theorem tileOp_one (b : 𝓑) : tileOp π b (1 : Op {x // π x = b} q) = 1 := by
  rw [tileOp, slot_apply, ← fiberOp_one π]
  congr 1
  funext b'
  by_cases h : b' = b
  · subst h
    rw [Function.update_self]
  · rw [Function.update_of_ne h]

theorem tileOp_mul_mul (ρ : ∀ b, Op {x // π x = b} q) (b : 𝓑) (A A' ρ₀ : Op {x // π x = b} q) :
    tileOp π b A * fiberOp π (Function.update ρ b ρ₀) * (tileOp π b A')ᴴ =
      fiberOp π (Function.update ρ b (A * ρ₀ * A'ᴴ)) := by
  rw [tileOp, tileOp, slot_apply, slot_apply, fiberOp_conjTranspose, fiberOp_mul, fiberOp_mul]
  congr 1
  funext b'
  by_cases h : b' = b
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

theorem tileOp_mul (b : 𝓑) (A A' : Op {x // π x = b} q) :
    tileOp π b A * tileOp π b A' = tileOp π b (A * A') := by
  rw [tileOp, tileOp, tileOp, slot_apply, slot_apply, slot_apply, fiberOp_mul]
  congr 1
  funext b'
  by_cases h : b' = b
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, Matrix.one_mul]

omit [DecidableEq Λ] in
theorem tileOp_conjTranspose (b : 𝓑) (A : Op {x // π x = b} q) :
    (tileOp π b A)ᴴ = tileOp π b Aᴴ := by
  rw [tileOp, tileOp, slot_apply, slot_apply, fiberOp_conjTranspose]
  congr 1
  funext b'
  by_cases h : b' = b
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, conjTranspose_one]

theorem supportedOn_tileOp (b : 𝓑) (A : Op {x // π x = b} q) :
    SupportedOn (tileSites π {b}) (tileOp π b A) := by
  have e : tileOp π b A = fiberOpOn π {b} (Function.update (fun _ => 1) b A) := by
    rw [tileOp, slot_apply, fiberOpOn]
    congr 1
    funext b'
    by_cases h : b' = b
    · subst h
      simp only [Function.update_self, mem_singleton, if_true]
    · simp only [Function.update_of_ne h, mem_singleton, h, if_false]
  rw [e]
  exact supportedOn_fiberOpOn π {b} _

theorem norm_one_op_le' {W : Type*} [Fintype W] [DecidableEq W] : ‖(1 : Matrix W W ℂ)‖ ≤ 1 := by
  have h := norm_one_submatrix_le (m := W) (f := id) Function.injective_id
  rwa [submatrix_id_id] at h

theorem norm_tileOp_sub_one_le (b : 𝓑) (A : Op {x // π x = b} q) :
    ‖tileOp π b A - 1‖ ≤ ‖A - 1‖ := by
  have e : tileOp π b A - 1 = slot π (fun _ => 1) b (A - 1) := by
    rw [map_sub, ← tileOp, ← tileOp, tileOp_one]
  rw [e, slot_apply]
  refine (norm_fiberOp_le π _).trans ?_
  rw [← mul_prod_erase univ _ (mem_univ b), Function.update_self]
  refine mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _) fun b' hb' => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hb')]
  exact norm_one_op_le'

theorem tileOp_mem_unitary (b : 𝓑) {A : Op {x // π x = b} q} (hA : A ∈ unitary (Op {x // π x = b} q)) :
    tileOp π b A ∈ unitary (Op Λ q) := by
  rw [Unitary.mem_iff] at hA ⊢
  simp only [star_eq_conjTranspose] at hA ⊢
  rw [tileOp_conjTranspose, tileOp_mul, tileOp_mul, hA.1, hA.2, tileOp_one]
  exact ⟨rfl, rfl⟩

end Slot

/-! ### The final stage on one tile -/

section Final
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}

theorem norm_le_sum_entries (A : Matrix (Fin q) (Fin q) ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (sum_le_sum fun j _ => ?_))
  have e : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ProductLaws.norm_single_le i j)

theorem gramBounds_of_norm' {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {L : Matrix n m ℂ} (h : ‖Lᴴ * L - 1‖ ≤ 1 / 2) : GramBounds L := by
  intro v
  have h1 := abs_quad_le (Lᴴ * L - 1) v
  rw [quad_sub, quad_gram, quad_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (vnorm v))
  have h3 := abs_le.mp (h1.trans h2)
  constructor <;> nlinarith [sq_nonneg (vnorm v)]

/-- The inner products of hidden vectors, from `Hides` with the identity on no sites. -/
theorem Hides.inner_sub_le [NeZero q] {M : Type*} [DecidableEq M] {k : ℕ} {δ : ℝ}
    {ξ : M → W → Matrix (Fin q) (Fin q) ℂ} {v : M → Word W q → ℂ} (h : Hides k δ ξ v)
    (hξ : ∀ L x, trace (ξ L x) = 1) (hδ : 0 ≤ δ) (L L' : M) :
    ‖star (v L) ⬝ᵥ v L' - if L = L' then 1 else 0‖ ≤ δ := by
  have h1 := h ∅ (by simp) 1 (SupportedOn.one ∅) L L'
  rw [one_mulVec, Matrix.mul_one, QuantumCode.trace_productOp, prod_congr rfl fun x _ => hξ L x,
    prod_const_one] at h1
  exact h1.trans (mul_le_of_le_one_right hδ norm_one_op_le')

variable [NeZero q]

/-- The word with the letter `d` at `y₀` and `0` elsewhere. -/
def wordAt (y₀ : W) (d : Fin q) : Word W q := fun y => if y = y₀ then d else 0

/-- The density with a maximally mixed spin at `y₀` and the letter `0` elsewhere. -/
def pointDens (y₀ : W) : Op W q :=
  productOp fun y =>
    if y = y₀ then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else Matrix.single 0 0 1

/-- The columns of the words `wordAt y₀ d`. -/
def pointCols (y₀ : W) : Matrix (Word W q) (Fin q) ℂ := of fun w d => if w = wordAt y₀ d then 1 else 0

theorem pointCols_gram (y₀ : W) : (pointCols (q := q) y₀)ᴴ * pointCols (q := q) y₀ = 1 := by
  ext d d'
  simp only [Matrix.mul_apply, conjTranspose_apply, pointCols, of_apply, Matrix.one_apply]
  have e : ∀ w : Word W q, star (if w = wordAt y₀ d then (1 : ℂ) else 0) *
      (if w = wordAt y₀ d' then 1 else 0) =
        if w = wordAt y₀ d ∧ wordAt y₀ d = wordAt y₀ d' then 1 else 0 := by
    intro w
    by_cases h1 : w = wordAt y₀ d
    · subst h1
      by_cases h2 : wordAt y₀ d = wordAt y₀ d' <;> simp [h2]
    · simp [h1]
  simp only [e, ite_and, sum_ite_eq', mem_univ, if_true]
  have h3 : wordAt y₀ d = wordAt y₀ d' ↔ d = d' := by
    constructor
    · intro h
      have := congrFun h y₀
      simpa [wordAt] using this
    · rintro rfl; rfl
  by_cases h : d = d'
  · simp [h]
  · simp [h, h3]

theorem pointDens_apply (y₀ : W) (w w' : Word W q) :
    pointDens y₀ w w' =
      (q : ℂ)⁻¹ * if w y₀ = w' y₀ ∧ ∀ y ∈ univ.erase y₀, 0 = w y ∧ 0 = w' y then 1 else 0 := by
  rw [pointDens, productOp_apply, ← mul_prod_erase univ _ (mem_univ y₀), if_pos rfl]
  have e : ∏ y ∈ univ.erase y₀, (if y = y₀ then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
      Matrix.single 0 0 1) (w y) (w' y) =
      ∏ y ∈ univ.erase y₀, if 0 = w y ∧ 0 = w' y then 1 else 0 := by
    refine prod_congr rfl fun y hy => ?_
    rw [if_neg (ne_of_mem_erase hy), Matrix.single, of_apply]
  rw [e, Finset.prod_boole, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_assoc]
  congr 1
  by_cases h1 : w y₀ = w' y₀ <;> by_cases h2 : ∀ y ∈ univ.erase y₀, 0 = w y ∧ 0 = w' y <;>
    simp [h1]

theorem pointCols_mul (y₀ : W) :
    pointCols (q := q) y₀ * (pointCols (q := q) y₀)ᴴ = (q : ℂ) • pointDens y₀ := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext w w'
  rw [Matrix.smul_apply, pointDens_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply, pointCols, of_apply]
  -- both sides are the indicator of `w = w' = wordAt y₀ (w y₀)`
  have key : (w y₀ = w' y₀ ∧ ∀ y ∈ univ.erase y₀, 0 = w y ∧ 0 = w' y) ↔
      (w = w' ∧ w = wordAt y₀ (w y₀)) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hw : w = wordAt y₀ (w y₀) := funext fun y => by
        by_cases hy : y = y₀
        · subst hy; simp [wordAt]
        · simp only [wordAt, if_neg hy]
          exact ((h2 y (mem_erase.mpr ⟨hy, mem_univ y⟩)).1).symm
      have hw' : w' = wordAt y₀ (w y₀) := funext fun y => by
        by_cases hy : y = y₀
        · subst hy; simp [wordAt, h1]
        · simp only [wordAt, if_neg hy]
          exact ((h2 y (mem_erase.mpr ⟨hy, mem_univ y⟩)).2).symm
      exact ⟨hw.trans hw'.symm, hw⟩
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, fun y hy => ?_⟩
      have := congrFun h y
      simp only [wordAt, if_neg (ne_of_mem_erase hy)] at this
      exact ⟨this.symm, this.symm⟩
  rw [if_congr key rfl rfl]
  by_cases h : w = w' ∧ w = wordAt y₀ (w y₀)
  · rw [if_pos h, sum_eq_single (w y₀)]
    · obtain ⟨rfl, h2⟩ := h
      simp [← h2]
    · intro d _ hd
      have : w ≠ wordAt y₀ d := fun h' => hd (by
        have := congrFun h' y₀
        simpa [wordAt] using this.symm)
      simp [this]
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun d _ => ?_
    by_cases h1 : w = wordAt y₀ d
    · by_cases h2 : w' = wordAt y₀ d
      · exfalso
        refine h ⟨h1.trans h2.symm, ?_⟩
        have : w y₀ = d := by rw [h1]; simp [wordAt]
        rw [this]; exact h1
      · simp [h2]
    · simp [h1]

/-- **The final stage on one tile (Section 18.6).** For a fixed seed the columns of the `q` final
letters have Gram matrix close to `1`, so Lemma 23 gives a weak change and a unitary that map the words
with one free letter to them. The code is the average over the seeds. -/
theorem final_resolution {n₀ k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : 4 * (q : ℝ) ^ 2 * δ ≤ 1)
    {ξ : TileMsg n₀ q 0 → W → Matrix (Fin q) (Fin q) ℂ} (hξ : ∀ L x, trace (ξ L x) = 1)
    {v : TileMsg n₀ q 0 → Word W q → ℂ} (h : Hides k δ ξ v) (y₀ : W) :
    ∃ B Binv U : (Fin n₀ → ZMod q) → Op W q, (∀ l, U l ∈ unitary (Op W q)) ∧
      (∀ l, B l * Binv l = 1 ∧ Binv l * B l = 1) ∧
      (∀ l, ‖B l - 1‖ + ‖Binv l - 1‖ ≤ 6 * ((q : ℝ) ^ 2 * δ)) ∧
      codeDensity v =
        ∑ l, ((((q : ℝ) ^ n₀)⁻¹ : ℝ) : ℂ) • (B l * U l * pointDens y₀ * (B l * U l)ᴴ) := by
  -- the columns for one seed
  let Mm : (Fin n₀ → ZMod q) → Matrix (Word W q) (Fin q) ℂ := fun l =>
    of fun w d => v (l, (default, d)) w
  have hG : ∀ l, ‖(pointCols (q := q) y₀)ᴴ * pointCols y₀ - (Mm l)ᴴ * Mm l‖ ≤
      (q : ℝ) ^ 2 * δ := by
    intro l
    rw [pointCols_gram, norm_sub_rev]
    refine (norm_le_sum_entries _).trans ?_
    calc ∑ i, ∑ j, ‖((Mm l)ᴴ * Mm l - 1 : Matrix (Fin q) (Fin q) ℂ) i j‖ ≤
          ∑ _i : Fin q, ∑ _j : Fin q, δ := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          have h1 := Hides.inner_sub_le h hξ hδ (l, (default, i)) (l, (default, j))
          have e1 : ((Mm l)ᴴ * Mm l - 1 : Matrix (Fin q) (Fin q) ℂ) i j =
              star (v (l, (default, i))) ⬝ᵥ v (l, (default, j)) -
                if (l, ((default : Fin 0 → Fin n₀ → ZMod q), i)) = (l, (default, j)) then 1 else 0 := by
            simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Mm,
              of_apply, dotProduct, Pi.star_apply]
            congr 1
            simp
          rw [e1]
          exact h1
      _ = (q : ℝ) ^ 2 * δ := by simp [sq, mul_assoc]
  have hsmall : (q : ℝ) ^ 2 * δ ≤ 1 / 2 := by nlinarith [sq_nonneg (q : ℝ)]
  have hL : GramBounds (pointCols (q := q) y₀) := gramBounds_of_norm' (by
    rw [pointCols_gram, sub_self, norm_zero]; norm_num)
  have hM : ∀ l, GramBounds (Mm l) := fun l => gramBounds_of_norm' (by
    have := hG l
    rw [pointCols_gram, norm_sub_rev] at this
    linarith)
  choose B Binv U hU hB1 hB2 hBM hBn using fun l => gram_match hL (hM l) (hG l)
  refine ⟨B, Binv, U, hU, fun l => ⟨hB1 l, hB2 l⟩, hBn, ?_⟩
  -- the projectors of one seed
  have hsum : ∀ l, ∑ d, vecMulVec (v (l, (default, d))) (star (v (l, (default, d)))) =
      (q : ℂ) • (B l * U l * pointDens y₀ * (B l * U l)ᴴ) := by
    intro l
    have e1 : ∑ d, vecMulVec (v (l, (default, d))) (star (v (l, (default, d)))) = Mm l * (Mm l)ᴴ := by
      ext w w'
      simp [Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply, Mm]
    rw [e1, hBM l, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc (B l * U l),
      ← Matrix.mul_assoc (pointCols y₀), pointCols_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hcard : (Fintype.card (TileMsg n₀ q 0) : ℂ) = (q : ℂ) ^ n₀ * q := by
    simp [Fintype.card_prod, ZMod.card]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have e3 : ∑ L : TileMsg n₀ q 0, vecMulVec (v L) (star (v L)) =
      ∑ l, (q : ℂ) • (B l * U l * pointDens y₀ * (B l * U l)ᴴ) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ (default : Fin 0 → Fin n₀ → ZMod q)]
    exact hsum l
  rw [codeDensity, hcard, e3, Finset.smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  field_simp

end Final

/-! ### The data of one change of scale -/

/-- The data that are fixed during one change of scale: the tile `π x` of every site and a chosen site
`site b` of every tile, the generators `Mg` of the labels of Lemma 28 with `k`-wise independent digits on
every tile, the input `τ` (bounded below by `10 σ 9`), the spreads `σ j` of the codes with `j` visits
left, and the hiding error `dt` of the code of one tile. The field `codes` provides hiding codes of
`exists_hiding_code` for all centers near the input, all letters and all shifts. -/
structure Setup (V 𝓑 : Type) [Fintype V] [DecidableEq V] [Fintype 𝓑] [DecidableEq 𝓑] (q : ℕ)
    [NeZero q] (π : V → 𝓑) where
  site : ∀ b, {x // π x = b}
  k : ℕ
  m : ℕ
  n₀ : ℕ
  Mg : V → Matrix (Fin (m + 2)) (Fin n₀) (ZMod q)
  τ : V → Matrix (Fin q) (Fin q) ℂ
  σ : ℕ → ℝ
  dt : ℝ
  smallUniform : ∀ b, SmallUniform k fun y : {x // π x = b} => Mg y
  τ_herm : ∀ x, (τ x).IsHermitian
  τ_trace : ∀ x, trace (τ x) = 1
  τ_ge : ∀ x v, 12 * σ 9 * vnorm v ^ 2 ≤ quad (τ x) v
  σ_pos : ∀ j, 0 < σ j
  σ_le : ∀ j ≤ 9, σ j ≤ σ 9
  dt_nonneg : 0 ≤ dt
  dt_le : 4 * (q : ℝ) ^ 2 * dt ≤ 1
  codes : ∀ j ≤ 9, ∀ (b : 𝓑) (c : V → Matrix (Fin q) (Fin q) ℂ),
    (∀ y : {x // π x = b}, CenterOK τ (σ 9) j (c y) y) →
    ∀ (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q),
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (p : E → ℝ)
      (v : E → TileMsg n₀ q j → Word {x // π x = b} q → ℂ),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, Hides k dt (tileDens π Mg c (σ j) a s b) (v e)) ∧
      ∀ L, ∑ e, (p e : ℂ) • vecMulVec (v e L) (star (v e L)) =
        productOp (tileDens π Mg c (σ j) a s b L)

namespace Setup
variable {V 𝓑 : Type} [Fintype V] [DecidableEq V] [Fintype 𝓑] [DecidableEq 𝓑] {q : ℕ} [NeZero q]
  {π : V → 𝓑} (P : Setup V 𝓑 q π)

/-- The input of the tile `b` is the product input. -/
def Product (b : 𝓑) (ρ : Op {x // π x = b} q) : Prop := ρ = productOp fun y : {x // π x = b} => P.τ y

/-- The input of the tile `b` is a code with `j` visits left. -/
def Coded (j : ℕ) (b : 𝓑) (ρ : Op {x // π x = b} q) : Prop :=
  ∃ (c : V → Matrix (Fin q) (Fin q) ℂ) (a : V → Fin q × Fin q) (s : V → Fin (P.m + 2) → ZMod q)
    (v : TileMsg P.n₀ q j → Word {x // π x = b} q → ℂ),
    (∀ y : {x // π x = b}, CenterOK P.τ (P.σ 9) j (c y) y) ∧
    Hides P.k P.dt (tileDens π P.Mg c (P.σ j) a s b) v ∧ ρ = codeDensity v

/-- The final input of the tile `b`: a maximally mixed spin at `site b` and the letter `0` elsewhere. -/
def finalDens (b : 𝓑) : Op {x // π x = b} q :=
  productOp fun y =>
    if y = P.site b then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else Matrix.single 0 0 1

/-- The input of the tile `b` is final. -/
def Final (b : 𝓑) (ρ : Op {x // π x = b} q) : Prop := ρ = P.finalDens b

theorem density {j : ℕ} {c : Matrix (Fin q) (Fin q) ℂ} {x : V} (hc : CenterOK P.τ (P.σ 9) j c x)
    {i : ℕ} (hi : i ≤ 9) (z : Fin q × Fin q) :
    (c + (P.σ i : ℂ) • ProductLaws.simplex z).PosSemidef ∧
      trace (c + (P.σ i : ℂ) • ProductLaws.simplex z) = 1 :=
  labelled_density hc (P.τ_ge x) (P.σ_pos i).le (P.σ_le i hi) z

/-- **The codes of a block before a visit.** The inputs of the tiles in `A`, all with `j + 1` visits left,
are one code on the block. Its messages are the current seed, the next seed and the later digits, and it
hides the labelled densities of the block generator. -/
theorem glue_old (A : Finset 𝓑) {j : ℕ} (hj : j + 1 ≤ 9) {ρ : ∀ b, Op {x // π x = b} q}
    (h : ∀ b ∈ A, P.Coded (j + 1) b (ρ b)) :
    ∃ (c : V → Matrix (Fin q) (Fin q) ℂ) (a : V → Fin q × Fin q) (s : V → Fin (P.m + 2) → ZMod q)
      (v : (A × Fin P.n₀ → ZMod q) × ((A × Fin P.n₀ → ZMod q) × (A → Msg P.n₀ q j)) →
        Word (tileSites π A) q → ℂ),
      (∀ x, π x ∈ A → CenterOK P.τ (P.σ 9) (j + 1) (c x) x) ∧
      Hides P.k ((q : ℝ) ^ (2 * P.k) * 2 ^ #A * P.dt)
        (fun L (x : tileSites π A) => labelled (fun x : tileSites π A => c x) (P.σ (j + 1))
          (shortLabel (blockGenOn π A fun _ y => P.Mg y) (fun x => a x) L.1 fun x => s x) x) v ∧
      fiberOpOn π A ρ = embed (tileSites π A) (codeDensity v) := by
  choose c a s v hc hv hρ using h
  classical
  let c' : V → Matrix (Fin q) (Fin q) ℂ := fun x => if hx : π x ∈ A then c (π x) hx x else 0
  let a' : V → Fin q × Fin q := fun x => if hx : π x ∈ A then a (π x) hx x else (0, 0)
  let s' : V → Fin (P.m + 2) → ZMod q := fun x => if hx : π x ∈ A then s (π x) hx x else 0
  -- on a tile of `A` the glued data are the data of the tile
  have key : ∀ (b : 𝓑) (hb : b ∈ A) (y : {x // π x = b}),
      c' y = c b hb y ∧ a' y = a b hb y ∧ s' y = s b hb y := by
    intro b hb y
    obtain ⟨y, rfl⟩ := y
    simp [c', a', s', dif_pos hb]
  have hdens : ∀ b : A, tileDens (R := Msg P.n₀ q (j + 1)) π P.Mg c' (P.σ (j + 1)) a' s' ↑b =
      tileDens π P.Mg (c b b.2) (P.σ (j + 1)) (a b b.2) (s b b.2) ↑b := by
    intro b
    funext L y
    simp only [tileDens, labelled]
    have e1 : (fun y : {x // π x = ↑b} => a' y) = fun y : {x // π x = ↑b} => a b b.2 y :=
      funext fun y => (key b b.2 y).2.1
    have e2 : (fun y : {x // π x = ↑b} => s' y) = fun y : {x // π x = ↑b} => s b b.2 y :=
      funext fun y => (key b b.2 y).2.2
    rw [e1, e2, (key b b.2 y).1]
  have hcx : ∀ x, π x ∈ A → CenterOK P.τ (P.σ 9) (j + 1) (c' x) x := fun x hx => by
    have := hc (π x) hx ⟨x, rfl⟩
    simpa [c', dif_pos hx] using this
  have h4 : P.dt ≤ 1 := by
    have h5 : (1 : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
      nlinarith
    nlinarith [P.dt_le, P.dt_nonneg]
  refine ⟨c', a', s', fun L => fiberVecOn π A fun b => v b b.2 (oldEquiv A P.n₀ q j L b),
    hcx, ?_, ?_⟩
  · refine hides_glue π P.Mg A (oldEquiv A P.n₀ q j) (oldEquiv_seed A P.n₀ q j) c' (P.σ (j + 1)) a' s'
      (fun x hx z => P.density (hcx x hx) hj z) P.dt_nonneg h4 (fun b => v b b.2) fun b => ?_
    rw [hdens b]
    exact hv b b.2
  · exact (embed_codeDensity_glue π A (oldEquiv A P.n₀ q j) (fun b => v b b.2) ρ
      fun b => hρ b b.2).symm

/-- **New codes on a block.** For centers near the input on the tiles in `A` and all letters and shifts,
the codes of `Setup.codes` on the tiles form an ensemble of glued codes on the block. The average of the
projectors is the product density, and the inputs of a fixed member are codes with `j` visits left on the
tiles. -/
theorem glue_codes (A : Finset 𝓑) {j : ℕ} (hj : j ≤ 9) (c : V → Matrix (Fin q) (Fin q) ℂ)
    (hc : ∀ x, π x ∈ A → CenterOK P.τ (P.σ 9) j (c x) x) (a : V → Fin q × Fin q)
    (s : V → Fin (P.m + 2) → ZMod q) :
    ∃ (E : Type) (_ : Fintype E) (p : E → ℝ)
      (u : E → (A × Fin P.n₀ → ZMod q) × (A → Msg P.n₀ q j) → Word (tileSites π A) q → ℂ)
      (e₀ : E)
      (ρ' : ∀ b, Op {x // π x = b} q),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      (∀ e, Hides P.k ((q : ℝ) ^ (2 * P.k) * 2 ^ #A * P.dt)
        (fun L (x : tileSites π A) => labelled (fun x : tileSites π A => c x) (P.σ j)
          (shortLabel (blockGenOn π A fun _ y => P.Mg y) (fun x => a x) L.1 fun x => s x) x) (u e)) ∧
      (∀ L, ∑ e, (p e : ℂ) • vecMulVec (u e L) (star (u e L)) =
        productOp (blockDens π P.Mg A c (P.σ j) a s L)) ∧
      (∀ b ∈ A, P.Coded j b (ρ' b)) ∧
      embed (tileSites π A) (codeDensity (u e₀)) = fiberOpOn π A ρ' := by
  have hcb : ∀ b : A, ∀ y : {x // π x = ↑b}, CenterOK P.τ (P.σ 9) j (c y) y :=
    fun b y => hc y (by rw [y.2]; exact b.2)
  choose E hE hne p v hp0 hp1 hv hav using fun b : A => P.codes j hj ↑b c (hcb b) a s
  classical
  have h4 : P.dt ≤ 1 := by
    have h5 : (1 : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
      nlinarith
    nlinarith [P.dt_le, P.dt_nonneg]
  let e₀ : ∀ b : A, E b := fun b => Classical.arbitrary (E b)
  refine ⟨∀ b : A, E b, inferInstance, fun e => ∏ b, p b (e b),
    fun e L => fiberVecOn π A fun b => v b (e b) (newEquiv A P.n₀ q j L b), e₀,
    fun b => if hb : b ∈ A then codeDensity (v ⟨b, hb⟩ (e₀ ⟨b, hb⟩)) else 1,
    fun e => prod_nonneg fun b _ => hp0 b (e b), ?_, fun e => ?_, fun L => ?_, fun b hb => ?_, ?_⟩
  · rw [← Fintype.prod_sum fun b e => p b e, prod_congr rfl fun b _ => hp1 b, prod_const_one]
  · exact hides_glue π P.Mg A (newEquiv A P.n₀ q j) (newEquiv_seed A P.n₀ q j) c (P.σ j) a s
      (fun x hx z => P.density (hc x hx) hj z) P.dt_nonneg h4 (fun b => v b (e b)) fun b => hv b (e b)
  · push_cast
    rw [average_fiberVecOn π (fun b e => (p b e : ℂ)) fun b e => v b e (newEquiv A P.n₀ q j L b)]
    simp only [hav]
    rw [fiberOpSub_productOp]
    congr 1
    exact glued_tileDens π P.Mg A (newEquiv A P.n₀ q j) (newEquiv_seed A P.n₀ q j) c (P.σ j) a s L
  · refine ⟨c, a, s, v ⟨b, hb⟩ (e₀ ⟨b, hb⟩), fun y => hc y (by rw [y.2]; exact hb),
      hv ⟨b, hb⟩ (e₀ ⟨b, hb⟩), ?_⟩
    simp only [dif_pos hb]
  · exact embed_codeDensity_glue π A (newEquiv A P.n₀ q j) (fun b => v b (e₀ b)) _
      fun b => by simp only [dif_pos b.2]

theorem trace_tileDens {j : ℕ} {c : V → Matrix (Fin q) (Fin q) ℂ} {b : 𝓑}
    (hc : ∀ y : {x // π x = b}, CenterOK P.τ (P.σ 9) j (c y) y) {i : ℕ} (hi : i ≤ 9)
    (a : V → Fin q × Fin q) (s : V → Fin (P.m + 2) → ZMod q) {R : Type*}
    (L : (Fin P.n₀ → ZMod q) × R) (y : {x // π x = b}) :
    trace (tileDens π P.Mg c (P.σ i) a s b L y) = 1 :=
  (P.density (hc y) hi _).2

end Setup

/-! ### The last stage -/

section Last
variable {𝓑 : Type} [Fintype 𝓑] [DecidableEq 𝓑] {L : ℕ} [NeZero L] {q : ℕ} [NeZero q]

/-- **The last stage (Section 18.6).** With no gates left, the code of a tile with no visits left is
resolved into the final input of the tile, by one weak change and one unitary on the tile for every seed. -/
theorem Setup.visitOK_final {π : Site L → 𝓑} (P : Setup (Site L) 𝓑 q π) {η : ℝ}
    (hη : 6 * ((q : ℝ) ^ 2 * P.dt) ≤ η)
    (b : 𝓑) {patch : Finset (Site L)} (hpatch : tileSites π {b} ⊆ patch) :
    Visits.VisitOK π η [] (P.Coded 0) P.Final ⟨{b}, ∅, patch⟩ := by
  intro l hl ρ hρ
  obtain rfl := List.sublist_nil.mp hl
  obtain ⟨c, a, s, v, hc, hv, hρb⟩ := hρ b (mem_singleton_self b)
  obtain ⟨B, Binv, U, hU, hBB, hBn, hcode⟩ := final_resolution P.dt_nonneg P.dt_le
    (fun L y => P.trace_tileDens hc (Nat.zero_le 9) a s L y) hv (P.site b)
  let Bg : (Fin P.n₀ → ZMod q) → Gate (Site L) q := fun l =>
    { supp := tileSites π {b}
      op := tileOp π b (B l)
      inv := tileOp π b (Binv l)
      supp_op := supportedOn_tileOp π b _
      supp_inv := supportedOn_tileOp π b _
      op_inv := by rw [tileOp_mul, (hBB l).1, tileOp_one]
      inv_op := by rw [tileOp_mul, (hBB l).2, tileOp_one] }
  have hU' : ∀ l, U l * (U l)ᴴ = 1 ∧ (U l)ᴴ * U l = 1 := fun l => by
    have := hU l
    rw [Unitary.mem_iff] at this
    exact ⟨this.2, this.1⟩
  let Wg : (Fin P.n₀ → ZMod q) → Gate (Site L) q := fun l =>
    { supp := tileSites π {b}
      op := tileOp π b (U l)
      inv := tileOp π b (U l)ᴴ
      supp_op := supportedOn_tileOp π b _
      supp_inv := supportedOn_tileOp π b _
      op_inv := by rw [tileOp_mul, (hU' l).1, tileOp_one]
      inv_op := by rw [tileOp_mul, (hU' l).2, tileOp_one] }
  refine ⟨Fin P.n₀ → ZMod q, inferInstance, fun _ => ((q : ℝ) ^ P.n₀)⁻¹, Bg, Wg,
    fun _ => fiberOp π (Function.update ρ b (P.finalDens b)), fun _ => by positivity,
    fun l => ⟨hpatch, ?_, hpatch, tileOp_mem_unitary π b (hU l)⟩, fun l => ?_, ?_⟩
  · refine (add_le_add (norm_tileOp_sub_one_le π b (B l)) (norm_tileOp_sub_one_le π b (Binv l))).trans
      ((hBn l).trans hη)
  · refine ⟨Function.update ρ b (P.finalDens b), fun b' hb' => ?_, fun b' hb' => ?_, ?_⟩
    · have hb'' : b' = b := mem_singleton.mp hb'
      subst hb''
      rw [Setup.Final, Function.update_self]
    · have hb'' : b' ≠ b := fun h => hb' (mem_singleton.mpr h)
      rw [Function.update_of_ne hb'']
    · simp [Visits.keep, wprod]
  · have e1 : wprod ([] : List (WGate L q)) = 1 := rfl
    rw [e1, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    have e2 : fiberOp π ρ = slot π ρ b (ρ b) := by
      rw [slot_apply, Function.update_eq_self]
    rw [e2, hρb, hcode, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_smul, slot_apply, ← tileOp_mul_mul π ρ b (B l * U l) (B l * U l), ← tileOp_mul]
    rfl

end Last

/-! ### Tiles of the torus -/

section TorusTiles
open TorusGeometry
variable {L n : ℕ} [NeZero L]

theorem cell_eq_iff (hn : 1 ≤ n) (x : Site L) (b : Fin n × Fin n) :
    Blocks.cell hn x = b ↔ tileIdx n x = ((b.1 : ℕ), (b.2 : ℕ)) := by
  simp [Blocks.cell, tileIdx, Prod.ext_iff, Fin.ext_iff]

theorem filter_cell_eq (hn : 1 ≤ n) (b : Fin n × Fin n) :
    (univ.filter fun x : Site L => Blocks.cell hn x = b) = tile L n ((b.1 : ℕ), (b.2 : ℕ)) := by
  ext x
  rw [mem_filter, mem_tile, cell_eq_iff]
  simp

theorem le_card_fiber_cell (hn : 1 ≤ n) (b : Fin n × Fin n) :
    (L / n) ^ 2 ≤ Fintype.card {x : Site L // Blocks.cell hn x = b} := by
  rw [Fintype.card_subtype, filter_cell_eq]
  exact le_card_tile hn (mem_tileIndices.mpr ⟨b.1.2, b.2.2⟩)

theorem card_fiber_cell_le (hn : 1 ≤ n) (b : Fin n × Fin n) :
    Fintype.card {x : Site L // Blocks.cell hn x = b} ≤ (L / n + 1) ^ 2 := by
  rw [Fintype.card_subtype, filter_cell_eq]
  exact card_tile_le hn _

/-- Every tile contains many sites of a set that meets every ball of radius `r`. -/
theorem card_storage (hn : 1 ≤ n) (b : Fin n × Fin n) {R : Finset (Site L)} {r : ℕ}
    (hR : ∀ x, ∃ y ∈ R, Site.dist x y ≤ r) :
    (L / n) ^ 2 ≤ #{x ∈ R | Blocks.cell hn x = b} * (2 * r + 1) ^ 2 + 4 * r * (L / n + 1) := by
  set T := tile L n ((b.1 : ℕ), (b.2 : ℕ)) with hTdef
  set Bd := {x ∈ T | ∃ y ∉ T, Site.dist x y ≤ r} with hBd
  have h1 := card_tile_boundary_le (L := L) hn ((b.1 : ℕ), (b.2 : ℕ)) r
  have h2 := le_card_tile (L := L) hn (k := ((b.1 : ℕ), (b.2 : ℕ)))
    (mem_tileIndices.mpr ⟨b.1.2, b.2.2⟩)
  set Bl := {x ∈ R | Blocks.cell hn x = b}.biUnion fun y => univ.filter fun x => Site.dist y x ≤ r
    with hBl
  have hsub : T ⊆ Bl ∪ Bd := by
    intro x hx
    by_cases hb : ∃ y ∉ T, Site.dist x y ≤ r
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hb⟩)
    · obtain ⟨y, hy, hxy⟩ := hR x
      have hyT : y ∈ T := by
        by_contra h
        exact hb ⟨y, h, hxy⟩
      refine mem_union_left _ (mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hy, ?_⟩, ?_⟩)
      · rw [cell_eq_iff]
        exact mem_tile.mp hyT
      · rw [mem_filter, Site.dist_comm]
        exact ⟨mem_univ _, hxy⟩
  calc (L / n) ^ 2 ≤ #T := h2
    _ ≤ #(Bl ∪ Bd) := card_le_card hsub
    _ ≤ #Bl + #Bd := card_union_le _ _
    _ ≤ #{x ∈ R | Blocks.cell hn x = b} * (2 * r + 1) ^ 2 + 4 * r * (L / n + 1) :=
        add_le_add (card_biUnion_le_card_mul _ _ _ fun y _ => Site.card_ball_le y r) h1

end TorusTiles

/-! ### The noisy input -/

section Noise
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {δ : ℝ}

omit [Fintype V] [NeZero q] in
theorem noisyDens_of_mem {w : Word V q} {R : Finset V} {x : V} (hx : x ∈ R) :
    noisyDens δ w R x = (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) := if_pos hx

omit [Fintype V] [NeZero q] in
theorem noisyDens_isHermitian (w : Word V q) (R : Finset V) (x : V) : (noisyDens δ w R x).IsHermitian := by
  rw [noisyDens]
  split_ifs
  · have e : (q : ℂ)⁻¹ = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact isHermitian_real_smul isHermitian_one _
  · refine (isHermitian_real_smul ?_ _).add (isHermitian_real_smul isHermitian_one _)
    rw [IsHermitian, conjTranspose_single, star_one]

omit [Fintype V] in
theorem trace_noisyDens (w : Word V q) (R : Finset V) (x : V) : trace (noisyDens δ w R x) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [noisyDens]
  split_ifs
  · rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hq]
  · rw [trace_add, trace_smul, trace_smul, trace_single_eq_same, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring

omit [NeZero q] in
theorem quad_single_nonneg (i : Fin q) (v : Fin q → ℂ) : 0 ≤ quad (Matrix.single i i (1 : ℂ)) v := by
  have e : quad (Matrix.single i i (1 : ℂ)) v = ‖v i‖ ^ 2 := by
    rw [quad]
    have h1 : Matrix.single i i (1 : ℂ) *ᵥ v = Pi.single i (v i) := by
      ext j
      simp only [mulVec, dotProduct, Matrix.single, of_apply, Pi.single_apply, eq_comm (a := j)]
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [h1, dotProduct_single, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [e]
  positivity

omit [Fintype V] in
/-- The noisy input is bounded below by `δ / q`. -/
theorem quad_noisyDens (hδ1 : δ ≤ 1) (w : Word V q) (R : Finset V) (x : V)
    (v : Fin q → ℂ) : δ / q * vnorm v ^ 2 ≤ quad (noisyDens δ w R x) v := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [noisyDens]
  split_ifs
  · have e : (q : ℂ)⁻¹ = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e, quad_real_smul, quad_one]
    have : δ / q ≤ (q : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hδ1
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · rw [quad_add, quad_real_smul, quad_real_smul, quad_one]
    have := quad_single_nonneg (w x) v
    have : 0 ≤ 1 - δ := by linarith
    nlinarith

end Noise

/-! ### The parameters -/

namespace Params

/-- The tiles have side at least `C3 C * X`. -/
def C3 (C : ℝ) : ℕ := ⌈C⌉₊ ^ 2

/-- The number of sites seen by the hiding codes. -/
def kOf (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊

/-- The number of digits of a label, with `X ^ 3 ≤ q ^ m ≤ q X ^ 3`. -/
def mOf (q X : ℕ) : ℕ := Nat.clog q (X ^ 3)

/-- A bound for the number of sites of a tile. -/
def tileBound (C : ℝ) (X : ℕ) : ℕ := (2 * C3 C * X) ^ 2

/-- The quantity of Eq. (450) for one tile. -/
def zOf (q : ℕ) (C : ℝ) (X : ℕ) : ℕ := (tileBound C X + 1) * q ^ (mOf q X + 2)

/-- The number of digits of a seed, Eq. (450). -/
def n0 (q : ℕ) (C : ℝ) (X : ℕ) : ℕ := kOf X * (Nat.log 2 (zOf q C X) + 1)

/-- The exponent of the hiding error. -/
def K0 (q : ℕ) : ℕ := 2000 * Nat.clog 2 q + 100

/-- The radius of the balls that contain a maximally mixed input spin. -/
def rOf (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 16 : ℝ)⌋₊

/-- The spread of the codes with nine visits left. -/
def sigma9 (q X : ℕ) (δ : ℝ) : ℝ := min (δ / (12 * q)) ((X : ℝ) ^ (K0 q + 4))⁻¹

/-- The spread of the codes with `j` visits left. -/
def sigma (q X : ℕ) (δ : ℝ) (j : ℕ) : ℝ := ((X : ℝ) ^ (20 * (9 - j)))⁻¹ * sigma9 q X δ

/-- The hiding error of the code of one tile. -/
def dtOf (q X : ℕ) : ℝ := ((X : ℝ) ^ (K0 q * (kOf X + 1)))⁻¹

theorem one_le_C3 {C : ℝ} (hC : 1 ≤ C) : 1 ≤ C3 C := by
  have : 1 ≤ ⌈C⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [Nat.ceil_eq_zero] at h
    linarith)
  exact Nat.one_le_pow _ _ this

theorem le_C3 {C : ℝ} (hC : 1 ≤ C) : C ^ 2 ≤ C3 C := by
  rw [C3]
  push_cast
  exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil C) 2

theorem mOf_bounds {q X : ℕ} (hq : 2 ≤ q) (hX : 2 ≤ X) :
    X ^ 3 ≤ q ^ mOf q X ∧ q ^ mOf q X ≤ q * X ^ 3 := by
  have hq1 : 1 < q := by omega
  have hX3 : 1 < X ^ 3 := Nat.one_lt_pow (by norm_num) (by omega)
  refine ⟨Nat.le_pow_clog hq1 _, ?_⟩
  have h1 := Nat.pow_pred_clog_lt_self hq1 hX3
  have h2 := Nat.clog_pos hq1 hX3
  have e : mOf q X = (Nat.clog q (X ^ 3)).pred + 1 := (Nat.succ_pred_eq_of_pos h2).symm
  rw [e, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left q h1.le

theorem two_mul_zOf_le {q X : ℕ} {C : ℝ} (hC : 1 ≤ C) (hq : 2 ≤ q) (hX : 2 ≤ X)
    (h : 10 * C3 C ^ 2 * q ^ 3 ≤ X ^ 3) : 2 * zOf q C X ≤ X ^ 8 := by
  have h1 := (mOf_bounds hq hX).2
  have hC3 := one_le_C3 hC
  have hX1 : 1 ≤ X := by omega
  have h2 : tileBound C X + 1 ≤ 5 * C3 C ^ 2 * X ^ 2 := by
    rw [tileBound]
    have : 1 ≤ C3 C ^ 2 * X ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  calc 2 * zOf q C X = 2 * ((tileBound C X + 1) * (q ^ 2 * q ^ mOf q X)) := by
        rw [zOf, pow_add, mul_comm (q ^ mOf q X)]
    _ ≤ 2 * ((5 * C3 C ^ 2 * X ^ 2) * (q ^ 2 * (q * X ^ 3))) := by gcongr
    _ = (10 * C3 C ^ 2 * q ^ 3) * X ^ 5 := by ring
    _ ≤ X ^ 3 * X ^ 5 := Nat.mul_le_mul_right _ h
    _ = X ^ 8 := by ring

theorem zOf_pos {q X : ℕ} {C : ℝ} (hq : 1 ≤ q) : 0 < zOf q C X := by
  rw [zOf]
  have : 0 < q ^ (mOf q X + 2) := pow_pos hq _
  positivity

theorem two_pow_n0_le {q X : ℕ} {C : ℝ} (hq : 1 ≤ q) (hz : 2 * zOf q C X ≤ X ^ 8) :
    2 ^ n0 q C X ≤ (X ^ 8) ^ kOf X := by
  have hz0 : zOf q C X ≠ 0 := (zOf_pos hq).ne'
  have h1 : 2 ^ (Nat.log 2 (zOf q C X) + 1) ≤ X ^ 8 := by
    rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hz0)).trans hz
  rw [n0, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h1 _

/-- The condition of Eq. (450) for the generators of the labels on a tile. -/
theorem smallUniform_cond {q X c : ℕ} {C : ℝ} (hc : c ≤ tileBound C X) (hk : 1 ≤ kOf X) :
    ((c + 1) * q ^ (mOf q X + 2)) ^ kOf X < 2 ^ n0 q C X := by
  have h1 : (c + 1) * q ^ (mOf q X + 2) ≤ zOf q C X := by
    rw [zOf]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 : zOf q C X < 2 ^ (Nat.log 2 (zOf q C X) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [n0, mul_comm (kOf X), pow_mul]
  exact Nat.pow_lt_pow_left (h1.trans_lt h2) (by omega)

/-- The messages are few compared with the hiding error. -/
theorem msg_bound_nat {q X : ℕ} {C : ℝ} (hq : 2 ≤ q) (hX : 2 ≤ X) (hqX : q ≤ X) (hXk : X ≤ kOf X)
    (hz : 2 * zOf q C X ≤ X ^ 8) {a j : ℕ} (ha : a ≤ 9) (hj : j ≤ 8) :
    q ^ (6 * kOf X) * 2 ^ a * (q ^ (a * n0 q C X * (j + 2) + a)) ^ 2 * X ^ X ≤
      X ^ (K0 q * (kOf X + 1)) := by
  set k := kOf X
  set n := n0 q C X
  set Q := Nat.clog 2 q
  have hX1 : 1 ≤ X := by omega
  have hqQ : q ≤ 2 ^ Q := Nat.le_pow_clog (by norm_num) q
  have hA : q ^ (2 * a * n * (j + 2)) ≤ X ^ (1440 * k * Q) := by
    calc q ^ (2 * a * n * (j + 2)) ≤ (2 ^ Q) ^ (2 * a * n * (j + 2)) := Nat.pow_le_pow_left hqQ _
      _ = (2 ^ n) ^ (Q * (2 * a * (j + 2))) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ ((X ^ 8) ^ k) ^ (Q * (2 * a * (j + 2))) :=
          Nat.pow_le_pow_left (two_pow_n0_le (by omega) hz) _
      _ = X ^ (8 * k * (Q * (2 * a * (j + 2)))) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ X ^ (1440 * k * Q) := by
          refine Nat.pow_le_pow_right hX1 ?_
          have h1 : 2 * a * (j + 2) ≤ 180 := by nlinarith
          calc 8 * k * (Q * (2 * a * (j + 2))) ≤ 8 * k * (Q * 180) := by gcongr
            _ = 1440 * k * Q := by ring
  have hB : q ^ (6 * k) * q ^ (2 * a) ≤ X ^ (6 * k + 18) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_left hqX _).trans (Nat.pow_le_pow_right hX1 (by omega))
  have hC : 2 ^ a ≤ X ^ 9 := (Nat.pow_le_pow_left hX _).trans (Nat.pow_le_pow_right hX1 ha)
  have hD : X ^ X ≤ X ^ k := Nat.pow_le_pow_right hX1 hXk
  have e : (q ^ (a * n * (j + 2) + a)) ^ 2 = q ^ (2 * a * n * (j + 2)) * q ^ (2 * a) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  calc q ^ (6 * k) * 2 ^ a * (q ^ (a * n * (j + 2) + a)) ^ 2 * X ^ X =
        q ^ (2 * a * n * (j + 2)) * (q ^ (6 * k) * q ^ (2 * a)) * 2 ^ a * X ^ X := by rw [e]; ring
    _ ≤ X ^ (1440 * k * Q) * X ^ (6 * k + 18) * X ^ 9 * X ^ k := by gcongr
    _ = X ^ (1440 * k * Q + 7 * k + 27) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ X ^ (K0 q * (k + 1)) := by
        refine Nat.pow_le_pow_right hX1 ?_
        rw [K0]
        nlinarith

theorem exp_neg_mul_log (X : ℕ) (hX : 1 ≤ X) :
    Real.exp (-((X : ℝ) * Real.log X)) = (((X : ℝ) ^ X))⁻¹ := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hX0]

/-- A natural number bound against the hiding error, in real numbers. -/
theorem le_exp_of_nat {X N : ℕ} {q : ℕ} (hX : 1 ≤ X) (h : N * X ^ X ≤ X ^ (K0 q * (kOf X + 1))) :
    (N : ℝ) * dtOf q X ≤ Real.exp (-((X : ℝ) * Real.log X)) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (N : ℝ) * (X : ℝ) ^ X ≤ (X : ℝ) ^ (K0 q * (kOf X + 1)) := by exact_mod_cast h
  rw [exp_neg_mul_log X hX, dtOf, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact h1

theorem msg_bound {q X : ℕ} {C : ℝ} (hq : 2 ≤ q) (hX : 2 ≤ X) (hqX : q ≤ X) (hXk : X ≤ kOf X)
    (hz : 2 * zOf q C X ≤ X ^ 8) {a j : ℕ} (ha : a ≤ 9) (hj : j ≤ 8) :
    (q : ℝ) ^ (2 * kOf X) * 2 ^ a * dtOf q X * (q : ℝ) ^ (4 * kOf X) *
        ((q : ℝ) ^ (a * n0 q C X * (j + 2) + a)) ^ 2 ≤ Real.exp (-((X : ℝ) * Real.log X)) := by
  have h := le_exp_of_nat (by omega) (msg_bound_nat hq hX hqX hXk hz ha hj)
  push_cast at h
  calc (q : ℝ) ^ (2 * kOf X) * 2 ^ a * dtOf q X * (q : ℝ) ^ (4 * kOf X) *
        ((q : ℝ) ^ (a * n0 q C X * (j + 2) + a)) ^ 2 =
        (q : ℝ) ^ (6 * kOf X) * 2 ^ a * ((q : ℝ) ^ (a * n0 q C X * (j + 2) + a)) ^ 2 * dtOf q X := by
        rw [show 6 * kOf X = 2 * kOf X + 4 * kOf X by ring, pow_add]; ring
    _ ≤ _ := h

theorem dt_bound {q X : ℕ} (hX : 2 ≤ X) (hqX : q ≤ X) (hXk : X ≤ kOf X) :
    6 * ((q : ℝ) ^ 2 * dtOf q X) ≤ Real.exp (-((X : ℝ) * Real.log X)) := by
  have hX1 : 1 ≤ X := by omega
  have h : (6 * q ^ 2) * X ^ X ≤ X ^ (K0 q * (kOf X + 1)) := by
    have h6 : 6 ≤ X ^ 3 := by
      calc 6 ≤ 2 ^ 3 := by norm_num
        _ ≤ X ^ 3 := Nat.pow_le_pow_left hX 3
    calc 6 * q ^ 2 * X ^ X ≤ X ^ 3 * X ^ 2 * X ^ kOf X :=
          Nat.mul_le_mul (Nat.mul_le_mul h6 (Nat.pow_le_pow_left hqX 2)) (Nat.pow_le_pow_right hX1 hXk)
      _ = X ^ (kOf X + 5) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ (K0 q * (kOf X + 1)) := by
          refine Nat.pow_le_pow_right hX1 ?_
          rw [K0]
          nlinarith
  have h1 := le_exp_of_nat (q := q) hX1 h
  push_cast at h1
  calc 6 * ((q : ℝ) ^ 2 * dtOf q X) = 6 * (q : ℝ) ^ 2 * dtOf q X := by ring
    _ ≤ _ := h1

theorem dtOf_nonneg (q X : ℕ) : 0 ≤ dtOf q X := by
  rw [dtOf]
  positivity

/-! #### The spreads -/

section Spreads
variable {q X : ℕ} {δ : ℝ}

theorem sigma9_pos (hq : 1 ≤ q) (hX : 1 ≤ X) (hδ : 0 < δ) : 0 < sigma9 q X δ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  exact lt_min (by positivity) (by positivity)

theorem sigma_nine : sigma q X δ 9 = sigma9 q X δ := by simp [sigma]

theorem sigma_pos (hq : 1 ≤ q) (hX : 1 ≤ X) (hδ : 0 < δ) (j : ℕ) : 0 < sigma q X δ j := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rw [sigma]
  exact mul_pos (by positivity) (sigma9_pos hq hX hδ)

theorem sigma_le_nine (hq : 1 ≤ q) (hX : 1 ≤ X) (hδ : 0 < δ) (j : ℕ) :
    sigma q X δ j ≤ sigma q X δ 9 := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  rw [sigma_nine, sigma]
  refine mul_le_of_le_one_left (sigma9_pos hq hX hδ).le (inv_le_one_of_one_le₀ (one_le_pow₀ hX1))

theorem sigma_succ {j : ℕ} (hj : j < 9) :
    sigma q X δ j = ((X : ℝ) ^ 20)⁻¹ * sigma q X δ (j + 1) := by
  rw [sigma, sigma, ← mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  omega

theorem sigma9_le_delta : sigma9 q X δ ≤ δ / (12 * q) := min_le_left _ _

theorem sigma9_le_pow : sigma9 q X δ ≤ ((X : ℝ) ^ (K0 q + 4))⁻¹ := min_le_right _ _

theorem sigma9_le_one (hX : 1 ≤ X) : sigma9 q X δ ≤ 1 := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact sigma9_le_pow.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hX1))

/-- The spreads are not too small: `log (1 / σ j) ≤ X ^ (1 / 10)`. -/
theorem log_inv_sigma_le (hq : 1 ≤ q) (hX : 1 ≤ X) (hδ0 : Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ)) ≤ δ)
    (hδ1 : δ ≤ 1) {j : ℕ} (hj : j ≤ 9)
    (h : ((K0 q + 184 : ℕ) : ℝ) * Real.log X + Real.log (12 * q) + (X : ℝ) ^ (1 / 20 : ℝ) ≤
      (X : ℝ) ^ (1 / 10 : ℝ)) :
    Real.log (sigma q X δ j)⁻¹ ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  have hδ : 0 < δ := (Real.exp_pos _).trans_le hδ0
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hσ := sigma_pos hq hX hδ j
  -- a lower bound for the spread
  have h1 : δ / (12 * q) * ((X : ℝ) ^ (K0 q + 4))⁻¹ ≤ sigma9 q X δ := by
    refine le_min ?_ ?_
    · exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hX1))
    · refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
  have h2 : δ / (12 * q * (X : ℝ) ^ (K0 q + 184)) ≤ sigma q X δ j := by
    rw [sigma]
    have h3 : ((X : ℝ) ^ 180)⁻¹ ≤ ((X : ℝ) ^ (20 * (9 - j)))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 (by omega))
    calc δ / (12 * q * (X : ℝ) ^ (K0 q + 184)) =
          ((X : ℝ) ^ 180)⁻¹ * (δ / (12 * q) * ((X : ℝ) ^ (K0 q + 4))⁻¹) := by
          rw [show K0 q + 184 = (K0 q + 4) + 180 by ring, pow_add]
          field_simp
      _ ≤ ((X : ℝ) ^ (20 * (9 - j)))⁻¹ * sigma9 q X δ :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
  have h4 : (sigma q X δ j)⁻¹ ≤ 12 * q * (X : ℝ) ^ (K0 q + 184) / δ := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h2
  have h5 : -Real.log δ ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hδ0
    rw [Real.log_exp] at this
    linarith
  calc Real.log (sigma q X δ j)⁻¹ ≤ Real.log (12 * q * (X : ℝ) ^ (K0 q + 184) / δ) :=
        Real.log_le_log (by positivity) h4
    _ = Real.log (12 * q) + ((K0 q + 184 : ℕ) : ℝ) * Real.log X - Real.log δ := by
        rw [Real.log_div (by positivity) hδ.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_pow]
    _ ≤ _ := by linarith

end Spreads

/-! #### Large lengths -/

section Eventually
open Filter Topology

theorem ev_mul_rpow_le (A : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, A * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (max A 0),
    eventually_gt_atTop 0] with x h1 h2
  have h3 : x ^ b = x ^ (b - a) * x ^ a := by
    rw [← Real.rpow_add h2]; ring_nf
  rw [h3]
  have h4 : 0 ≤ x ^ a := Real.rpow_nonneg h2.le a
  nlinarith [le_max_left A 0]

theorem ev_mul_log_le (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, A * Real.log x ≤ x ^ b := by
  have h := (isLittleO_log_rpow_atTop hb).def (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 1] with x h1 h2
  have h3 : 0 ≤ Real.log x := Real.log_nonneg h2.le
  have h4 : 0 ≤ x ^ b := Real.rpow_nonneg (by linarith) b
  rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg h4] at h1
  have h5 : A * Real.log x ≤ |A| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self A) h3
  have h6 : |A| * Real.log x ≤ |A| * (1 / (|A| + 1) * x ^ b) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
  have h7 : |A| * (1 / (|A| + 1) * x ^ b) ≤ x ^ b := by
    rw [← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left h4 ((div_le_one (by positivity)).mpr (by linarith))
  linarith

theorem ev_const_le_rpow (A : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, A ≤ x ^ b :=
  (tendsto_rpow_atTop hb).eventually_ge_atTop A

end Eventually

theorem tileBound_succ_le {C : ℝ} (hC : 1 ≤ C) {X : ℕ} (hX : 1 ≤ X) :
    tileBound C X + 1 ≤ 5 * C3 C ^ 2 * X ^ 2 := by
  rw [tileBound]
  have : 1 ≤ C3 C ^ 2 * X ^ 2 := Nat.one_le_iff_ne_zero.mpr (by
    have := one_le_C3 hC
    positivity)
  nlinarith

/-- The numerical facts used to build the codes on the tiles, for the constants `c₀ C₀` of the hiding
codes. -/
structure Nums (q : ℕ) (C c₀ C₀ : ℝ) (X : ℕ) : Prop where
  two_le : 2 ≤ X
  q_le : q ≤ X
  k_ge : X ≤ kOf X
  big1 : 10 * C3 C ^ 2 * q ^ 3 ≤ X ^ 3
  big2 : 8 * rOf X + 8 ≤ X
  big3 : 40 * C₀ * (C3 C : ℝ) ^ 2 ≤ (X : ℝ) ^ 2
  rate : (kOf X : ℝ) * Real.log (tileBound C X + 1) + (10 * n0 q C X + 1) * Real.log q ≤
    c₀ * ((X : ℝ) ^ 2 / (2 * (2 * rOf X + 1) ^ 2))
  logσ : ((K0 q + 184 : ℕ) : ℝ) * Real.log X + Real.log (12 * q) + (X : ℝ) ^ (1 / 20 : ℝ) ≤
    (X : ℝ) ^ (1 / 10 : ℝ)

open Filter in
theorem eventually_nums (q : ℕ) (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (C₀ : ℝ) :
    ∀ᶠ X : ℕ in atTop, Nums q C c₀ C₀ X := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hC3 : (1 : ℝ) ≤ C3 C := by exact_mod_cast one_le_C3 hC
  set A₁ : ℝ := Real.log (5 * (C3 C : ℝ) ^ 2) + 11 * Real.log q with hA₁
  set A₂ : ℝ := 2 + 80 * Real.log q / Real.log 2 with hA₂
  have e1 : ∀ᶠ x : ℝ in atTop, 36 * A₁ / c₀ ≤ x ^ (3 / 8 : ℝ) :=
    ev_const_le_rpow _ (by norm_num)
  have e2 : ∀ᶠ x : ℝ in atTop, 36 * A₂ / c₀ * Real.log x ≤ x ^ (3 / 8 : ℝ) :=
    ev_mul_log_le _ (by norm_num)
  have e3 : ∀ᶠ x : ℝ in atTop, 16 * x ^ (1 / 16 : ℝ) ≤ x ^ (1 : ℝ) :=
    ev_mul_rpow_le 16 (by norm_num)
  have e4 : ∀ᶠ x : ℝ in atTop, 3 * ((K0 q + 184 : ℕ) : ℝ) * Real.log x ≤ x ^ (1 / 10 : ℝ) :=
    ev_mul_log_le _ (by norm_num)
  have e5 : ∀ᶠ x : ℝ in atTop, 3 * Real.log (12 * q) ≤ x ^ (1 / 10 : ℝ) :=
    ev_const_le_rpow _ (by norm_num)
  have e6 : ∀ᶠ x : ℝ in atTop, 3 * x ^ (1 / 20 : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
    ev_mul_rpow_le 3 (by norm_num)
  have e7 : ∀ᶠ x : ℝ in atTop, 40 * C₀ * (C3 C : ℝ) ^ 2 ≤ x ^ 2 :=
    (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop _
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hN.eventually e1, hN.eventually e2, hN.eventually e3, hN.eventually e4,
    hN.eventually e5, hN.eventually e6, hN.eventually e7,
    eventually_ge_atTop (max (max 16 q) (10 * C3 C ^ 2 * q ^ 3))] with X h1 h2 h3 h4 h5 h6 h7 hX
  have hX16 : 16 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hqX : q ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXb : 10 * C3 C ^ 2 * q ^ 3 ≤ X := (le_max_right _ _).trans hX
  have hX2 : 2 ≤ X := by omega
  have hx16 : (16 : ℝ) ≤ X := by exact_mod_cast hX16
  have hx0 : (0 : ℝ) < X := by linarith
  have hx1 : (1 : ℝ) ≤ X := by linarith
  -- the powers of `X`
  have hk : (kOf X : ℝ) ≤ (X : ℝ) ^ (3 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hr : (rOf X : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hx116 : 1 ≤ (X : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hx32 : 1 ≤ (X : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hxr1 : (X : ℝ) ^ (1 : ℝ) = X := Real.rpow_one _
  have hk_ge : X ≤ kOf X := by
    refine Nat.le_floor ?_
    calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := hxr1.symm
      _ ≤ (X : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hbig1 : 10 * C3 C ^ 2 * q ^ 3 ≤ X ^ 3 :=
    hXb.trans (Nat.le_self_pow (by norm_num) X)
  refine ⟨hX2, hqX, hk_ge, hbig1, ?_, h7, ?_, ?_⟩
  · -- the balls fit in the tiles
    have : ((8 * rOf X + 8 : ℕ) : ℝ) ≤ X := by
      rw [hxr1] at h3
      push_cast
      linarith
    exact_mod_cast this
  · -- the rate of the hiding codes
    have hz := two_mul_zOf_le hC hq hX2 hbig1
    -- the number of digits of a seed
    have hlog : (Nat.log 2 (zOf q C X) : ℝ) ≤ 8 * Real.log X / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      have h8 : ((2 ^ Nat.log 2 (zOf q C X) : ℕ) : ℝ) ≤ ((X ^ 8 : ℕ) : ℝ) := by
        have := Nat.pow_log_le_self 2 (zOf_pos (C := C) (X := X) (by omega : 1 ≤ q)).ne'
        exact_mod_cast this.trans (by omega)
      push_cast at h8
      have := Real.log_le_log (by positivity) h8
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    have hn0 : (n0 q C X : ℝ) ≤ (X : ℝ) ^ (3 / 2 : ℝ) * (8 * Real.log X / Real.log 2 + 1) := by
      rw [n0]
      push_cast
      exact mul_le_mul hk (by linarith) (by positivity) (by positivity)
    have hlt : Real.log (tileBound C X + 1) ≤ Real.log (5 * (C3 C : ℝ) ^ 2) + 2 * Real.log X := by
      have h9 : ((tileBound C X + 1 : ℕ) : ℝ) ≤ ((5 * C3 C ^ 2 * X ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast tileBound_succ_le hC (by omega : 1 ≤ X)
      push_cast at h9
      have := Real.log_le_log (by positivity) h9
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
      push_cast at this
      linarith
    have hlx : 0 ≤ Real.log X := Real.log_nonneg hx1
    have hlt' : 0 ≤ Real.log (tileBound C X + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ tileBound C X := by positivity
      linarith)
    have i1 : (kOf X : ℝ) * Real.log (tileBound C X + 1) ≤
        (X : ℝ) ^ (3 / 2 : ℝ) * (Real.log (5 * (C3 C : ℝ) ^ 2) + 2 * Real.log X) :=
      mul_le_mul hk hlt hlt' (by positivity)
    have i2 : (10 * (n0 q C X : ℝ) + 1) * Real.log q ≤
        (10 * ((X : ℝ) ^ (3 / 2 : ℝ) * (8 * Real.log X / Real.log 2 + 1)) + (X : ℝ) ^ (3 / 2 : ℝ)) *
          Real.log q :=
      mul_le_mul_of_nonneg_right (by linarith) hlq
    have e8 : (X : ℝ) ^ (3 / 2 : ℝ) * (A₁ + A₂ * Real.log X) =
        (X : ℝ) ^ (3 / 2 : ℝ) * (Real.log (5 * (C3 C : ℝ) ^ 2) + 2 * Real.log X) +
          (10 * ((X : ℝ) ^ (3 / 2 : ℝ) * (8 * Real.log X / Real.log 2 + 1)) + (X : ℝ) ^ (3 / 2 : ℝ)) *
            Real.log q := by
      rw [hA₁, hA₂]
      field_simp
      ring
    have hL : (kOf X : ℝ) * Real.log (tileBound C X + 1) + (10 * n0 q C X + 1) * Real.log q ≤
        (X : ℝ) ^ (3 / 2 : ℝ) * (A₁ + A₂ * Real.log X) := by
      rw [e8]
      linarith
    have hA0 : 0 ≤ A₁ + A₂ * Real.log X := by
      have : 0 ≤ A₁ := by
        rw [hA₁]
        have : 0 ≤ Real.log (5 * (C3 C : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
        positivity
      have : 0 ≤ A₂ := by rw [hA₂]; positivity
      positivity
    have hr2 : 2 * ((2 * rOf X + 1 : ℝ)) ^ 2 ≤ 18 * (X : ℝ) ^ (1 / 8 : ℝ) := by
      have h10 : (2 * rOf X + 1 : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 16 : ℝ) := by linarith
      have h11 : ((X : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have h12 := pow_le_pow_left₀ (by positivity) h10 2
      rw [mul_pow, h11] at h12
      linarith
    have hsum : 18 * (A₁ + A₂ * Real.log X) ≤ c₀ * (X : ℝ) ^ (3 / 8 : ℝ) := by
      rw [div_le_iff₀ hc₀] at h1
      have h14 : 36 * A₂ / c₀ * Real.log X = 36 * A₂ * Real.log X / c₀ := by ring
      rw [h14, div_le_iff₀ hc₀] at h2
      linarith
    have hpow : (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) =
        (X : ℝ) ^ 2 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    have hR : (X : ℝ) ^ (3 / 2 : ℝ) * (A₁ + A₂ * Real.log X) ≤
        c₀ * ((X : ℝ) ^ 2 / (2 * (2 * rOf X + 1) ^ 2)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc (X : ℝ) ^ (3 / 2 : ℝ) * (A₁ + A₂ * Real.log X) * (2 * (2 * rOf X + 1) ^ 2) ≤
            (X : ℝ) ^ (3 / 2 : ℝ) * (A₁ + A₂ * Real.log X) * (18 * (X : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) * (18 * (A₁ + A₂ * Real.log X)) := by
            ring
        _ ≤ (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) * (c₀ * (X : ℝ) ^ (3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = c₀ * (X : ℝ) ^ 2 := by rw [← hpow]; ring
    exact hL.trans hR
  · -- the spreads
    push_cast at h4 ⊢
    linarith

end Params

/-! ### The setup of one change of scale -/

open Params in
/-- **The codes on the tiles exist.** For tiles of side between `C3 C X` and `2 C3 C X`, a noisy input
with noise `δ ≥ exp (-X ^ (1/20))` and maximally mixed spins in every ball of radius `X ^ (1/16)`, the
generators of Lemma 28, the spreads and the hiding codes of `exists_hiding_code` can be chosen for all
large `X`. The hiding error is so small that the messages of nine tiles are few against it, and the
spreads obey the bounds of the local replacement. -/
theorem exists_setup (q : ℕ) [NeZero q] (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) :
    ∃ X₀ : ℕ, ∀ {L X n : ℕ} [NeZero L] (hn : 1 ≤ n), X₀ ≤ X → C3 C * X ≤ L / n →
      L / n + 1 ≤ 2 * (C3 C * X) →
      ∀ (w : Word (Site L) q) (R : Finset (Site L)) (δ : ℝ),
      Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ)) ≤ δ →
      δ ≤ 1 → (∀ x, ∃ r ∈ R, (Site.dist x r : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ)) →
      ∃ P : Setup (Site L) (Fin n × Fin n) q (Blocks.cell hn), P.τ = noisyDens δ w R ∧
        P.k = ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ ∧ (X : ℝ) ^ 3 ≤ (q : ℝ) ^ P.m ∧
        (q : ℝ) ^ P.m ≤ (X : ℝ) ^ 5 ∧
        (∀ j < 9, P.σ j = ((X : ℝ) ^ 20)⁻¹ * P.σ (j + 1)) ∧
        (∀ j ≤ 9, Real.log (P.σ j)⁻¹ ≤ (X : ℝ) ^ (1 / 10 : ℝ)) ∧ P.σ 9 ≤ 1 ∧
        (∀ a ≤ 9, ∀ j ≤ 8, (q : ℝ) ^ (2 * P.k) * 2 ^ a * P.dt * (q : ℝ) ^ (4 * P.k) *
          ((q : ℝ) ^ (a * P.n₀ * (j + 2) + a)) ^ 2 ≤ Real.exp (-((X : ℝ) * Real.log X))) ∧
        6 * ((q : ℝ) ^ 2 * P.dt) ≤ Real.exp (-((X : ℝ) * Real.log X)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := exists_hiding_code q hq
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (eventually_nums q hq hC hc₀ C₀)
  refine ⟨X₀, fun {L X n} _ hn hX hL1 hL2 w R δ hδ0 hδ1 hR => ?_⟩
  have hN := hX₀ X hX
  have hX2 := hN.two_le
  have hX1 : 1 ≤ X := by omega
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hq1 : 1 ≤ q := by omega
  have hδ : 0 < δ := (Real.exp_pos _).trans_le hδ0
  have hk1 : 1 ≤ kOf X := hX1.trans hN.k_ge
  have hz := two_mul_zOf_le hC hq hX2 hN.big1
  have hC3 := one_le_C3 hC
  -- the tiles
  set π := Blocks.cell (L := L) hn with hπ
  have hcard : ∀ b, Fintype.card {x // π x = b} ≤ tileBound C X := fun b =>
    (card_fiber_cell_le hn b).trans (by rw [tileBound]; exact Nat.pow_le_pow_left (by linarith) 2)
  -- the generators of the labels
  have hMg : ∀ b, ∃ M : {x // π x = b} → Matrix (Fin (mOf q X + 2)) (Fin (n0 q C X)) (ZMod q),
      SmallUniform (kOf X) M := fun b => exists_smallUniform (by
        rw [Fintype.card_fin]
        exact smallUniform_cond (hcard b) hk1)
  choose Mgb hMgb using hMg
  let Mg : Site L → Matrix (Fin (mOf q X + 2)) (Fin (n0 q C X)) (ZMod q) := fun x => Mgb (π x) ⟨x, rfl⟩
  have hsu : ∀ b, SmallUniform (kOf X) fun y : {x // π x = b} => Mg y := by
    intro b
    have e : (fun y : {x // π x = b} => Mg y) = Mgb b := by
      funext y
      obtain ⟨y, rfl⟩ := y
      rfl
    rw [e]
    exact hMgb b
  -- a site in every tile
  have hne : ∀ b, Nonempty {x // π x = b} := fun b => by
    rw [← Fintype.card_pos_iff]
    have h1 : (L / n) ^ 2 ≤ Fintype.card {x // π x = b} := le_card_fiber_cell (L := L) hn b
    have h2 : 1 ≤ L / n := (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans hL1
    have h3 : 1 ≤ (L / n) ^ 2 := Nat.one_le_pow _ _ h2
    omega
  -- the spreads and the input
  set σ := sigma q X δ with hσ
  set τ := noisyDens δ w R with hτ
  have hσ9 : σ 9 ≤ δ / (12 * q) := by rw [hσ, sigma_nine]; exact sigma9_le_delta
  have hσpos : ∀ j, 0 < σ j := sigma_pos hq1 hX1 hδ
  have hτge : ∀ x v, 12 * σ 9 * vnorm v ^ 2 ≤ quad (τ x) v := fun x v => by
    have h1 := quad_noisyDens hδ1 w R x v
    have h2 : 12 * σ 9 ≤ δ / q := by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have := hσ9
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hq0]
      linarith
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
  -- the numbers for the hiding codes
  have hdt : 6 * ((q : ℝ) ^ 2 * dtOf q X) ≤ Real.exp (-((X : ℝ) * Real.log X)) :=
    dt_bound hX2 hN.q_le hN.k_ge
  have hexp1 : Real.exp (-((X : ℝ) * Real.log X)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.log_nonneg hX1'
    nlinarith
  have hpowK : ((X : ℝ) ^ K0 q)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (X : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) h2 1
      _ ≤ (X : ℝ) ^ K0 q := pow_le_pow_right₀ hX1' (by rw [K0]; omega)
  have hstore : ∀ b, (X : ℝ) ^ 2 / (2 * (2 * rOf X + 1) ^ 2) ≤ #(R.subtype fun x => π x = b) := by
    intro b
    have hR' : ∀ x, ∃ y ∈ R, Site.dist x y ≤ rOf X := fun x => by
      obtain ⟨y, hy, hxy⟩ := hR x
      exact ⟨y, hy, Nat.le_floor hxy⟩
    have h1 := card_storage hn b hR'
    rw [card_subtype]
    have hs : X ≤ L / n := (Nat.le_mul_of_pos_left X (by omega)).trans hL1
    have h2 : 8 * rOf X + 8 ≤ L / n := hN.big2.trans hs
    have h3 : 2 * (4 * rOf X * (L / n + 1)) ≤ (L / n) ^ 2 := by nlinarith
    have h4 : X ^ 2 ≤ 2 * (#{x ∈ R | Blocks.cell hn x = b} * (2 * rOf X + 1) ^ 2) := by
      have := Nat.pow_le_pow_left hs 2
      omega
    have h5 : ((X : ℝ)) ^ 2 ≤ 2 * (#{x ∈ R | Blocks.cell hn x = b} * (2 * rOf X + 1) ^ 2 : ℕ) := by
      exact_mod_cast h4
    push_cast at h5
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the hiding codes on the tiles
  have hcodes : ∀ j ≤ 9, ∀ (b : Fin n × Fin n) (c : Site L → Matrix (Fin q) (Fin q) ℂ),
      (∀ y : {x // π x = b}, CenterOK τ (σ 9) j (c y) y) →
      ∀ (a : Site L → Fin q × Fin q) (s : Site L → Fin (mOf q X + 2) → ZMod q),
      ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (p : E → ℝ)
        (v : E → TileMsg (n0 q C X) q j → Word {x // π x = b} q → ℂ),
        (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
        (∀ e, Hides (kOf X) (dtOf q X) (tileDens π Mg c (σ j) a s b) (v e)) ∧
        ∀ L, ∑ e, (p e : ℂ) • vecMulVec (v e L) (star (v e L)) =
          productOp (tileDens π Mg c (σ j) a s b L) := by
    intro j hj b c hc a s
    set U := R.subtype fun x => π x = b with hU
    have hUcard : #U ≤ tileBound C X := (card_le_univ U).trans (hcard b)
    have hσj : σ j ≤ σ 9 := sigma_le_nine hq1 hX1 hδ j
    have hdens : ∀ (Lm : TileMsg (n0 q C X) q j) (y : {x // π x = b}),
        (tileDens π Mg c (σ j) a s b Lm y).PosSemidef ∧ trace (tileDens π Mg c (σ j) a s b Lm y) = 1 :=
      fun Lm y => labelled_density (hc y) (hτge y) (hσpos j).le hσj _
    have hε : ∀ (Lm : TileMsg (n0 q C X) q j), ∀ y ∈ U,
        ‖tileDens π Mg c (σ j) a s b Lm y - (q : ℂ)⁻¹ • 1‖ ≤ 10 * σ 9 := by
      intro Lm y hy
      have hyR : (y : Site L) ∈ R := mem_subtype.mp hy
      have e : tileDens π Mg c (σ j) a s b Lm y - (q : ℂ)⁻¹ • 1 =
          (c y - τ y) + (σ j : ℂ) • ProductLaws.simplex
            (shortLabel (fun y : {x // π x = b} => Mg y) (fun y => a y) Lm.1 (fun y => s y) y) := by
        rw [hτ, noisyDens_of_mem hyR, tileDens, labelled]
        abel
      rw [e]
      have h1 := (hc y).2.2
      have h2 : ((9 - j : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.sub_le 9 j
      have h3 : 0 ≤ σ 9 := (hσpos 9).le
      have h4 : ‖(σ j : ℂ) • ProductLaws.simplex
          (shortLabel (fun y : {x // π x = b} => Mg y) (fun y => a y) Lm.1 (fun y => s y) y)‖ ≤
            σ 9 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσpos j).le]
        exact (mul_le_of_le_one_right (hσpos j).le (ProductLaws.norm_simplex_le _)).trans hσj
      calc _ ≤ ‖c y - τ y‖ + _ := norm_add_le _ _
        _ ≤ ((9 - j : ℕ) : ℝ) * σ 9 + σ 9 := add_le_add h1 h4
        _ ≤ 10 * σ 9 := by nlinarith
    -- the hiding error
    have hsmall : C₀ * #U * (10 * σ 9) ≤ ((X : ℝ) ^ K0 q)⁻¹ := by
      have h1 : σ 9 ≤ ((X : ℝ) ^ (K0 q + 4))⁻¹ := by rw [hσ, sigma_nine]; exact sigma9_le_pow
      have h2 : (#U : ℝ) ≤ 4 * (C3 C : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
        have : ((#U : ℕ) : ℝ) ≤ (tileBound C X : ℝ) := by exact_mod_cast hUcard
        rw [tileBound] at this
        push_cast at this
        linarith
      have h3 := hN.big3
      have hX0 : (0 : ℝ) < X := by linarith
      have h9 := hσpos 9
      calc C₀ * #U * (10 * σ 9) ≤
            C₀ * (4 * (C3 C : ℝ) ^ 2 * (X : ℝ) ^ 2) * (10 * ((X : ℝ) ^ (K0 q + 4))⁻¹) := by
            gcongr
        _ = (40 * C₀ * (C3 C : ℝ) ^ 2) * (X : ℝ) ^ 2 * ((X : ℝ) ^ (K0 q + 4))⁻¹ := by ring
        _ ≤ (X : ℝ) ^ 2 * (X : ℝ) ^ 2 * ((X : ℝ) ^ (K0 q + 4))⁻¹ := by gcongr
        _ = ((X : ℝ) ^ K0 q)⁻¹ := by
            rw [pow_add]
            field_simp
    have hrate : (kOf X : ℝ) * Real.log (Fintype.card {x // π x = b} + 1) +
        Real.log (Fintype.card (TileMsg (n0 q C X) q j)) ≤ c₀ * #U := by
      have h1 : Real.log (Fintype.card {x // π x = b} + 1) ≤ Real.log (tileBound C X + 1) := by
        refine Real.log_le_log (by positivity) ?_
        have : (Fintype.card {x // π x = b} : ℝ) ≤ tileBound C X := by exact_mod_cast hcard b
        linarith
      have h2 : Real.log (Fintype.card (TileMsg (n0 q C X) q j)) ≤ (10 * n0 q C X + 1) * Real.log q := by
        have e : Fintype.card (TileMsg (n0 q C X) q j) = q ^ (n0 q C X * (j + 1) + 1) := by
          simp only [TileMsg, Msg, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
        rw [e]
        push_cast
        rw [Real.log_pow]
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hq1))
        have : n0 q C X * (j + 1) + 1 ≤ 10 * n0 q C X + 1 := by nlinarith
        exact_mod_cast this
      have h3 := hN.rate
      have h4 := mul_le_mul_of_nonneg_left (hstore b) hc₀.le
      have h5 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (kOf X))
      linarith
    obtain ⟨E, hE, hEn, p, v, hp0, hp1, hv, hav⟩ := H U (kOf X) (10 * σ 9)
      (tileDens π Mg c (σ j) a s b) hdens (by linarith [hσpos 9]) hε
      (hsmall.trans hpowK) hrate
    refine ⟨E, hE, hEn, p, v, hp0, hp1, fun e => (hv e).mono ?_, hav⟩
    calc (C₀ * #U * (10 * σ 9)) ^ (kOf X + 1) ≤ (((X : ℝ) ^ K0 q)⁻¹) ^ (kOf X + 1) :=
          pow_le_pow_left₀ (by have := hσpos 9; positivity) hsmall _
      _ = dtOf q X := by rw [inv_pow, ← pow_mul, dtOf]
  refine ⟨⟨fun b => Classical.choice (hne b), kOf X, mOf q X, n0 q C X, Mg, τ, σ, dtOf q X, hsu,
    fun x => noisyDens_isHermitian w R x, fun x => trace_noisyDens w R x, hτge, hσpos,
    fun j _ => sigma_le_nine hq1 hX1 hδ j, dtOf_nonneg q X, ?_, hcodes⟩,
    rfl, rfl, ?_, ?_, fun j hj => sigma_succ hj, fun j hj => ?_, ?_,
    fun a ha j hj => msg_bound hq hX2 hN.q_le hN.k_ge hz ha hj, hdt⟩
  · nlinarith [dtOf_nonneg q X]
  · have h := (mOf_bounds hq hX2).1
    exact_mod_cast h
  · have h1 := (mOf_bounds hq hX2).2
    have h2 : q * X ^ 3 ≤ X ^ 5 := by
      calc q * X ^ 3 ≤ X * X ^ 3 := Nat.mul_le_mul_right _ hN.q_le
        _ ≤ X ^ 2 * X ^ 3 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) X)
        _ = X ^ 5 := by ring
    exact_mod_cast h1.trans h2
  · exact log_inv_sigma_le hq1 hX1 hδ0 hδ1 hj hN.logσ
  · show sigma q X δ 9 ≤ 1
    rw [sigma_nine]
    exact sigma9_le_one hX1

end TileCodes
end GibbsDepth
