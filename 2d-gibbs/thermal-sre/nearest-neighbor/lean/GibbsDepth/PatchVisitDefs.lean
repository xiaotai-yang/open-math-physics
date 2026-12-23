import GibbsDepth.CircuitVisits
import GibbsDepth.GradedTransport

/-!
# One visit on a patch: the graded columns

The definitions shared by the parts of the proof of `CircuitVisits.PatchVisitStatement`. A formal parameter
`t` is put into the gates (`GradedTransport.gopT`) and into the noise of the codes (`GradedGram.gradedFrame`).
All operators act on the spins `R ⊕ V`, where `R` is the register of the new message (next seed, rest) and `V`
the patch.

* `noiseAmp`, `newDev₀`, `newDev₁`: the parameters of the graded one-site vectors. `gradedFrame_old`,
  `gradedFrame_new`: at `t = 1` they are the one-site vectors `labelFrame` of the visit.
* `charCol`: the columns of the old code, collected over the old seed with a character `k` and amplitudes `A`.
  `rootAmp`: the amplitudes `√C_t(z', z)` with the coordinates `C_t` of the graded transport.
* `colOpV I v`: the operator `|y⟩ ⊗ |0⟩_I ⊗ env ↦ |0⟩ ⊗ v_y ⊗ env` on `R ⊕ V`.
* `stepOp`: the graded product of the gates after the graded columns. The new family is `L_t` (the product
  without the marked gates, the new code), the old family is `M_t` (all gates, the collected old code).
* `ColumnBlocksStatement q` (statement; proved in `PatchVisitBlocks.lean`): blocks for `L_t` and `M_t` with
  `|t| ≤ X^μ`, for their values at `t = 0`, which are exact partial isometries, for the differences between `t
  = 1` and `t = 0` at a small scale, and a flag whose range is orthogonal to those of `L_0` and `M_0`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace PatchVisit
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport GradedGram CircuitVisits CodeBlocks
  WordPhase QuantumCode

/-! ### The graded one-site vectors -/

section Frames
variable {q : ℕ} [NeZero q] {I : Type*} [DecidableEq I]

/-- The amplitude `√δ` of the noise. At the storage sites it is not used and set to zero. -/
def noiseAmp (U : Finset I) (δ : I → ℝ) (x : I) : ℝ := if x ∈ U then 0 else √(δ x)

/-- The relative deviation `(τ' - |w⟩⟨w|) / δ` of the new centers from the letters. -/
def newDev₀ (w : I → Fin q) (δ : I → ℝ) (τ' : I → Matrix (Fin q) (Fin q) ℂ) (x : I) (_ : Fin q × Fin q) :
    Matrix (Fin q) (Fin q) ℂ := ((δ x : ℂ))⁻¹ • (τ' x - Matrix.single (w x) (w x) 1)

/-- The relative deviation `σ' H_z / δ` of the new labels. It carries one more power of `t`. -/
def newDev₁ (δ : I → ℝ) (σ' : ℝ) (x : I) (z : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  (((δ x : ℂ))⁻¹ * (σ' : ℂ)) • simplex z

/-- The graded vectors do not see the parameters at the storage sites. -/
theorem gradedFrame_congr {U : Finset I} {w : I → Fin q} {η η' : I → ℝ}
    {R₀ R₁ R₀' R₁' : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ} {t : ℂ}
    (h : ∀ x ∉ U, η x = η' x ∧ ∀ z, R₀ x z + t • R₁ x z = R₀' x z + t • R₁' x z) :
    gradedFrame U w η R₀ R₁ t = gradedFrame U w η' R₀' R₁' t := by
  funext x z
  by_cases hx : x ∈ U
  · rw [gradedFrame, gradedFrame, if_pos hx, if_pos hx]
  · rw [gradedFrame, gradedFrame, if_neg hx, if_neg hx, (h x hx).1, (h x hx).2 z]

/-- At `t = 1` the old graded vectors are those of the visit. -/
theorem gradedFrame_old (U : Finset I) (w : I → Fin q) (δ : I → ℝ) (c₀ : I → Matrix (Fin q) (Fin q) ℂ)
    (σ : ℝ) : gradedFrame U w (noiseAmp U δ) (relDev w δ c₀ σ) 0 1 = labelFrame U w δ c₀ σ :=
  gradedFrame_congr fun x hx => ⟨by rw [noiseAmp, if_neg hx], fun _ => rfl⟩

/-- At `t = 1` the new graded vectors are those of the visit. -/
theorem gradedFrame_new (U : Finset I) (w : I → Fin q) (δ : I → ℝ) (τ' : I → Matrix (Fin q) (Fin q) ℂ)
    (σ' : ℝ) : gradedFrame U w (noiseAmp U δ) (newDev₀ w δ τ') (newDev₁ δ σ') 1 = labelFrame U w δ τ' σ' :=
  gradedFrame_congr fun x hx => ⟨by rw [noiseAmp, if_neg hx], fun z => by
    rw [Pi.zero_apply, Pi.zero_apply, smul_zero, add_zero, one_smul, newDev₀, newDev₁, relDev, smul_add,
      smul_smul]⟩

end Frames

/-! ### The vectors of the codes as columns -/

section Vectors
variable {q : ℕ} [NeZero q]

/-- The generators of the labels, extended by zero to the digits that are not digits of the seed. -/
def seedMat {I S Y : Type*} {m : ℕ} (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (x : I) :
    Matrix (Fin (m + 2)) (S ⊕ Y) (ZMod q) := of fun i => Sum.elim (Mg x i) 0

theorem seedMat_mulVec {I S Y : Type*} [Fintype S] [Fintype Y] {m : ℕ}
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (x : I) (v : S ⊕ Y → ZMod q) :
    (seedMat Mg x : Matrix (Fin (m + 2)) (S ⊕ Y) (ZMod q)) *ᵥ v = Mg x *ᵥ fun i => v (Sum.inl i) := by
  funext i
  simp [seedMat, mulVec, dotProduct]

/-- The label only sees the seed of the message. -/
theorem shortLabel_seedMat {I S Y : Type*} [Fintype S] [Fintype Y] {m : ℕ}
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q) (y : Word (S ⊕ Y) q)
    (s : I → Fin (m + 2) → ZMod q) :
    shortLabel (seedMat Mg) a (digits y) s = shortLabel Mg a (seedOf y) s := by
  funext x
  rw [shortLabel, shortLabel, seedMat_mulVec]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {S Y : Type*} [Fintype S] [DecidableEq S]
  [Fintype Y] [DecidableEq Y]

/-- The vectors of a labelled code are the columns of `Code.cols` with the generators `seedMat Mg`. -/
theorem labelVecs_eq_cols {I : Finset V} {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ} {U : Finset I}
    {good : Finset I → Prop} (c : Code q I D (S ⊕ Y) 5 U good) (p : Word D q) (r : I × Fin 6 → ZMod q)
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q) (s : I → Fin (m + 2) → ZMod q)
    (F : I → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ) :
    (of fun w y => labelVecs c p r Mg a s F y w) = c.cols p r (seedMat Mg) a s F := by
  ext w y
  rw [of_apply, Code.cols, of_apply, labelVecs]
  simp only [shortLabel_seedMat]

omit [Fintype V] in
/-- **A new column with a character of the old seed.** The old vectors `v` have the messages `(l, y)` with a
seed `l`. The column of the message `y` collects them with the amplitudes `A l y`, the character `k` of the
seed and the norm `q ^ (-|S| / 2)`. -/
def charCol (I : Finset V) (v : Word (S ⊕ Y) q → Word I q → ℂ) (A : Word S q → Word Y q → ℂ) (k : Word S q)
    (y : Word Y q) : Word I q → ℂ :=
  ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • ∑ l, (seedPhase k l * A l y) • v (Sum.elim l y)

/-- **The amplitudes** `√C_t(z'(y), z(l))`: the principal root of the coordinates of the graded transport, at
the new labels of the seed of `y` and the old labels of the old seed `l`. -/
def rootAmp {I : Finset V} {m : ℕ} (N₀ : ℕ) (Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ)
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a' a : I → Fin q × Fin q) (s' s : I → Fin (m + 2) → ZMod q)
    (t : ℂ) (l : Word S q) (y : Word (S ⊕ Y) q) : ℂ :=
  LetterFrames.cs
    (evalP N₀ (Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)) t - 1)

/-! ### The columns as operators -/

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The register and the region in the register and the patch. -/
abbrev regionEmb (R : Type*) (I : Finset V) : R ⊕ I ↪ R ⊕ V :=
  (Function.Embedding.refl R).sumMap (Function.Embedding.subtype (· ∈ I))

/-- **The operator of a family of columns** on the register `R` and the patch `V`. It maps `|y⟩ ⊗ |0⟩_I ⊗ env`
to `|0⟩ ⊗ v_y ⊗ env`, and all words that are not blank on `I` to zero. -/
def colOpV (I : Finset V) (v : Word R q → Word I q → ℂ) : Op (R ⊕ V) q :=
  extendOp (regionEmb R I) (transferOp (of fun w y => v y w))

/-- **The graded operators of a visit**: the graded columns `v t`, then the graded product of the gates of the
list `l`. -/
def stepOp {E : Type*} (gate : E → Gate V q) (len : E → ℕ) (X : ℕ) (l : List E) (I : Finset V)
    (v : ℂ → Word R q → Word I q → ℂ) (t : ℂ) : Op (R ⊕ V) q :=
  extendOp (Function.Embedding.inr : V ↪ R ⊕ V) (gopT gate len X l t) * colOpV I (v t)

end Vectors

/-! ### Blocks of the columns: the statement -/

/-- The depth of the blocks for the accuracy `2 ^ (-N)`. -/
def visitDepth (Q X F N : ℕ) : ℕ := F * (Q * (X + N + 1) ^ Q)

/-- The work of the blocks for the accuracy `2 ^ (-N)`. -/
def visitWork (Q X N : ℕ) : ℕ := Q * (X + 1) ^ Q * (Nat.log 2 (N + 2) + 1)

/-- An operator within `2 ^ (-N)` of `A` has a block at the scale `α`, for every `N`. -/
def SeriesBlocks {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] (Q X F : ℕ) (α : ℝ) (A : Op W q) :
    Prop :=
  ∀ N : ℕ, ∃ A' : Op W q, HasBlock (visitDepth Q X F N) (visitWork Q X N) α A' ∧ ‖A' - A‖ ≤ (1 / 2) ^ N

/-- **Blocks of the graded columns, statement** (proved in `PatchVisitBlocks.lean`). The data are those of one visit: a patch `V`, the
list `l` of gates with exact blocks of the deviations, a sublist `l'`, two codes on `I` with the messages
(seed, next seed, rest) and (next seed, rest), labels, graded one-site vectors on the disc `|t| ≤ X^lam`, and
the polynomials `C_t = evalP N₀ (Cc z w)` with `C_0 = 1` and blocks of `C_t - 1` at the scale `1 / 100` on the
label registers. All given blocks have depth `F P (X + 1)^P` and work `P (X + 1)^P`.

`L t` is the product over `l'` after the columns of the new code, `M t` the product over `l` after the columns
of the old code, collected with the amplitudes `√C_t` and the character `k`. For some `μ > 0`:
* both are holomorphic on `|t| ≤ X^μ`, and have blocks at the scale `2` for every accuracy;
* `L 0` and `M 0` are partial isometries from the blank region `I` with exact blocks at scale one, and so is a
  flag `Cf`, whose range is orthogonal to theirs;
* `L 1 - L 0` and `M 1 - M 0` have blocks at the scale `X^(-μ)` for every accuracy.

The work grows only like the logarithm of the accuracy, and the depth is linear in `F`. -/
def ColumnBlocksStatement (q : ℕ) [NeZero q] : Prop :=
  ∀ (C c lam : ℝ) (P : ℕ), 1 ≤ C → 0 < c → 0 < lam → ∃ (X₀ Q : ℕ) (μ : ℝ), 0 < μ ∧ μ ≤ lam ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type} {X F : ℕ} {gate : E → Gate V q} {len : E → ℕ}
    {l l' : List E} {I : Finset V}, X₀ ≤ X → 1 ≤ F → (Fintype.card V : ℝ) ≤ C * X ^ 4 →
    l.length ≤ X ^ 4 → (∀ e ∈ l, 1 ≤ len e) → l'.Sublist l →
    (∀ e ∈ l, HasBlock (F * (P * (X + 1) ^ P)) (P * (X + 1) ^ P) (sizeBound c X (len e))
      (restrict (gate e).supp ((gate e).op - 1))) →
    ∀ {m : ℕ} {S Y' D₁ D₂ : Type} [Fintype S] [DecidableEq S] [Fintype Y'] [DecidableEq Y'] [Fintype D₁]
      [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] {U : Finset I} {good₁ good₂ : Finset I → Prop}
      (c₁ : Code q I D₁ (S ⊕ (S ⊕ Y')) 5 U good₁) (c₂ : Code q I D₂ (S ⊕ Y') 5 U good₂)
      (p₁ : Word D₁ q) (r₁ : I × Fin 6 → ZMod q) (p₂ : Word D₂ q) (r₂ : I × Fin 6 → ZMod q)
      (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a a' : I → Fin q × Fin q) (s s' : I → Fin (m + 2) → ZMod q)
      {w : I → Fin q} {η : I → ℝ} {R₀ R₀' R₁' : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ} (k : Word S q)
      {N₀ : ℕ} {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ},
      (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 → GradedData U w η R₀ 0 ((X : ℝ) ^ lam) →
      GradedData U w η R₀' R₁' ((X : ℝ) ^ lam) → (∀ x, |η x| ≤ (X : ℝ) ^ (-10 : ℝ)) → (∃ x : I, x ∉ U) →
      (∀ z w, Cc z w 0 = 1) →
      (∀ t : ℂ, ‖t‖ ≤ (X : ℝ) ^ lam → HasBlock (F * (P * (X + 1) ^ P)) (P * (X + 1) ^ P) (1 / 100)
        (diagonal fun r : Word ((I × Fin 2) ⊕ (I × Fin 2)) q =>
          evalP N₀ (Cc (lab fun i => r (Sum.inl i)) (lab fun i => r (Sum.inr i))) t - 1)) →
      ∀ L M : ℂ → Op ((S ⊕ Y') ⊕ V) q,
      (L = stepOp gate len X l' I fun t => labelVecs c₂ p₂ r₂ Mg a' s' (gradedFrame U w η R₀' R₁' t)) →
      (M = stepOp gate len X l I fun t => charCol I (labelVecs c₁ p₁ r₁ Mg a s (gradedFrame U w η R₀ 0 t))
        (rootAmp N₀ Cc Mg a' a s' s t) k) →
      -- holomorphic, with blocks of bounded scale on the disc
      (∀ t : ℂ, ‖t‖ ≤ (X : ℝ) ^ μ → DifferentiableAt ℂ L t ∧ DifferentiableAt ℂ M t ∧
        SeriesBlocks Q X F 2 (L t) ∧ SeriesBlocks Q X F 2 (M t)) ∧
      -- exact partial isometries at `t = 0`, and the flag
      (L 0)ᴴ * L 0 = letterProj (I.map Function.Embedding.inr) 0 ∧
      (M 0)ᴴ * M 0 = letterProj (I.map Function.Embedding.inr) 0 ∧
      HasBlock (visitDepth Q X F 0) (visitWork Q X 0) 1 (L 0) ∧
      HasBlock (visitDepth Q X F 0) (visitWork Q X 0) 1 (M 0) ∧
      (∃ Cf : Op ((S ⊕ Y') ⊕ V) q, HasBlock (visitDepth Q X F 0) (visitWork Q X 0) 1 Cf ∧
        Cf = letterProj (univ.map Function.Embedding.inl) 0 * Cf *
          letterProj (I.map Function.Embedding.inr) 0 ∧
        Cfᴴ * Cf = letterProj (I.map Function.Embedding.inr) 0 ∧ Cfᴴ * L 0 = 0 ∧ Cfᴴ * M 0 = 0) ∧
      -- small changes from `t = 0` to `t = 1`
      SeriesBlocks Q X F ((X : ℝ) ^ (-μ)) (L 1 - L 0) ∧ SeriesBlocks Q X F ((X : ℝ) ^ (-μ)) (M 1 - M 0)

end PatchVisit
end GibbsDepth
