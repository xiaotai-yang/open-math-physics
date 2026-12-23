import GibbsDepth.CodeBlocks
import GibbsDepth.ScaleCircuits

/-!
# One visit of the change of scale with circuits (Sections 18.5–18.6, circuit version)

The circuit version of `LocalReplacement.local_replacement_patch` (Theorem 1 of the local replacement), on a
patch of `C X ^ 4` sites, with the exact codes of `ExactCodes.lean` in place of the hiding codes.

* `noisyLetter`, `relDev`, `labelFrame`, `firstCenter`, `seedOf`, `labelVecs`: the codes of the visits. The
  one-site vectors are the frames of `LetterFrames.lean` for the labelled densities `c + σ H_z` near the
  letters `w`, with noise rate `δ` (`GradedGram.gradedFrame` at `t = 1`), and the labels come from the seed in
  front of the message.
* `PatchVisitStatement q` (statement only): one visit on a patch. The old code (seed, next seed, rest) is
  replaced by the new codes (next seed, rest) with new labels, after deleting the marked gates, at the cost of
  a weak change `B` with blocks at the scale `e^{-c' X log X}` and a unitary `W` with approximate circuits,
  both for every accuracy `2^(-N)` at work `poly(X) log N`.

The proof plan (CHG's design note, part B): the graded columns `L_t = G₋(t) U_t`, `M_t = G(t) V_t` (old
columns with the amplitudes `√C_t` of the transport and characters of the old seed), their Gram difference
`Δ_t = O(t^n₀)` (`GradedGram.isBigO_gram_graded`, `GradedTransport`, `k`-wise independent labels), blocks of
`L_t`, `M_t` for `|t| ≤ X^λ` (`CodeBlocks`, part (d) of `GradedTransport`), a small block of `Δ_1`
(`HasBlock.of_order`), Lemma 23 with blocks (`GramBlocksStatement`), and the exact average over the new labels
and the characters (Lemma 27).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace CircuitVisits
open Transport LocalReplacement GradedGram ProductLaws ExactCodes QuantumCode

/-! ### The codes of the visits -/

section Codes
variable {q : ℕ} [NeZero q]

/-- The letter `a` with depolarizing noise of rate `δ`. -/
def noisyLetter (δ : ℝ) (a : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  ((1 - δ : ℝ) : ℂ) • Matrix.single a a 1 + ((δ / q : ℝ) : ℂ) • 1

/-- The relative deviation `(c + σ H_z - |w⟩⟨w|) / δ` of a labelled density from the pure letter `w`. -/
def relDev {I : Type*} (w : I → Fin q) (δ : I → ℝ) (c : I → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (x : I)
    (z : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  ((δ x : ℂ))⁻¹ • (c x - Matrix.single (w x) (w x) 1 + (σ : ℂ) • simplex z)

/-- **The one-site vectors of the codes.** The storage sites `U` write their letter; at the other sites these
are the frames of the labelled densities `c + σ H_z` near the letters `w` with noise rates `δ` (`gradedFrame`
at `t = 1`). -/
def labelFrame {I : Type*} [DecidableEq I] (U : Finset I) (w : I → Fin q) (δ : I → ℝ)
    (c : I → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) : I → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ :=
  fun x z => gradedFrame U w (fun x => √(δ x)) (relDev w δ c σ) 0 1 x z

/-- **The centers of the first codes**: the noisy letters minus the mean move of a visit, so that `nextCenter
m (firstCenter m w δ σ a) σ a` is the noisy letter (D5: the product input is an exact average of the first
codes). -/
def firstCenter {I : Type*} (m : ℕ) (w : I → Fin q) (δ : I → ℝ) (σ : ℝ) (a : I → Fin q × Fin q) (x : I) :
    Matrix (Fin q) (Fin q) ℂ :=
  noisyLetter (δ x) (w x) - (σ : ℂ) • ∑ z : Fin q × Fin q, (labelLaw q m (a x) z : ℂ) • simplex z

/-- The seed digits of a message whose seed comes first. -/
def seedOf {S Y : Type*} (y : Word (S ⊕ Y) q) : S → ZMod q := fun i => digits y (Sum.inl i)

/-- **The vectors of a labelled code**: the one-site vectors at `x` are those of the label `z(l, s) x` of the
seed `l` of the message (`shortLabel`). -/
def labelVecs {I D S Y : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype S]
    [Fintype Y]
    {U : Finset I} {good : Finset I → Prop} {m : ℕ} (c : Code q I D (S ⊕ Y) 5 U good) (p : Word D q)
    (r : I × Fin 6 → ZMod q) (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q)
    (s : I → Fin (m + 2) → ZMod q) (F : I → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ) :
    Word (S ⊕ Y) q → Word I q → ℂ :=
  c.vec p r fun y x => F x (shortLabel Mg a (seedOf y) s x)

end Codes

/-! ### The average over the characters of the old seed (D7) -/

section Characters
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (I : Finset V)

/-- The amplitudes of the old columns: the character `k` of the old seed times `√(C / N)`. -/
def ampChar {S Λ : Type*} [Fintype S] (Cw : Word S q × Λ → ℝ) (N : ℕ) (k : Word S q) (L : Word S q × Λ) :
    ℂ :=
  seedPhase k L.1 * (Real.sqrt (Cw L / N) : ℂ)

variable {S D' : Type*} [Fintype S] [DecidableEq S] [Fintype D'] [DecidableEq D']

omit [Fintype V] in
/-- **The average over the characters** removes the cross terms between different old seeds, like the
average over the signs (`sum_sgn_vecMulVec`). -/
theorem sum_char_vecMulVec {Cw : Word S q × (Word S q × D') → ℝ} (hC : ∀ L, 0 ≤ Cw L) (N : ℕ)
    (v : Word S q × (Word S q × D') → Word I q → ℂ) (lam : Word S q × D') :
    ∑ k : Word S q, vecMulVec (fiberCols I Prod.snd (ampChar Cw N k) v lam)
        (star (fiberCols I Prod.snd (ampChar Cw N k) v lam)) =
      ((q ^ Fintype.card S : ℕ) : ℂ) •
        ∑ l, ((Cw (l, lam) / N : ℝ) : ℂ) • vecMulVec (v (l, lam)) (star (v (l, lam))) := by
  ext i j
  simp only [fiberCols_snd, Matrix.sum_apply, vecMulVec_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.star_apply, star_sum, star_smul, smul_eq_mul, Matrix.smul_apply, sum_mul, mul_sum]
  have h1 : ∀ k : Word S q, ∑ l', ∑ l, ampChar Cw N k (l, lam) * v (l, lam) i *
      (star (ampChar Cw N k (l', lam)) * star (v (l', lam) j)) = ∑ l', ∑ l,
        (seedPhase k l * star (seedPhase k l')) *
          ((Real.sqrt (Cw (l, lam) / N) * Real.sqrt (Cw (l', lam) / N) : ℝ) *
            (v (l, lam) i * star (v (l', lam) j))) := fun k => by
    refine sum_congr rfl fun l' _ => sum_congr rfl fun l _ => ?_
    simp only [ampChar, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun l' _ => ?_
  rw [sum_comm, sum_eq_single l' (fun l _ hl => by
    rw [← sum_mul, sum_seedPhase, if_neg hl, zero_mul]) (by simp), ← sum_mul, sum_seedPhase, if_pos rfl,
    Real.mul_self_sqrt (div_nonneg (hC _) (Nat.cast_nonneg N))]

omit [Fintype V] in
/-- **Why averaging is exact, with characters** (`average_columns` with the characters of the old seed in
place of the signs). -/
theorem average_columns_char {A Sh : Type*} [Fintype A] [Fintype Sh]
    (v : Word S q × (Word S q × D') → Word I q → ℂ) (g : A → ℝ)
    (Cw : A → Sh → Word S q × (Word S q × D') → ℝ) (hC : ∀ a s L, 0 ≤ Cw a s L)
    (hex : ∀ L, ∑ a, g a * ((Fintype.card Sh : ℝ)⁻¹ * ∑ s, Cw a s L) = 1) :
    ∑ a, ∑ s, ∑ k : Word S q,
      ((g a / (Fintype.card Sh * Fintype.card (Word S q)) : ℝ) : ℂ) •
      ∑ lam, vecMulVec (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)
        (star (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)) =
      ((Fintype.card (Word S q) : ℂ))⁻¹ • ∑ L, vecMulVec (v L) (star (v L)) := by
  have hcard : Fintype.card (Word S q) = q ^ Fintype.card S := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have h1 : ∀ a s, ∑ k : Word S q, ((g a / (Fintype.card Sh * Fintype.card (Word S q)) : ℝ) : ℂ) •
      ∑ lam, vecMulVec (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)
        (star (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)) =
      ((g a / Fintype.card Sh : ℝ) : ℂ) • ∑ lam, ∑ l,
        ((Cw a s (l, lam) / Fintype.card (Word S q) : ℝ) : ℂ) •
          vecMulVec (v (l, lam)) (star (v (l, lam))) := fun a s => by
    set c : ℂ := ((g a / (Fintype.card Sh * Fintype.card (Word S q)) : ℝ) : ℂ)
    calc ∑ k : Word S q, c • ∑ lam, vecMulVec
          (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)
          (star (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)) =
          c • ∑ lam, ∑ k : Word S q, vecMulVec
            (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)
            (star (fiberCols I Prod.snd (ampChar (Cw a s) (Fintype.card (Word S q)) k) v lam)) := by
          rw [← smul_sum, sum_comm]
      _ = c • ∑ lam, ((q ^ Fintype.card S : ℕ) : ℂ) • ∑ l,
            ((Cw a s (l, lam) / Fintype.card (Word S q) : ℝ) : ℂ) •
              vecMulVec (v (l, lam)) (star (v (l, lam))) := by
          congr 1
          exact sum_congr rfl fun lam _ => sum_char_vecMulVec I (hC a s) _ v lam
      _ = _ := by
          rw [smul_sum, smul_sum]
          refine sum_congr rfl fun lam _ => ?_
          rw [smul_smul]
          congr 1
          have hq0 : (q : ℂ) ^ Fintype.card S ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
          simp only [c, hcard]
          push_cast
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hq0]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun s _ => h1 a s]
  -- collect the coefficients of each old column
  have h2 : ∀ a s, ((g a / Fintype.card Sh : ℝ) : ℂ) • ∑ lam, ∑ l,
      ((Cw a s (l, lam) / Fintype.card (Word S q) : ℝ) : ℂ) • vecMulVec (v (l, lam)) (star (v (l, lam))) =
      ∑ L : Word S q × (Word S q × D'),
        ((g a / Fintype.card Sh * (Cw a s L / Fintype.card (Word S q)) : ℝ) : ℂ) •
          vecMulVec (v L) (star (v L)) := fun a s => by
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [smul_sum, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun lam _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring
  simp only [h2]
  -- the weights add up to one for each old column
  have h3 : ∀ L : Word S q × (Word S q × D'),
      ∑ a, ∑ s, (g a / Fintype.card Sh * (Cw a s L / Fintype.card (Word S q))) =
        ((Fintype.card (Word S q) : ℝ))⁻¹ := fun L => by
    calc ∑ a, ∑ s, (g a / Fintype.card Sh * (Cw a s L / Fintype.card (Word S q))) =
          ((Fintype.card (Word S q) : ℝ))⁻¹ *
            ∑ a, g a * ((Fintype.card Sh : ℝ)⁻¹ * ∑ s, Cw a s L) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun s _ => ?_
          ring
      _ = ((Fintype.card (Word S q) : ℝ))⁻¹ := by rw [hex L, mul_one]
  calc ∑ a, ∑ s, ∑ L : Word S q × (Word S q × D'),
        ((g a / Fintype.card Sh * (Cw a s L / Fintype.card (Word S q)) : ℝ) : ℂ) •
          vecMulVec (v L) (star (v L))
        = ∑ L : Word S q × (Word S q × D'), ∑ a, ∑ s,
          ((g a / Fintype.card Sh * (Cw a s L / Fintype.card (Word S q)) : ℝ) : ℂ) •
            vecMulVec (v L) (star (v L)) :=
        (sum_congr rfl fun a _ => sum_comm).trans sum_comm
    _ = ∑ L : Word S q × (Word S q × D'),
          ((Fintype.card (Word S q) : ℂ))⁻¹ • vecMulVec (v L) (star (v L)) := by
        refine sum_congr rfl fun L _ => ?_
        simp only [← sum_smul]
        congr 1
        have := congrArg (fun r : ℝ => (r : ℂ)) (h3 L)
        push_cast at this ⊢
        exact this
    _ = _ := by rw [smul_sum]

end Characters

/-! ### One visit on a patch: the statement -/

/-- **One visit on a patch, with exact codes and circuits (statement).** The spins `V` of the patch (at most
`C X ^ 4`), the weak list `l` with exact blocks of the gate deviations at the scales of the size bounds (depth
`F` times a polynomial, work a polynomial), the marked gates near the region `D`, and the code region `I ⊇
near D X`. The old code `c₁` has the messages (seed, next seed, rest), the new code `c₂` the messages (next
seed, rest); both have the storage sites `U` off the rim, sparse at the scale `y₀`, and all sets with at most
`κ ≥ κ₀ (X / y₀)²` storage sites and `k₁` other sites are good (the fraction `κ₀` is given before the
constants of the visit: it fixes the order `n₀` of the Gram identity; TV, 23 Dec). The labels are `k`-wise
independent with `k = K₁ X`. Off `U` the old centers `c₀` are within `δ / (64 q²)` of the letters `w` with the
noise rate `δ ≤ X^(-20)`, and the spreads satisfy `σ ≤ δ / (64 q²)`, `σ' ≤ X^(-20) σ`, `log (1 / σ') ≤
X^(1/10)` (for Lemma 27; PAR, 23 Dec).

Then the old product applied to the old code is an exact positive combination, over new letters `a'` and
shifts `s'` of the labels, of the new product (without the marked gates) applied to the new code with the
centers `nextCenter m c₀ σ a` and the spread `σ'`, followed by `B W`: `W` unitary, `B` invertible with `‖B -
1‖ + ‖B⁻¹ - 1‖ ≤ e^{-c' X log X}`, and for every `N` a block of `B - 1` at that scale within `2^(-N)` and an
approximate circuit of `W` with the error `2^(-N)`, of depth `F · poly(X, N)` and work `poly(X) · log N`. -/
def PatchVisitStatement (q : ℕ) [NeZero q] : Prop :=
  ∀ (C c κ₀ : ℝ) (P : ℕ), 1 ≤ C → 0 < c → 0 < κ₀ → ∃ (X₀ K₁ P' : ℕ) (c' : ℝ), 0 < c' ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type} {dist : V → V → ℕ} {X F : ℕ}
    {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
    {D I : Finset V}, X₀ ≤ X → 1 ≤ F →
    (∀ x y z, dist x z ≤ dist x y + dist y z) →
    (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
    WeakList dist C c X gate len l →
    (∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) →
    (#D : ℝ) ≤ C * X ^ 2 → near dist D X ⊆ I → (#I : ℝ) ≤ C * X ^ 2 → (Fintype.card V : ℝ) ≤ C * X ^ 4 →
    (∀ e ∈ l, HasBlock (F * (P * (X + 1) ^ P)) (P * (X + 1) ^ P) (sizeBound c X (len e))
      (restrict (gate e).supp ((gate e).op - 1))) →
    ∀ {m y₀ κ k₁ : ℕ} {S Y' D₁ D₂ : Type} [Fintype S] [DecidableEq S] [Fintype Y'] [DecidableEq Y']
      [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
      {U : Finset I} {good₁ good₂ : Finset I → Prop}
      (c₁ : Code q I D₁ (S ⊕ (S ⊕ Y')) 5 U good₁) (c₂ : Code q I D₂ (S ⊕ Y') 5 U good₂)
      (p₁ : Word D₁ q) (r₁ : I × Fin 6 → ZMod q) (p₂ : Word D₂ q) (r₂ : I × Fin 6 → ZMod q)
      {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} {a : I → Fin q × Fin q} {s : I → Fin (m + 2) → ZMod q}
      {w : I → Fin q} {δ : I → ℝ} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ},
      -- the storage sites: off the rim, sparse, and the good sets
      (∃ x : I, x ∉ U) → (∀ x ∈ U, (x : V) ∈ near dist D ((X : ℝ) / 8) ∨ (x : V) ∉ near dist D X) →
      (∀ (x : V) (r : ℕ), #(U.filter fun u : I => dist x u ≤ r) ≤ (r / y₀ + 3) ^ 2) →
      1 ≤ y₀ → y₀ ^ 4 ≤ X → κ₀ * ((X : ℝ) / y₀) ^ 2 ≤ κ → K₁ * X ≤ k₁ →
      (∀ T : Finset I, FewSites U κ k₁ T → good₁ T ∧ good₂ T) →
      -- the labels
      (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m → (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 → SmallUniform (K₁ * X) Mg →
      -- the centers, the noise and the spreads
      (∀ x : I, (c₀ x).IsHermitian ∧ trace (c₀ x) = 1) →
      (∀ x : I, x ∉ U → 0 < δ x ∧ δ x ≤ (X : ℝ) ^ (-20 : ℝ) ∧
        ‖c₀ x - noisyLetter (δ x) (w x)‖ ≤ δ x / (64 * q ^ 2) ∧ σ ≤ δ x / (64 * q ^ 2)) →
      0 < σ → Real.log (1 / σ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) → 0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ →
      Real.log (1 / σ') ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
      ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
        (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
        (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
        (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-(c' * (X * Real.log X)))) ∧
        (∀ e (N : ℕ), ∃ b : Op V q, HasBlock (F * (P' * (X + N + 1) ^ P'))
          (P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1)) (Real.exp (-(c' * (X * Real.log X)))) b ∧
            ‖b - (B e - 1)‖ ≤ (1 / 2) ^ N) ∧
        (∀ e (N : ℕ), ApproxOn (F * (P' * (X + N + 1) ^ P')) (P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1))
          ((1 / 2) ^ N) (W e)) ∧
        ∀ ω : Op V q, SupportedOn Iᶜ ω →
          gprod (l.map gate) *
              (embed I (codeDensity (labelVecs c₁ p₁ r₁ Mg a s (labelFrame U w δ c₀ σ))) * ω) *
              (gprod (l.map gate))ᴴ =
            ∑ e, (p e : ℂ) • (B e * W e * gprod ((l.filter fun e => ¬ mark e).map gate) *
              (embed I (codeDensity (labelVecs c₂ p₂ r₂ Mg (a' e) (s' e)
                (labelFrame U w δ (nextCenter m c₀ σ a) σ'))) * ω) *
              (gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ * (W e)ᴴ * (B e)ᴴ)

end CircuitVisits
end GibbsDepth
