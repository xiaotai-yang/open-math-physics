import GibbsDepth.LocalProjection
import GibbsDepth.BlankSites
import GibbsDepth.WordPhase

/-!
# Section 25.3: few wrong letters after a weak preparation, and blank sites

Let `Φ` be the unit vector in the direction of `g_1 ⋯ g_n |w⟩`, where `w` is a word and the `g_i` are weak
local gates. Such vectors remain from the list of Section 20.1 when its unitary frame is moved to the output
side. In a large square all but a small fraction of the letters of `Φ` agree with `w`, up to an exponentially
small error. So the circuit of Lemma 40 makes a fixed fraction of the sites of the square blank. This is
Lemma 46 without the unitary frame. The blank sites are the work space for the local updates of `Φ`.

**The hypotheses**
* `WeakLayerList`: layers of commuting weak gates, sorted by length, with bounds on the diameters, on the
  numbers of sites in a support, on the number of gates of a layer near a set, on the sum of the lengths, and
  on the sizes `e^{-c r log r}`. `WeakLayerList.subperm` passes to sublists and reorders the gates inside the
  layers.
* `PreparationList.weakLayerList`: the framed list `framedLayers` of a `PreparationList` has these properties,
  on every lattice with quadratic growth. `PreparationList.weakLayerList_torus` is the case of the torus.

**Part 1, weight concentration**
* `WeakLayerList.vnorm_heavyProj_le`: explicit constants.
* `exists_weight_concentration`: for a set `Q` of at least `X₀²` sites, the component of `Φ` with more than
  `α #Q` wrong letters in `Q` has norm at most `e^{-c₁ #Q log ℓ / X₀}`. Here `ℓ` is the first length and `X₀`
  bounds all lengths. `exists_weight_concentration_of_growth` and `exists_weight_concentration_box` are the
  versions for sets of diameter `O(N)` and for squares of the torus of side `N ≥ X₀`.

**Part 2, blank sites**
* `exists_blank_circuit_of_weight`: subtract `w` and apply Lemma 40. On every vector the test for blank sites
  fails with an amplitude that is at most the norm of the component with many wrong letters.
* `exists_blank_circuit`, `exists_blank_circuit_of_preparation`: at depth `C' N` any prescribed set `A` of at
  most `κ N²` sites becomes blank up to the error `e^{-c₁ N² log ℓ / X₀}`. In `exists_blank_set` the set `A`
  has at least `κ N²` sites. `exists_blank_circuit_rate` has the form of Lemma 46: the error is `e^{-a X₀}`
  for `N ≥ D X₀`.

**The proof.** The gates outside the forward cone of `Q` can be moved to the input side, where they do not
change the letters in `Q` (`WeakLayerList.exists_near_far`). The other gates are applied layer by layer. For a
layer of the length `r` split the vector at a number `a` of wrong letters, and use the weight `e^{s M}` with
`s = c log r / (2 C r)` on the lower part, where `M` counts the wrong letters (`vnorm_heavy_step`,
Eqs. (575)–(577)). A gate changes `M` by at most `C r²`, so its weighted size is still `e^{-(c/2) r log r}`.
The number `a` grows from layer to layer (`allowance`). It grows by `α #Q r / (2 M X₀)`, which gives the rate
`log ℓ / X₀`, and in addition by at least a multiple of `α #Q / r`. These second amounts add up to at most
`α #Q / 2`, and they pay for the total cost `#Q e^{-(c/2) r log r}` of the layer and of all later ones, if
`r ≥ ℓ₀` (`layer_numbers`).

**Differences from the paper.**
* The paper uses one weight for all weak factors. This needs `e^{-c ℓ log ℓ}` below a power of `1 / X₀`, so a
  first length of at least the order `log X₀ / log log X₀`. This holds in the paper, where the first length is
  a power of `X₀`. With one weight per layer the first length only has to exceed a constant, although the
  weak gates of the first length then have a small but positive density.
* The independence of distant sites, Eq. (572), is not used, since there is no unitary frame.
* The gates that are kept form the cone of `Q` in the direction of the action, because only the gates outside
  this cone commute to the input side. The paper speaks of the backward cone, which has the same radius.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Neighborhoods for an integer distance -/

section NearSet
variable {V : Type*} [Fintype V] {dist : V → V → ℕ} {Q Q' : Finset V} {R R' : ℕ} {y : V}

/-- The sites at distance at most `R` from `Q`. On the torus this is `nbhd Q R`. -/
def nearSet (dist : V → V → ℕ) (Q : Finset V) (R : ℕ) : Finset V :=
  univ.filter fun y => ∃ x ∈ Q, dist x y ≤ R

theorem mem_nearSet : y ∈ nearSet dist Q R ↔ ∃ x ∈ Q, dist x y ≤ R := by simp [nearSet]

theorem nearSet_mono (hQ : Q ⊆ Q') (hR : R ≤ R') : nearSet dist Q R ⊆ nearSet dist Q' R' := fun y hy => by
  obtain ⟨x, hx, h⟩ := mem_nearSet.mp hy
  exact mem_nearSet.mpr ⟨x, hQ hx, h.trans hR⟩

theorem subset_nearSet (hd : IsDist dist) (Q : Finset V) (R : ℕ) : Q ⊆ nearSet dist Q R := fun x hx =>
  mem_nearSet.mpr ⟨x, hx, (hd.self x).trans_le (Nat.zero_le R)⟩

theorem nearSet_nearSet_subset (hd : IsDist dist) (Q : Finset V) (R R' : ℕ) :
    nearSet dist (nearSet dist Q R) R' ⊆ nearSet dist Q (R + R') := fun z hz => by
  obtain ⟨y, hy, h1⟩ := mem_nearSet.mp hz
  obtain ⟨x, hx, h2⟩ := mem_nearSet.mp hy
  exact mem_nearSet.mpr ⟨x, hx, (hd.triangle x y z).trans (add_le_add h2 h1)⟩

end NearSet

/-! ### The number of wrong letters -/

section WrongCount
variable {V : Type*} [DecidableEq V] {q : ℕ}

/-- The number of letters of `v` in `Q` that differ from those of `w`. -/
def wrongCount (w : Word V q) (Q : Finset V) (v : Word V q) : ℕ := #{x ∈ Q | v x ≠ w x}

variable {w v v' : Word V q} {Q S : Finset V}

omit [DecidableEq V] in
theorem wrongCount_le (w : Word V q) (Q : Finset V) (v : Word V q) : wrongCount w Q v ≤ #Q :=
  card_filter_le _ _

theorem wrongCount_split (w : Word V q) (Q S : Finset V) (v : Word V q) :
    wrongCount w Q v = wrongCount w (Q \ S) v + wrongCount w (Q ∩ S) v := by
  rw [wrongCount, wrongCount, wrongCount, ← card_union_of_disjoint, ← filter_union, sdiff_union_inter]
  exact disjoint_filter_filter (disjoint_sdiff_inter Q S)

omit [DecidableEq V] in
theorem wrongCount_congr (h : AgreeOn Q v v') : wrongCount w Q v = wrongCount w Q v' :=
  congrArg card (filter_congr fun x hx => by rw [h x hx])

omit [DecidableEq V] in
theorem wrongCount_eq_zero (h : AgreeOn Q v w) : wrongCount w Q v = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx => not_not.mpr (h x hx))

variable [Fintype V]

/-- The projection onto the words with more than `t` wrong letters in `Q`. -/
def heavyProj (w : Word V q) (Q : Finset V) (t : ℝ) : Op V q :=
  diagonal fun v => if t < wrongCount w Q v then 1 else 0

theorem heavyProj_isProj (w : Word V q) (Q : Finset V) (t : ℝ) : IsProj (heavyProj w Q t) where
  sq := by
    rw [heavyProj, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun u => ?_)
    split_ifs <;> simp
  adj := by
    rw [heavyProj, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun u => ?_)
    rw [Pi.star_apply]
    split_ifs <;> simp

theorem heavyProj_mulVec (w : Word V q) (Q : Finset V) (t : ℝ) (φ : Word V q → ℂ) (v : Word V q) :
    (heavyProj w Q t *ᵥ φ) v = if t < wrongCount w Q v then φ v else 0 := by
  rw [heavyProj, mulVec_diagonal]
  split_ifs <;> simp

/-- The heavy part is smaller for a larger threshold. -/
theorem vnorm_heavyProj_anti {t t' : ℝ} (h : t ≤ t') (φ : Word V q → ℂ) :
    vnorm (heavyProj w Q t' *ᵥ φ) ≤ vnorm (heavyProj w Q t *ᵥ φ) := by
  refine le_of_sq_le_sq ?_ (vnorm_nonneg _)
  rw [vnorm_sq, vnorm_sq]
  refine sum_le_sum fun v _ => ?_
  rw [heavyProj_mulVec, heavyProj_mulVec]
  by_cases h1 : t' < wrongCount w Q v
  · rw [if_pos h1, if_pos (h.trans_lt h1)]
  · rw [if_neg h1, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

namespace WeightConcentration

/-- The operator `e^{s M}`, where `M` counts the wrong letters in `Q`. -/
def expWeight (w : Word V q) (Q : Finset V) (s : ℝ) : Op V q :=
  diagonal fun v => (Real.exp (s * wrongCount w Q v) : ℂ)

theorem norm_diagonal_le {f : Word V q → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ v, ‖f v‖ ≤ b) :
    ‖(diagonal f : Op V q)‖ ≤ b := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hb).mpr h

omit [DecidableEq V] in
/-- A diagonal operator acts on the sites on which its entries depend. -/
theorem supportedOn_diagonal {f : Word V q → ℂ} (h : ∀ v v', AgreeOn Q v v' → f v = f v') :
    SupportedOn Q (diagonal f : Op V q) where
  zero u u' hoff := diagonal_apply_ne _ fun he => hoff (he ▸ AgreeOff.refl _ _)
  same u u' v v' hu hv h1 h2 := by
    by_cases he : u = u'
    · have he' : v = v' := hv.eq_of_agreeOn fun x hx => by rw [← h1 x hx, ← h2 x hx, he]
      rw [← he, ← he', diagonal_apply_eq, diagonal_apply_eq, h u v h1]
    · have he' : v ≠ v' := fun he' => he (hu.eq_of_agreeOn fun x hx => by rw [h1 x hx, h2 x hx, he'])
      rw [diagonal_apply_ne _ he, diagonal_apply_ne _ he']

omit [DecidableEq V] in
theorem supportedOn_expWeight (w : Word V q) (Q : Finset V) (s : ℝ) :
    SupportedOn Q (expWeight w Q s) :=
  supportedOn_diagonal fun v v' h => by rw [wrongCount_congr h]

theorem expWeight_mul_neg (w : Word V q) (Q : Finset V) (s : ℝ) :
    expWeight w Q s * expWeight w Q (-s) = 1 := by
  rw [expWeight, expWeight, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun v => ?_)
  rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

theorem expWeight_neg_mul (w : Word V q) (Q : Finset V) (s : ℝ) :
    expWeight w Q (-s) * expWeight w Q s = 1 := by
  have h := expWeight_mul_neg w Q (-s)
  rwa [neg_neg] at h

theorem expWeight_split (w : Word V q) (Q S : Finset V) (s : ℝ) :
    expWeight w Q s = expWeight w (Q \ S) s * expWeight w (Q ∩ S) s := by
  rw [expWeight, expWeight, expWeight, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun v => ?_)
  rw [← Complex.ofReal_mul, ← Real.exp_add, wrongCount_split w Q S v]
  push_cast
  ring_nf

theorem norm_expWeight_le (w : Word V q) (Q : Finset V) {s : ℝ} (hs : 0 ≤ s) :
    ‖expWeight w Q s‖ ≤ Real.exp (s * #Q) :=
  norm_diagonal_le (Real.exp_pos _).le fun v => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : (wrongCount w Q v : ℝ) ≤ #Q := by exact_mod_cast wrongCount_le w Q v
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this hs)

theorem norm_expWeight_neg_le (w : Word V q) (Q : Finset V) {s : ℝ} (hs : 0 ≤ s) :
    ‖expWeight w Q (-s)‖ ≤ 1 :=
  norm_diagonal_le zero_le_one fun v => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_one_iff.mpr ?_
    have : (0 : ℝ) ≤ wrongCount w Q v := Nat.cast_nonneg _
    nlinarith

/-- **Eq. (575).** An operator on `S` changes the number of wrong letters by at most `#S`. -/
theorem norm_expWeight_conj_le (w : Word V q) (Q : Finset V) {S : Finset V} {X : Op V q}
    (hX : SupportedOn S X) {s : ℝ} (hs : 0 ≤ s) :
    ‖expWeight w Q s * X * expWeight w Q (-s)‖ ≤ Real.exp (s * #S) * ‖X‖ := by
  have hdis : Disjoint (Q \ S) S := sdiff_disjoint
  have h1 : expWeight w (Q \ S) s * X = X * expWeight w (Q \ S) s :=
    (supportedOn_expWeight w _ s).mul_comm hX hdis
  have h2 : expWeight w (Q \ S) s * expWeight w (Q ∩ S) s =
      expWeight w (Q ∩ S) s * expWeight w (Q \ S) s :=
    (supportedOn_expWeight w _ s).mul_comm (supportedOn_expWeight w _ s) (disjoint_sdiff_inter Q S)
  have e : expWeight w Q s * X * expWeight w Q (-s) =
      expWeight w (Q ∩ S) s * X * expWeight w (Q ∩ S) (-s) := by
    rw [expWeight_split w Q S s, expWeight_split w Q S (-s), h2]
    calc expWeight w (Q ∩ S) s * expWeight w (Q \ S) s * X *
          (expWeight w (Q \ S) (-s) * expWeight w (Q ∩ S) (-s))
        = expWeight w (Q ∩ S) s * (expWeight w (Q \ S) s * X) * expWeight w (Q \ S) (-s) *
            expWeight w (Q ∩ S) (-s) := by simp only [Matrix.mul_assoc]
      _ = expWeight w (Q ∩ S) s * X * (expWeight w (Q \ S) s * expWeight w (Q \ S) (-s)) *
            expWeight w (Q ∩ S) (-s) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [expWeight_mul_neg, Matrix.mul_one]
  have h3 : ‖expWeight w (Q ∩ S) s‖ ≤ Real.exp (s * #S) := by
    refine (norm_expWeight_le w _ hs).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs))
    exact_mod_cast card_le_card inter_subset_right
  rw [e]
  calc ‖expWeight w (Q ∩ S) s * X * expWeight w (Q ∩ S) (-s)‖
      ≤ ‖expWeight w (Q ∩ S) s‖ * ‖X‖ * ‖expWeight w (Q ∩ S) (-s)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp (s * #S) * ‖X‖ * 1 := by
        gcongr
        exact norm_expWeight_neg_le w _ hs
    _ = _ := mul_one _

/-- The product of a list of gates in the weighted norm. -/
theorem norm_expWeight_gprod_le (w : Word V q) (Q : Finset V) {s : ℝ} (hs : 0 ≤ s) (l : List (Gate V q)) :
    ‖expWeight w Q s * gprod l * expWeight w Q (-s)‖ ≤
      Real.exp (l.map fun g => Real.exp (s * #g.supp) * g.size).sum := by
  induction l with
  | nil =>
    rw [gprod_nil, Matrix.mul_one, expWeight_mul_neg, List.map_nil, List.sum_nil, Real.exp_zero]
    exact GateCalculus.norm_one_le
  | cons g l ih =>
    have e : expWeight w Q s * gprod (g :: l) * expWeight w Q (-s) =
        (expWeight w Q s * g.op * expWeight w Q (-s)) *
          (expWeight w Q s * gprod l * expWeight w Q (-s)) := by
      rw [gprod_cons]
      calc expWeight w Q s * (g.op * gprod l) * expWeight w Q (-s)
          = expWeight w Q s * g.op * (1 * gprod l) * expWeight w Q (-s) := by
            rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← expWeight_neg_mul w Q s]; simp only [Matrix.mul_assoc]
    have h1 : ‖expWeight w Q s * g.op * expWeight w Q (-s)‖ ≤
        Real.exp (Real.exp (s * #g.supp) * g.size) := by
      have e1 : expWeight w Q s * g.op * expWeight w Q (-s) =
          expWeight w Q s * (g.op - 1) * expWeight w Q (-s) + 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, expWeight_mul_neg, sub_add_cancel]
      have h2 := norm_expWeight_conj_le w Q (g.supp_op.sub (SupportedOn.one g.supp)) hs
      have h3 := mul_le_mul_of_nonneg_left g.norm_op_sub_one_le (Real.exp_pos (s * #g.supp)).le
      have h4 := Real.add_one_le_exp (Real.exp (s * #g.supp) * g.size)
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have h5 := GateCalculus.norm_one_le (V := V) (q := q)
      linarith
    rw [e, List.map_cons, List.sum_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul h1 ih (norm_nonneg _) (Real.exp_pos _).le)

/-- **One step.** Split the vector at `a` wrong letters. On the lower part use the exponential weight, and
on the upper part the norm of the product. -/
theorem vnorm_heavy_step {A Ai : Op V q} {u : Word V q → ℂ} {a b s D ε : ℝ} (hs : 0 ≤ s)
    (hinv : Ai * A = 1) (hA : ‖A‖ ≤ Real.exp D) (hAi : ‖Ai‖ ≤ Real.exp D)
    (hE : ‖expWeight w Q s * A * expWeight w Q (-s)‖ ≤ Real.exp D) (hε : 0 ≤ ε)
    (hu : vnorm (heavyProj w Q a *ᵥ u) ≤ ε * vnorm u) :
    vnorm (heavyProj w Q (a + b) *ᵥ (A *ᵥ u)) ≤
      Real.exp (2 * D) * (Real.exp (-(s * b)) + ε) * vnorm (A *ᵥ u) := by
  -- the lower part
  have h1 : ‖heavyProj w Q (a + b) * expWeight w Q (-s)‖ ≤ Real.exp (-(s * (a + b))) := by
    rw [heavyProj, expWeight, diagonal_mul_diagonal]
    refine norm_diagonal_le (Real.exp_pos _).le fun v => ?_
    split_ifs with hv
    · rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hv.le hs
      linarith
    · rw [zero_mul, norm_zero]
      exact (Real.exp_pos _).le
  have h2 : ‖expWeight w Q s * (1 - heavyProj w Q a)‖ ≤ Real.exp (s * a) := by
    rw [heavyProj, expWeight, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
    refine norm_diagonal_le (Real.exp_pos _).le fun v => ?_
    split_ifs with hv
    · rw [sub_self, mul_zero, norm_zero]
      exact (Real.exp_pos _).le
    · rw [sub_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp hv) hs)
  have h3 : ‖heavyProj w Q (a + b) * A * (1 - heavyProj w Q a)‖ ≤ Real.exp (D - s * b) := by
    have e : heavyProj w Q (a + b) * A * (1 - heavyProj w Q a) =
        (heavyProj w Q (a + b) * expWeight w Q (-s)) * (expWeight w Q s * A * expWeight w Q (-s)) *
          (expWeight w Q s * (1 - heavyProj w Q a)) := by
      calc heavyProj w Q (a + b) * A * (1 - heavyProj w Q a)
          = heavyProj w Q (a + b) * (1 * A * 1) * (1 - heavyProj w Q a) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [← expWeight_neg_mul w Q s]; simp only [Matrix.mul_assoc]
    rw [e]
    calc _ ≤ Real.exp (-(s * (a + b))) * Real.exp D * Real.exp (s * a) :=
          (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul h1 hE (norm_nonneg _) (Real.exp_pos _).le)) h2 (norm_nonneg _) (by positivity))
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- the vector before the step
  have h4 : vnorm u ≤ Real.exp D * vnorm (A *ᵥ u) := by
    have e : u = Ai *ᵥ (A *ᵥ u) := by rw [mulVec_mulVec, hinv, one_mulVec]
    calc vnorm u = vnorm (Ai *ᵥ (A *ᵥ u)) := by rw [← e]
      _ ≤ ‖Ai‖ * vnorm (A *ᵥ u) := vnorm_mulVec_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hAi (vnorm_nonneg _)
  have e : heavyProj w Q (a + b) *ᵥ (A *ᵥ u) =
      (heavyProj w Q (a + b) * A * (1 - heavyProj w Q a)) *ᵥ u +
        heavyProj w Q (a + b) *ᵥ (A *ᵥ (heavyProj w Q a *ᵥ u)) := by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, Matrix.mul_sub, Matrix.mul_one,
      sub_add_cancel]
  have h5 : vnorm (heavyProj w Q (a + b) *ᵥ (A *ᵥ (heavyProj w Q a *ᵥ u))) ≤
      Real.exp D * (ε * vnorm u) := by
    refine (vnorm_mulVec_le _ _).trans ?_
    refine (mul_le_of_le_one_left (vnorm_nonneg _) (heavyProj_isProj w Q _).norm_le_one).trans ?_
    exact (vnorm_mulVec_le _ _).trans (mul_le_mul hA hu (vnorm_nonneg _) (Real.exp_pos _).le)
  have h6 : vnorm ((heavyProj w Q (a + b) * A * (1 - heavyProj w Q a)) *ᵥ u) ≤
      Real.exp (D - s * b) * vnorm u :=
    (vnorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right h3 (vnorm_nonneg _))
  rw [e]
  refine (vnorm_add_le _ _).trans ((add_le_add h6 h5).trans ?_)
  have h7 : Real.exp (D - s * b) * vnorm u + Real.exp D * (ε * vnorm u) =
      Real.exp D * (Real.exp (-(s * b)) + ε) * vnorm u := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [h7]
  calc Real.exp D * (Real.exp (-(s * b)) + ε) * vnorm u
      ≤ Real.exp D * (Real.exp (-(s * b)) + ε) * (Real.exp D * vnorm (A *ᵥ u)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [two_mul, Real.exp_add]; ring

end WeightConcentration

end WrongCount

/-! ### Sorted layers of weak gates -/

/-- **Sorted layers of weak gates.** An entry `(r, l)` of `Fs` is a layer `l` of the length `r`. The first
layer of the list acts last. This is what remains of the list `PreparationList` of Section 20.1 after its
unitary frame has been removed (`PreparationList.weakLayerList`).

* The gates of a layer commute. Their supports may overlap. They have diameter at most `K r` and at most
  `C r²` sites.
* `count`: the number of gates of a layer that meet a set `Z` is at most the number of sites within distance
  `K r` of `Z`. This holds if the supports are disjoint, or if they become disjoint after a conjugation with
  unitaries of a smaller diameter.
* The lengths lie between `ℓ` and `X₀`, they increase in the order of the action, and the lengths up to `r`
  add up to at most `M r`.
* The sizes `‖g - 1‖ + ‖g⁻¹ - 1‖` are at most `e^{-c r log r}`, Eq. (11). -/
structure WeakLayerList {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (dist : V → V → ℕ)
    (K M C ℓ X₀ : ℕ) (c : ℝ) (Fs : List (ℕ × List (Gate V q))) : Prop where
  comm : ∀ p ∈ Fs, p.2.Pairwise fun g h => Commute g.op h.op
  le_len : ∀ p ∈ Fs, ℓ ≤ p.1
  len_le : ∀ p ∈ Fs, p.1 ≤ X₀
  diam : ∀ p ∈ Fs, ∀ g ∈ p.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp, dist x y ≤ K * p.1
  card_supp : ∀ p ∈ Fs, ∀ g ∈ p.2, #g.supp ≤ C * p.1 ^ 2
  count : ∀ p ∈ Fs, ∀ Z : Finset V, (p.2.filter fun g => decide (¬ Disjoint g.supp Z)).length ≤
    #(nearSet dist Z (K * p.1))
  sorted : Fs.Pairwise fun p p' => p'.1 ≤ p.1
  sum_len : ∀ r, ℓ ≤ r → ((Fs.map Prod.fst).filter fun s => decide (s ≤ r)).sum ≤ M * r
  size_le : ∀ p ∈ Fs, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))

namespace WeakLayerList
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M C ℓ X₀ : ℕ} {c : ℝ}
  {p : ℕ × List (Gate V q)} {Fs Fs' : List (ℕ × List (Gate V q))}

/-- **Sublists and reorderings.** The hypotheses pass to every list whose layers consist of some of the gates
of the original layers, in any order. A layer that was removed is kept as an empty one. -/
theorem subperm (h : WeakLayerList dist K M C ℓ X₀ c Fs)
    (hs : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Subperm p.2) Fs' Fs) :
    WeakLayerList dist K M C ℓ X₀ c Fs' := by
  have h1 : Fs'.map Prod.fst = Fs.map Prod.fst := by
    clear h
    induction hs with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
  have h2 : ∀ p' ∈ Fs', ∃ p ∈ Fs, p'.1 = p.1 ∧ p'.2.Subperm p.2 := by
    clear h h1
    induction hs with
    | nil => simp
    | @cons p' p _ _ h _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨p, List.mem_cons_self, h⟩
      · obtain ⟨p₁, h3, h4⟩ := ih r hr
        exact ⟨p₁, List.mem_cons_of_mem _ h3, h4⟩
  refine ⟨fun p' hp' => ?_, fun p' hp' => ?_, fun p' hp' => ?_, fun p' hp' g hg => ?_, fun p' hp' g hg => ?_,
    fun p' hp' Z => ?_, ?_, fun r hr => ?_, fun p' hp' g hg => ?_⟩
  · obtain ⟨p, hp, -, l, h4, h5⟩ := h2 p' hp'
    exact (h4.pairwise_iff fun {g g'} hc => hc.symm).mp ((h.comm p hp).sublist h5)
  · obtain ⟨p, hp, h3, -⟩ := h2 p' hp'
    exact h3 ▸ h.le_len p hp
  · obtain ⟨p, hp, h3, -⟩ := h2 p' hp'
    exact h3 ▸ h.len_le p hp
  · obtain ⟨p, hp, h3, h4⟩ := h2 p' hp'
    exact h3 ▸ h.diam p hp g (h4.subset hg)
  · obtain ⟨p, hp, h3, h4⟩ := h2 p' hp'
    exact h3 ▸ h.card_supp p hp g (h4.subset hg)
  · obtain ⟨p, hp, h3, h4⟩ := h2 p' hp'
    exact h3 ▸ (h4.filter _).length_le.trans (h.count p hp Z)
  · have h3 : (Fs.map Prod.fst).Pairwise fun s t => t ≤ s := List.pairwise_map.mpr h.sorted
    rw [← h1] at h3
    exact List.pairwise_map.mp h3
  · rw [h1]; exact h.sum_len r hr
  · obtain ⟨p, hp, h3, h4⟩ := h2 p' hp'
    rw [h3]
    exact h.size_le p hp g (h4.subset hg)

/-- Every sublist of the list of all gates comes from a list of the same kind. -/
theorem exists_of_sublist (h : WeakLayerList dist K M C ℓ X₀ c Fs) {l : List (Gate V q)}
    (hl : l.Sublist (Fs.map Prod.snd).flatten) : ∃ Fs' : List (ℕ × List (Gate V q)),
      WeakLayerList dist K M C ℓ X₀ c Fs' ∧ (Fs'.map Prod.snd).flatten = l := by
  obtain ⟨Fs', h1, h2⟩ : ∃ Fs' : List (ℕ × List (Gate V q)),
      List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2) Fs' Fs ∧ (Fs'.map Prod.snd).flatten = l := by
    clear h
    induction Fs generalizing l with
    | nil => exact ⟨[], .nil, (List.sublist_nil.mp hl).symm⟩
    | cons p Fs ih =>
      rw [List.map_cons, List.flatten_cons] at hl
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hl
      obtain ⟨Fs', h3, rfl⟩ := ih h2
      exact ⟨(p.1, l₁) :: Fs', .cons ⟨rfl, h1⟩ h3, rfl⟩
  exact ⟨Fs', h.subperm (h1.imp fun _ _ h => ⟨h.1, h.2.subperm⟩), h2⟩

theorem tail (h : WeakLayerList dist K M C ℓ X₀ c (p :: Fs)) : WeakLayerList dist K M C ℓ X₀ c Fs where
  comm p' hp' := h.comm p' (List.mem_cons_of_mem _ hp')
  le_len p' hp' := h.le_len p' (List.mem_cons_of_mem _ hp')
  len_le p' hp' := h.len_le p' (List.mem_cons_of_mem _ hp')
  diam p' hp' := h.diam p' (List.mem_cons_of_mem _ hp')
  card_supp p' hp' := h.card_supp p' (List.mem_cons_of_mem _ hp')
  count p' hp' := h.count p' (List.mem_cons_of_mem _ hp')
  sorted := (List.pairwise_cons.mp h.sorted).2
  sum_len r hr := (List.Sublist.sum_le_sum (((List.sublist_cons_self p Fs).map _).filter _)
    fun _ _ => Nat.zero_le _).trans (h.sum_len r hr)
  size_le p' hp' := h.size_le p' (List.mem_cons_of_mem _ hp')

/-- The lengths of all layers up to a layer of the length `r`, in the order of the action. -/
theorem sum_le (h : WeakLayerList dist K M C ℓ X₀ c (p :: Fs)) :
    p.1 + (Fs.map Prod.fst).sum ≤ M * p.1 := by
  have h1 := h.sum_len p.1 (h.le_len p List.mem_cons_self)
  rwa [List.filter_eq_self.mpr fun s hs => ?_, List.map_cons, List.sum_cons] at h1
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hs
  rcases List.mem_cons.mp hp' with rfl | hp'
  · simp
  · simpa using (List.pairwise_cons.mp h.sorted).1 p' hp'

/-- The total length of the list. -/
theorem sum_le_mul (h : WeakLayerList dist K M C ℓ X₀ c Fs) : (Fs.map Prod.fst).sum ≤ M * X₀ := by
  rcases Fs with _ | ⟨p, Fs⟩
  · simp
  · rw [List.map_cons, List.sum_cons]
    exact h.sum_le.trans (Nat.mul_le_mul_left M (h.len_le p List.mem_cons_self))

/-- The number of layers. -/
theorem length_le_sum (h : WeakLayerList dist K M C ℓ X₀ c Fs) (hℓ : 1 ≤ ℓ) :
    Fs.length ≤ (Fs.map Prod.fst).sum := by
  induction Fs with
  | nil => simp
  | cons p Fs ih =>
    have h1 := h.le_len p List.mem_cons_self
    have h2 := ih h.tail
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- **The gates outside the forward cone of `Q` act on the input.** The product of the list is the product
of its gates near `Q` and of gates that do not meet `Q`, which act first. -/
theorem exists_near_far (h : WeakLayerList dist K M C ℓ X₀ c Fs) (hd : IsDist dist) (Q : Finset V) :
    ∃ (Ns : List (ℕ × List (Gate V q))) (F : List (Gate V q)) (Z : Finset V),
      List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2 ∧
        p'.2.length ≤ #(nearSet dist Q (K * (Fs.map Prod.fst).sum))) Ns Fs ∧
      (∀ g ∈ F, Disjoint g.supp Q) ∧ Q ⊆ Z ∧ Z ⊆ nearSet dist Q (K * (Fs.map Prod.fst).sum) ∧
      (∀ g ∈ (Ns.map Prod.snd).flatten, g.supp ⊆ Z) ∧
      gprod (Fs.map Prod.snd).flatten = gprod (Ns.map Prod.snd).flatten * gprod F := by
  induction Fs with
  | nil =>
    exact ⟨[], [], Q, .nil, by simp, Subset.rfl, subset_nearSet hd Q _, by simp, by simp⟩
  | cons p Fs ih =>
    obtain ⟨Ns, F, Z, h1, h2, h3, h4, h5, h6⟩ := ih h.tail
    set S := (Fs.map Prod.fst).sum with hS
    have hsum : K * ((p :: Fs).map Prod.fst).sum = K * S + K * p.1 := by
      rw [List.map_cons, List.sum_cons, ← hS]; ring
    have hZ' : nearSet dist Z (K * p.1) ⊆ nearSet dist Q (K * S + K * p.1) :=
      (nearSet_mono h4 le_rfl).trans (nearSet_nearSet_subset hd Q _ _)
    have hpm : p ∈ p :: Fs := List.mem_cons_self
    let near := p.2.filter fun g => decide (¬ Disjoint g.supp Z)
    let far := p.2.filter fun g => !decide (¬ Disjoint g.supp Z)
    have hfar : ∀ g ∈ far, Disjoint g.supp Z := fun g hg => by
      simpa using (List.mem_filter.mp hg).2
    refine ⟨(p.1, near) :: Ns, far ++ F, Z ∪ suppUnion Gate.supp near, ?_, fun g hg => ?_,
      h3.trans subset_union_left, ?_, fun g hg => ?_, ?_⟩
    · rw [hsum]
      refine .cons ⟨rfl, List.filter_sublist, (h.count p hpm Z).trans (card_le_card hZ')⟩
        (h1.imp fun p' p'' hp => ⟨hp.1, hp.2.1, hp.2.2.trans (card_le_card ?_)⟩)
      exact nearSet_mono Subset.rfl (Nat.le_add_right _ _)
    · rcases List.mem_append.mp hg with hg | hg
      · exact disjoint_of_subset_right h3 (hfar g hg)
      · exact h2 g hg
    · rw [hsum]
      refine union_subset (h4.trans (nearSet_mono Subset.rfl (Nat.le_add_right _ _)))
        (suppUnion_subset_iff.mpr fun g hg y hy => hZ' ?_)
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (by simpa using hg2)
      exact mem_nearSet.mpr ⟨z, hz2, h.diam p hpm g hg1 z hz1 y hy⟩
    · rw [List.map_cons, List.flatten_cons, List.mem_append] at hg
      rcases hg with hg | hg
      · exact (subset_suppUnion hg).trans subset_union_right
      · exact (h5 g hg).trans subset_union_left
    · have e1 : gprod p.2 = gprod near * gprod far := by
        have := gprod_eq_filter_mul_filter (fun g => decide (¬ Disjoint g.supp Z)) id p.2
          ((h.comm p hpm).imp fun hc _ _ => hc)
        simpa only [List.map_id] using this
      have e2 : gprod far * gprod (Ns.map Prod.snd).flatten =
          gprod (Ns.map Prod.snd).flatten * gprod far :=
        (commute_gprod_of_disjoint (supportedOn_gprod h5) hfar).symm.eq
      rw [List.map_cons, List.flatten_cons, gprod_append, h6, e1, List.map_cons, List.flatten_cons,
        gprod_append, gprod_append]
      calc gprod near * gprod far * (gprod (Ns.map Prod.snd).flatten * gprod F)
          = gprod near * (gprod far * gprod (Ns.map Prod.snd).flatten) * gprod F := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

end WeakLayerList

/-! ### The estimate for one layer, in numbers -/

namespace WeightConcentration

/-- The number of wrong letters that is allowed after layers of total length `S`. The first term grows in
proportion to the length. The second one leaves room for the short lengths, which may be much smaller than
`log X`. -/
def allowance (a X S : ℝ) : ℝ := a / 2 * (S / X + 1 - 1 / (1 + S))

/-- The two inequalities for one layer of the length `r` after layers of total length `S`. Here `D` bounds
the cost of the layer near the set, `c log r / (2 C r)` is the exponential weight, `n lg / X` is the rate, and
`c a n / (8 C (1 + S)²)` is reserved for the costs of the layers that come after the total length `S`. -/
theorem layer_numbers {c a n B M C X r S lg D : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hC : 1 ≤ C) (hX : 0 < X) (hr : 1 ≤ r) (hS : 0 ≤ S) (hSr : r + S ≤ M * r) (hlg : 1 ≤ lg)
    (hlr : lg ≤ Real.log r) (hD : D = B * n * Real.exp (-(c / 2 * (r * Real.log r))))
    (hB : 0 ≤ B)
    (hθ : 16 * B * M ^ 3 * r ^ 3 * Real.exp (-(c / 2 * (r * Real.log r))) ≤ c * a / (8 * C)) :
    2 * D + c * a / (8 * C) * n / (1 + (r + S)) ^ 2 ≤ c * a / (8 * C) * n / (1 + S) ^ 2 ∧
    2 * D + (c * a / (4 * C) * (n * lg / X) + c * a / (8 * C) * n / (1 + (r + S)) ^ 2) ≤
      c * Real.log r / (2 * C * r) * (allowance (a * n) X (r + S) - allowance (a * n) X S) := by
  set e := Real.exp (-(c / 2 * (r * Real.log r))) with he
  set γ := c * a / (8 * C) with hγ
  have he0 : 0 < e := Real.exp_pos _
  have hγ0 : 0 ≤ γ := by positivity
  set x := 1 + S with hx
  set y := 1 + (r + S) with hy
  have hx1 : 1 ≤ x := by linarith
  have hyx : x + 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  -- the cost of the layer
  have hyM : y ≤ 2 * M * r := by nlinarith
  have h1 : 2 * D ≤ γ * n / y ^ 3 := by
    rw [le_div_iff₀ (by positivity), hD]
    have h2 : y ^ 3 ≤ (2 * M * r) ^ 3 := pow_le_pow_left₀ hy0.le hyM 3
    calc 2 * (B * n * e) * y ^ 3 ≤ 2 * (B * n * e) * (2 * M * r) ^ 3 := by gcongr
      _ = 16 * B * M ^ 3 * r ^ 3 * e * n := by ring
      _ ≤ γ * n := mul_le_mul_of_nonneg_right hθ hn
  have h3 : 1 / y ^ 3 + 1 / y ^ 2 ≤ 1 / x ^ 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : x ^ 2 ≤ (y - 1) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
    have h5 : (y - 1) ^ 2 * (y + 1) ≤ y ^ 3 := by nlinarith
    have h6 : x ^ 2 * (y + 1) ≤ y ^ 3 := (mul_le_mul_of_nonneg_right h4 (by linarith)).trans h5
    calc (1 * y ^ 2 + y ^ 3 * 1) * x ^ 2 = y ^ 2 * (x ^ 2 * (y + 1)) := by ring
      _ ≤ y ^ 2 * y ^ 3 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 1 * (y ^ 3 * y ^ 2) := by ring
  constructor
  · calc 2 * D + γ * n / y ^ 2 ≤ γ * n / y ^ 3 + γ * n / y ^ 2 := by gcongr
      _ = γ * n * (1 / y ^ 3 + 1 / y ^ 2) := by ring
      _ ≤ γ * n * (1 / x ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · have h7 : allowance (a * n) X (r + S) - allowance (a * n) X S =
        a * n / 2 * (r / X + r / (x * y)) := by
      have h8 : r / (x * y) = 1 / x - 1 / y := by
        rw [div_sub_div _ _ hx0.ne' hy0.ne']
        congr 1
        rw [hx, hy]; ring
      rw [h8, allowance, allowance, ← hx, ← hy]
      ring
    have h9 : c * Real.log r / (2 * C * r) * (a * n / 2 * (r / X + r / (x * y))) =
        c * a / (4 * C) * n * Real.log r / X + c * a / (4 * C) * n * Real.log r / (x * y) := by
      have hr0 : r ≠ 0 := by linarith
      have hC0 : C ≠ 0 := by linarith
      field_simp
      ring
    have hl0 : 0 ≤ Real.log r := by linarith
    have h10 : c * a / (4 * C) * (n * lg / X) ≤ c * a / (4 * C) * n * Real.log r / X := by
      have h11 : c * a / (4 * C) * n * lg / X ≤ c * a / (4 * C) * n * Real.log r / X := by gcongr
      calc c * a / (4 * C) * (n * lg / X) = c * a / (4 * C) * n * lg / X := by ring
        _ ≤ _ := h11
    have h12 : γ * n / y ^ 3 + γ * n / y ^ 2 ≤ c * a / (4 * C) * n * Real.log r / (x * y) := by
      have h13 : γ * n / y ^ 3 ≤ γ * n / y ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h14 : c * a / (4 * C) = 2 * γ := by
        rw [hγ]
        have hC0 : C ≠ 0 := by linarith
        field_simp
        ring
      have h15 : 2 * γ * n * 1 / (y * y) ≤ 2 * γ * n * Real.log r / (x * y) := by
        gcongr
        · linarith
        · linarith
      calc _ ≤ γ * n / y ^ 2 + γ * n / y ^ 2 := by gcongr
        _ = 2 * γ * n * 1 / (y * y) := by ring
        _ ≤ _ := by rw [h14]; exact h15
    rw [h7, h9]
    linarith

end WeightConcentration

namespace WeakLayerList
open WeightConcentration
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M C ℓ X₀ : ℕ} {c : ℝ}
  {Fs : List (ℕ × List (Gate V q))}

/-- **The layers near `Q`, one after the other.** The layer of the length `r` is estimated with the weight
`e^{s M}`, `s = c log r / (2 C r)`. So the weight decreases along the list, and every layer has its own. -/
theorem vnorm_heavy_near_le (h : WeakLayerList dist K M C ℓ X₀ c Fs) (hc : 0 < c) (hC : 1 ≤ C) {α : ℝ}
    (hα : 0 ≤ α) {W : ℕ} {n B : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B) (hW : (W : ℝ) ≤ B * n) {X : ℝ} (hX : 0 < X)
    (hℓ : 1 ≤ ℓ) (hlog : 1 ≤ Real.log ℓ)
    (hθ : ∀ r : ℕ, ℓ ≤ r → 16 * B * (M : ℝ) ^ 3 * (r : ℝ) ^ 3 *
      Real.exp (-(c / 2 * (r * Real.log r))) ≤ c * α / (8 * C))
    {Ns : List (ℕ × List (Gate V q))}
    (hNs : List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Sublist p.2 ∧ p'.2.length ≤ W) Ns Fs)
    {w : Word V q} {Q : Finset V} {u : Word V q → ℂ} (hu : heavyProj w Q 0 *ᵥ u = 0) :
    vnorm (heavyProj w Q (allowance (α * n) X (Fs.map Prod.fst).sum) *ᵥ
        (gprod (Ns.map Prod.snd).flatten *ᵥ u)) ≤
      Fs.length * Real.exp (-(c * α / (4 * C) * (n * Real.log ℓ / X) +
        c * α / (8 * C) * n / (1 + ((Fs.map Prod.fst).sum : ℕ)) ^ 2)) *
          vnorm (gprod (Ns.map Prod.snd).flatten *ᵥ u) := by
  induction hNs with
  | nil =>
    have e : allowance (α * n) X ((([] : List (ℕ × List (Gate V q))).map Prod.fst).sum : ℕ) = 0 := by
      simp [allowance]
    rw [e, List.map_nil, List.flatten_nil, gprod_nil, one_mulVec, hu, vnorm_zero]
    simp
  | @cons p' p Ns Fs hp _ ih =>
    have ih := ih h.tail
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hpm : p ∈ p :: Fs := List.mem_cons_self
    have hrℓ := h.le_len p hpm
    have hr1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hℓ.trans hrℓ
    have hlr : Real.log ℓ ≤ Real.log p.1 :=
      Real.log_le_log (by exact_mod_cast hℓ) (by exact_mod_cast hrℓ)
    set S := (Fs.map Prod.fst).sum with hS
    have hsum : ((((p :: Fs).map Prod.fst).sum : ℕ) : ℝ) = p.1 + S := by
      rw [List.map_cons, List.sum_cons, ← hS]; push_cast; rfl
    have hSr : (p.1 : ℝ) + S ≤ M * p.1 := by exact_mod_cast h.sum_le
    set e := Real.exp (-(c / 2 * (p.1 * Real.log p.1))) with he
    have he0 : 0 < e := Real.exp_pos _
    set D := B * n * e with hD
    set s := c * Real.log p.1 / (2 * C * p.1) with hs
    have hlog0 : 0 ≤ Real.log p.1 := by linarith
    have hs0 : 0 ≤ s := by positivity
    have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
    have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    obtain ⟨hn1, hn2⟩ := layer_numbers (lg := Real.log ℓ) hc hα hn hC1 hX hr1 (Nat.cast_nonneg S) hSr
      hlog hlr hD hB (hθ p.1 hrℓ)
    -- the sizes of the gates of the layer, with the weight
    have hsz : ∀ g ∈ p'.2, Real.exp (s * #g.supp) * g.size ≤ e := fun g hg => by
      have h1 := h.size_le p hpm g (hp2.subset hg)
      have h2 : (#g.supp : ℝ) ≤ C * p.1 ^ 2 := by exact_mod_cast h.card_supp p hpm g (hp2.subset hg)
      calc Real.exp (s * #g.supp) * g.size
          ≤ Real.exp (s * (C * p.1 ^ 2)) * Real.exp (-(c * (p.1 * Real.log p.1))) :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hs0)) h1 g.size_nonneg
              (Real.exp_pos _).le
        _ = e := by
          rw [← Real.exp_add, he]
          congr 1
          have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
          rw [hs]
          field_simp
          ring
    have hsum1 : (p'.2.map fun g => Real.exp (s * #g.supp) * g.size).sum ≤ D := by
      refine (List.sum_le_card_nsmul _ e fun x hx => ?_).trans ?_
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact hsz g hg
      · rw [List.length_map, nsmul_eq_mul]
        have : (p'.2.length : ℝ) ≤ W := by exact_mod_cast hp3
        exact mul_le_mul_of_nonneg_right (this.trans hW) he0.le
    have hsum2 : (p'.2.map Gate.size).sum ≤ D := by
      refine (List.sum_le_sum fun g _ => ?_).trans hsum1
      exact le_mul_of_one_le_left g.size_nonneg (Real.one_le_exp (by positivity))
    -- one step
    set A := gprod p'.2 with hA
    set v := gprod (Ns.map Prod.snd).flatten *ᵥ u with hv
    have e1 : gprod ((p' :: Ns).map Prod.snd).flatten *ᵥ u = A *ᵥ v := by
      rw [List.map_cons, List.flatten_cons, gprod_append, ← mulVec_mulVec]
    set T := c * α / (4 * C) * (n * Real.log ℓ / X) with hT
    set b := allowance (α * n) X (p.1 + S) - allowance (α * n) X S with hb
    have hstep := vnorm_heavy_step (w := w) (Q := Q) (A := A) (Ai := ginv p'.2) (u := v)
      (a := allowance (α * n) X S) (b := b) (s := s) (D := D)
      (ε := Fs.length * Real.exp (-(T + c * α / (8 * C) * n / (1 + (S : ℝ)) ^ 2))) hs0
      (ginv_mul_gprod _)
      ((norm_gprod_le_exp fun g _ => g.costLE_size).trans (Real.exp_le_exp.mpr hsum2))
      ((norm_ginv_le_exp fun g _ => g.costLE_size).trans (Real.exp_le_exp.mpr hsum2))
      ((norm_expWeight_gprod_le w Q hs0 _).trans (Real.exp_le_exp.mpr hsum1)) (by positivity) ih
    rw [hsum, e1]
    have e2 : allowance (α * n) X S + b = allowance (α * n) X (p.1 + S) := by rw [hb]; ring
    rw [e2] at hstep
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _))
    -- the numbers
    set G := c * α / (8 * C) * n / (1 + ((p.1 : ℝ) + S)) ^ 2 with hG
    have h3 : Real.exp (2 * D) * Real.exp (-(s * b)) ≤ Real.exp (-(T + G)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (2 * D) * Real.exp (-(T + c * α / (8 * C) * n / (1 + (S : ℝ)) ^ 2)) ≤
        Real.exp (-(T + G)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (2 * D) * (Real.exp (-(s * b)) +
          Fs.length * Real.exp (-(T + c * α / (8 * C) * n / (1 + (S : ℝ)) ^ 2)))
        = Real.exp (2 * D) * Real.exp (-(s * b)) + Fs.length * (Real.exp (2 * D) *
            Real.exp (-(T + c * α / (8 * C) * n / (1 + (S : ℝ)) ^ 2))) := by ring
      _ ≤ Real.exp (-(T + G)) + Fs.length * Real.exp (-(T + G)) := by gcongr
      _ = _ := by rw [List.length_cons]; push_cast; ring

/-- **Weight concentration with explicit constants**, Eqs. (572)–(578). Let `ψ` be the product of the gates
applied to the word `w`. The component of `ψ` with more than `α #Q` wrong letters in `Q` has norm at most
`J e^{-c α #Q log ℓ / (4 C M X₀)} ‖ψ‖`, where `J` is the number of layers. At most `B #Q` sites lie within
distance `K S` of `Q`, where `S` is the sum of the lengths. The condition `hθ` involves only constants and the
first length `ℓ`. -/
theorem vnorm_heavyProj_le (h : WeakLayerList dist K M C ℓ X₀ c Fs) (hd : IsDist dist) (hc : 0 < c)
    (hM : 1 ≤ M) (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) (hlog : 1 ≤ Real.log ℓ) {α B : ℝ} (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hθ : ∀ r : ℕ, ℓ ≤ r → 16 * B * (M : ℝ) ^ 3 * (r : ℝ) ^ 3 *
      Real.exp (-(c / 2 * (r * Real.log r))) ≤ c * α / (8 * C))
    {Q : Finset V} (hQ : (#(nearSet dist Q (K * (Fs.map Prod.fst).sum)) : ℝ) ≤ B * #Q) (w : Word V q) :
    vnorm (heavyProj w Q (α * #Q) *ᵥ (gprod (Fs.map Prod.snd).flatten *ᵥ Pi.single w 1)) ≤
      Fs.length * Real.exp (-(c * α / (4 * C * M) * (#Q * Real.log ℓ / X₀))) *
        vnorm (gprod (Fs.map Prod.snd).flatten *ᵥ (Pi.single w 1 : Word V q → ℂ)) := by
  rcases Nat.eq_zero_or_pos X₀ with hX0 | hX0
  · -- there are no layers
    have hF : Fs = [] := by
      rcases Fs with _ | ⟨p, Fs⟩
      · rfl
      · have h1 := h.le_len p List.mem_cons_self
        have h2 := h.len_le p List.mem_cons_self
        omega
    subst hF
    have h1 : heavyProj w Q (α * #Q) *ᵥ (Pi.single w 1 : Word V q → ℂ) = 0 := by
      funext v
      rw [heavyProj_mulVec]
      by_cases hv : v = w
      · rw [hv, wrongCount_eq_zero fun _ _ => rfl, if_neg]
        · rfl
        · push_cast; exact not_lt.mpr (by positivity)
      · rw [Pi.single_eq_of_ne hv]; simp
    rw [List.map_nil, List.flatten_nil, gprod_nil, one_mulVec, h1, vnorm_zero]
    simp
  obtain ⟨Ns, F, Z, h1, h2, -, -, -, h6⟩ := h.exists_near_far hd Q
  set u := gprod F *ᵥ (Pi.single w 1 : Word V q → ℂ) with hu
  have hu0 : heavyProj w Q 0 *ᵥ u = 0 := by
    funext v
    rw [heavyProj_mulVec]
    by_cases hv : AgreeOn Q v w
    · rw [wrongCount_eq_zero hv, if_neg (by simp)]; rfl
    · have h3 : u v = 0 := by
        rw [hu, mulVec_single_one]
        exact (supportedOn_gprod (Z := Qᶜ) fun g hg =>
          subset_compl_iff_disjoint_right.mpr (h2 g hg)).zero v w fun hoff => hv fun x hx =>
            hoff x (by simpa using hx)
      rw [h3]; simp
  have hS : (Fs.map Prod.fst).sum ≤ M * X₀ := h.sum_le_mul
  have hXM : (0 : ℝ) < M * X₀ := by
    have h8 : (0 : ℝ) < M := by exact_mod_cast hM
    have h9 : (0 : ℝ) < X₀ := by exact_mod_cast hX0
    positivity
  have h8 := h.vnorm_heavy_near_le hc hC hα (Nat.cast_nonneg #Q) hB hQ hXM hℓ hlog hθ h1 hu0
  have e1 : gprod (Fs.map Prod.snd).flatten *ᵥ (Pi.single w 1 : Word V q → ℂ) =
      gprod (Ns.map Prod.snd).flatten *ᵥ u := by rw [h6, hu, mulVec_mulVec]
  rw [e1]
  have h9 : allowance (α * #Q) (M * X₀) ((Fs.map Prod.fst).sum : ℕ) ≤ α * #Q := by
    have h10 : (((Fs.map Prod.fst).sum : ℕ) : ℝ) / (M * X₀) ≤ 1 := by
      rw [div_le_one hXM]
      exact_mod_cast hS
    have h11 : 0 ≤ 1 / (1 + (((Fs.map Prod.fst).sum : ℕ) : ℝ)) := by positivity
    have h12 : 0 ≤ α * #Q := by positivity
    rw [allowance]
    nlinarith
  refine (vnorm_heavyProj_anti h9 _).trans (h8.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) (vnorm_nonneg _)))
  have h13 : c * α / (4 * C * M) * (#Q * Real.log ℓ / X₀) =
      c * α / (4 * C) * (#Q * Real.log ℓ / (M * X₀)) := by
    have h14 : (M : ℝ) ≠ 0 := by positivity
    have h15 : (X₀ : ℝ) ≠ 0 := by positivity
    have h16 : (C : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h13]
  have h17 : 0 ≤ c * α / (8 * C) * #Q / (1 + (((Fs.map Prod.fst).sum : ℕ) : ℝ)) ^ 2 := by positivity
  linarith

end WeakLayerList

/-! ### Large lengths -/

namespace WeightConcentration

/-- The two conditions on the first length. -/
theorem exists_large_length {c g b A : ℝ} (hc : 0 < c) (hg : 0 < g) (hb : 0 < b) (hA : 0 ≤ A) (M : ℕ) :
    ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧ ∀ r : ℕ, ℓ₀ ≤ r →
      A * (r : ℝ) ^ 3 * Real.exp (-(c / 2 * (r * Real.log r))) ≤ g ∧ M * (r : ℝ) ≤ Real.exp (b * r) := by
  have h1 : Filter.Tendsto (fun r : ℕ => A * ((r : ℝ) ^ 3 * Real.exp (-(r : ℝ)))) Filter.atTop (nhds 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      tendsto_natCast_atTop_atTop).const_mul A
    simpa using this
  have h2 : Filter.Tendsto (fun r : ℕ => c / 2 * Real.log r) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have h3 : Filter.Tendsto (fun r : ℕ => (r : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp ((h1.eventually_le_const hg).and
    ((h2.eventually_ge_atTop 1).and (h3.eventually_ge_atTop (2 * M / b ^ 2))))
  refine ⟨max r₁ 3, le_max_right _ _, fun r hr => ?_⟩
  obtain ⟨h4, h5, h6⟩ := hr₁ r ((le_max_left _ _).trans hr)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor
  · refine le_trans ?_ h4
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity)) hA
    have := mul_le_mul_of_nonneg_left h5 hr0
    linarith
  · have h7 := Real.quadratic_le_exp_of_nonneg (x := b * r) (by positivity)
    have h8 : 2 * M ≤ r * b ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h6
    have h9 := mul_le_mul_of_nonneg_right h8 hr0
    have h10 : 0 ≤ b * r := by positivity
    nlinarith

/-- A side that is a large multiple of the longest length gives every rate. -/
theorem exists_side_factor {c₁ : ℝ} (hc₁ : 0 < c₁) (a : ℝ) : ∃ D : ℕ, 1 ≤ D ∧ ∀ {N X₀ : ℕ} {lg : ℝ}, 1 ≤ lg →
    D * X₀ ≤ N → Real.exp (-(c₁ * ((N : ℝ) ^ 2 * lg / X₀))) ≤ Real.exp (-(a * X₀)) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (|a| / c₁)
  refine ⟨D + 1, Nat.le_add_left 1 D, fun {N X₀ lg} hlg hN => Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  rcases Nat.eq_zero_or_pos X₀ with h0 | h0
  · rw [h0]; simp
  have hX : (0 : ℝ) < X₀ := by exact_mod_cast h0
  have hN' : ((D : ℝ) + 1) * X₀ ≤ N := by exact_mod_cast hN
  have h1 : |a| ≤ c₁ * D := by rwa [div_le_iff₀ hc₁, mul_comm] at hD
  have h2 : ((D : ℝ) + 1) * X₀ ^ 2 ≤ (N : ℝ) ^ 2 * lg := by
    have h3 : (((D : ℝ) + 1) * X₀) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN' 2
    have h4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * lg := le_mul_of_one_le_right (by positivity) hlg
    have h5 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have h6 : ((D : ℝ) + 1) * X₀ ^ 2 ≤ (((D : ℝ) + 1) * X₀) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith
  have h7 : ((D : ℝ) + 1) * X₀ ≤ (N : ℝ) ^ 2 * lg / X₀ := by
    rw [le_div_iff₀ hX]
    linarith
  calc a * X₀ ≤ |a| * X₀ := mul_le_mul_of_nonneg_right (le_abs_self a) hX.le
    _ ≤ c₁ * D * X₀ := mul_le_mul_of_nonneg_right h1 hX.le
    _ ≤ c₁ * (((D : ℝ) + 1) * X₀) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 hc₁.le

end WeightConcentration

/-- Larger constants. -/
theorem WeakLayerList.mono {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ}
    {K M M' C C' ℓ X₀ : ℕ} {c : ℝ} {Fs : List (ℕ × List (Gate V q))} (h : WeakLayerList dist K M C ℓ X₀ c Fs)
    (hM : M ≤ M') (hC : C ≤ C') : WeakLayerList dist K M' C' ℓ X₀ c Fs :=
  { h with
    card_supp := fun p hp g hg => (h.card_supp p hp g hg).trans (Nat.mul_le_mul_right _ hC)
    sum_len := fun r hr => (h.sum_len r hr).trans (Nat.mul_le_mul_right _ hM) }

/-- **Weight concentration after a weak preparation.** Let `Φ` be the unit vector in the direction of
`g_1 ⋯ g_n |w⟩`, where the `g_i` form a sublist of a list of weak layers with lengths between `ℓ ≥ ℓ₀` and
`X₀`. Let `Q` be a set of at least `X₀²` sites such that at most `B #Q` sites lie within distance `K M X₀` of
`Q`. Then the component of `Φ` with more than `α #Q` wrong letters in `Q` has norm at most
`e^{-c₁ #Q log ℓ / X₀}`.

The threshold `ℓ₀` depends only on the constants. In particular `ℓ` may be much smaller than `log X₀`. -/
theorem exists_weight_concentration (K M C : ℕ) {c α B : ℝ} (hc : 0 < c) (hα : 0 < α) (hB : 0 ≤ B) :
    ∃ (ℓ₀ : ℕ) (c₁ : ℝ), 3 ≤ ℓ₀ ∧ 0 < c₁ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ X₀ : ℕ}
      {Fs : List (ℕ × List (Gate V q))}, ℓ₀ ≤ ℓ → IsDist dist → WeakLayerList dist K M C ℓ X₀ c Fs →
      ∀ {Q : Finset V}, X₀ ^ 2 ≤ #Q → (#(nearSet dist Q (K * M * X₀)) : ℝ) ≤ B * #Q →
      ∀ {l : List (Gate V q)}, l.Sublist (Fs.map Prod.snd).flatten →
      ∀ (w : Word V q) {Φ : Word V q → ℂ}, vnorm Φ = 1 →
        (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
        vnorm (heavyProj w Q (α * #Q) *ᵥ Φ) ≤ Real.exp (-(c₁ * (#Q * Real.log ℓ / X₀))) := by
  set g := c * α / (8 * ((C + 1 : ℕ) : ℝ)) with hg
  set c₁ := c * α / (8 * ((C + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) with hc₁
  have hg0 : 0 < g := by positivity
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨ℓ₀, h1, h2⟩ := WeightConcentration.exists_large_length (A := 16 * B * ((M + 1 : ℕ) : ℝ) ^ 3) hc hg0
    hc₁0 (by positivity) (M + 1)
  refine ⟨ℓ₀, c₁, h1, hc₁0, fun {V} _ _ {q dist ℓ X₀ Fs₀} hℓ hd h₀ {Q} hXQ hQ {l} hl w {Φ} hΦ hz => ?_⟩
  obtain ⟨Fs, h, rfl⟩ := h₀.exists_of_sublist hl
  have hℓ1 : 1 ≤ ℓ := by omega
  have hlog : 1 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast hℓ1)]
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h1.trans hℓ
    linarith [Real.exp_one_lt_d9]
  have hQ' : (#(nearSet dist Q (K * (Fs.map Prod.fst).sum)) : ℝ) ≤ B * #Q := by
    refine le_trans ?_ hQ
    have h3 : K * (Fs.map Prod.fst).sum ≤ K * M * X₀ := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left K h.sum_le_mul
    exact_mod_cast card_le_card (nearSet_mono Subset.rfl h3)
  have h' := h.mono (Nat.le_succ M) (Nat.le_succ C)
  have h3 := h'.vnorm_heavyProj_le hd hc (Nat.le_add_left 1 M) (Nat.le_add_left 1 C) hℓ1 hlog hα.le hB
    (fun r hr => (h2 r (hℓ.trans hr)).1) hQ' w
  -- the number of layers is absorbed by half of the exponent
  have h4 : (Fs.length : ℝ) * Real.exp (-(c * α / (4 * ((C + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) *
      (#Q * Real.log ℓ / X₀))) ≤ Real.exp (-(c₁ * (#Q * Real.log ℓ / X₀))) := by
    rcases Fs.eq_nil_or_concat with hF | ⟨Fs₁, p, hF⟩
    · rw [hF]; simp [(Real.exp_pos _).le]
    have hpm : p ∈ Fs := by rw [hF]; simp
    have hℓX : ℓ₀ ≤ X₀ := hℓ.trans ((h.le_len p hpm).trans (h.len_le p hpm))
    have hX0 : (0 : ℝ) < X₀ := by
      have : 0 < X₀ := by omega
      exact_mod_cast this
    have h5 : (Fs.length : ℝ) ≤ Real.exp (c₁ * X₀) := by
      refine le_trans ?_ (h2 X₀ hℓX).2
      exact_mod_cast (h'.length_le_sum hℓ1).trans h'.sum_le_mul
    have h6 : (X₀ : ℝ) ≤ #Q * Real.log ℓ / X₀ := by
      rw [le_div_iff₀ hX0]
      have h7 : (X₀ : ℝ) ^ 2 ≤ #Q := by exact_mod_cast hXQ
      calc (X₀ : ℝ) * X₀ = X₀ ^ 2 := (sq _).symm
        _ ≤ #Q := h7
        _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hlog
    have h8 : c * α / (4 * ((C + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) = 2 * c₁ := by
      rw [hc₁]
      field_simp
      ring
    rw [h8]
    calc _ ≤ Real.exp (c₁ * (#Q * Real.log ℓ / X₀)) *
          Real.exp (-(2 * c₁ * (#Q * Real.log ℓ / X₀))) := by
          refine mul_le_mul_of_nonneg_right (h5.trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left h6 hc₁0.le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨z, rfl⟩ := hz
  rw [vnorm_smul] at hΦ
  rw [mulVec_smul, vnorm_smul]
  calc ‖z‖ * vnorm (heavyProj w Q (α * #Q) *ᵥ (gprod (Fs.map Prod.snd).flatten *ᵥ Pi.single w 1))
      ≤ ‖z‖ * (Real.exp (-(c₁ * (#Q * Real.log ℓ / X₀))) *
          vnorm (gprod (Fs.map Prod.snd).flatten *ᵥ (Pi.single w 1 : Word V q → ℂ))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 (vnorm_nonneg _)))
          (norm_nonneg z)
    _ = Real.exp (-(c₁ * (#Q * Real.log ℓ / X₀))) *
          (‖z‖ * vnorm (gprod (Fs.map Prod.snd).flatten *ᵥ (Pi.single w 1 : Word V q → ℂ))) := by ring
    _ = _ := by rw [hΦ, mul_one]

/-- On a lattice with polynomial growth the neighborhood of a set in a ball is not larger than a ball. -/
theorem card_nearSet_le {V : Type*} [Fintype V] {dist : V → V → ℕ} (hd : IsDist dist) {D dim R₀ : ℕ}
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) {Q : Finset V} {x : V}
    (hQ : ∀ y ∈ Q, dist x y ≤ R₀) (R : ℕ) : #(nearSet dist Q R) ≤ D * (1 + (R₀ + R)) ^ dim := by
  refine (card_le_card fun z hz => ?_).trans (hball x (R₀ + R))
  obtain ⟨y, hy, h⟩ := mem_nearSet.mp hz
  exact mem_distBall.mpr ((hd.triangle x y z).trans (add_le_add (hQ y hy) h))

/-- **Weight concentration on a lattice with quadratic growth**, for any set `Q` of at least `N²` sites in a
ball of radius `A₀ N`, with `N ≥ X₀`. -/
theorem exists_weight_concentration_of_growth (K M C D A₀ : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ (ℓ₀ : ℕ) (c₁ : ℝ), 3 ≤ ℓ₀ ∧ 0 < c₁ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {ℓ X₀ : ℕ}
      {Fs : List (ℕ × List (Gate V q))}, ℓ₀ ≤ ℓ → IsDist dist →
      (∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ 2) → WeakLayerList dist K M C ℓ X₀ c Fs →
      ∀ {N : ℕ}, X₀ ≤ N → 1 ≤ N →
      ∀ {Q : Finset V} {x : V}, (∀ y ∈ Q, dist x y ≤ A₀ * N) → N ^ 2 ≤ #Q →
      ∀ {l : List (Gate V q)}, l.Sublist (Fs.map Prod.snd).flatten →
      ∀ (w : Word V q) {Φ : Word V q → ℂ}, vnorm Φ = 1 →
        (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
        vnorm (heavyProj w Q (α * #Q) *ᵥ Φ) ≤ Real.exp (-(c₁ * (#Q * Real.log ℓ / X₀))) := by
  obtain ⟨ℓ₀, c₁, h1, h2, h3⟩ := exists_weight_concentration K M C
    (B := (D * (1 + A₀ + K * M) ^ 2 : ℕ)) hc hα (Nat.cast_nonneg _)
  refine ⟨ℓ₀, c₁, h1, h2, fun {V} _ _ {q dist ℓ X₀ Fs} hℓ hd hball h {N} hXN hN {Q x} hQ hNQ {l} hl w {Φ}
    hΦ hz => h3 hℓ hd h ((Nat.pow_le_pow_left hXN 2).trans hNQ) ?_ hl w hΦ hz⟩
  have h4 : #(nearSet dist Q (K * M * X₀)) ≤ D * (1 + A₀ + K * M) ^ 2 * #Q := by
    refine (card_nearSet_le hd hball hQ _).trans ?_
    have h5 : 1 + (A₀ * N + K * M * X₀) ≤ (1 + A₀ + K * M) * N := by
      have := Nat.mul_le_mul_left (K * M) hXN
      calc 1 + (A₀ * N + K * M * X₀) ≤ N + (A₀ * N + K * M * N) := by omega
        _ = _ := by ring
    calc D * (1 + (A₀ * N + K * M * X₀)) ^ 2 ≤ D * ((1 + A₀ + K * M) * N) ^ 2 :=
          Nat.mul_le_mul_left D (Nat.pow_le_pow_left h5 2)
      _ = D * (1 + A₀ + K * M) ^ 2 * N ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hNQ
  exact_mod_cast h4

/-! ### The list of Section 20.1 without its frame -/

/-- **The framed list satisfies the hypotheses.** Remove the unitary gates of the first length from a list
`PreparationList` and conjugate the other gates with the unitaries that act before them. The result is a list
of weak layers with the same lengths and sizes. The lattice has quadratic growth. By `WeakLayerList.subperm`
the same holds for all sublists, and after a reordering inside the layers. -/
theorem PreparationList.weakLayerList {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ}
    {K M ℓ X₀ D : ℕ} {c : ℝ} {Ls : List (ℕ × List (Gate V q))} (h : PreparationList dist K M ℓ c Ls)
    (hX : ∀ p ∈ Ls, p.1 ≤ X₀) (hd : IsDist dist) (hℓ : 1 ≤ ℓ)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ 2) :
    WeakLayerList dist (K + 2 * (K * M)) M (D * (1 + (K + 2 * (K * M))) ^ 2) ℓ X₀ c
      (LocalProjection.framedLayers ℓ Ls) := by
  have hrad : ∀ p' ∈ LocalProjection.framedLayers ℓ Ls, ℓ ≤ p'.1 := fun p' hp' => by
    obtain ⟨p, hp, _, _, h1, _⟩ := LocalProjection.mem_framedLayers hp'
    exact h1 ▸ h.le_len p hp
  have hdiam : ∀ p' ∈ LocalProjection.framedLayers ℓ Ls, ∀ g ∈ p'.2, ∀ x ∈ g.supp, ∀ y ∈ g.supp,
      dist x y ≤ (K + 2 * (K * M)) * p'.1 := fun p' hp' g' hg' x hx y hy => by
    obtain ⟨p, hp, Ls₂, hs, h1, m, hm, _, h2⟩ := LocalProjection.mem_framedLayers hp'
    rw [h2] at hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨z, hz, h3⟩ := LocalProjection.exists_dist_le_of_mem_cone hd h hs hx
    obtain ⟨z', hz', h4⟩ := LocalProjection.exists_dist_le_of_mem_cone hd h hs hy
    have h5 := h.diam p hp g (hm.subset hg) z hz z' hz'
    have h6 := hd.triangle x z y
    have h7 := hd.triangle z z' y
    have h8 : K * M * ℓ ≤ K * M * p'.1 := Nat.mul_le_mul_left _ (hrad p' hp')
    rw [hd.comm x z] at h6
    rw [← h1] at h5
    calc dist x y ≤ K * M * p'.1 + (K * p'.1 + K * M * p'.1) := by omega
      _ = _ := by ring
  refine ⟨fun p' hp' => ?_, hrad, fun p' hp' => ?_, hdiam, fun p' hp' g hg => ?_, fun p' hp' Z => ?_, ?_,
    fun r hr => ?_, fun p' hp' g' hg' => ?_⟩
  · obtain ⟨p, hp, Ls₂, _, _, m, hm, _, h2⟩ := LocalProjection.mem_framedLayers hp'
    rw [h2, List.pairwise_map]
    exact ((h.disjoint p hp).sublist hm).imp fun hd => Gate.commute_conj (Gate.commute hd) _
  · obtain ⟨p, hp, _, _, h1, _⟩ := LocalProjection.mem_framedLayers hp'
    exact h1 ▸ hX p hp
  · -- a set of diameter `K' r` lies in a ball
    rcases g.supp.eq_empty_or_nonempty with h1 | ⟨x, hx⟩
    · rw [h1]; simp
    have h2 : 1 ≤ p'.1 := hℓ.trans (hrad p' hp')
    calc #g.supp ≤ #(distBall dist x ((K + 2 * (K * M)) * p'.1)) :=
          card_le_card fun y hy => mem_distBall.mpr (hdiam p' hp' g hg x hx y hy)
      _ ≤ D * (1 + (K + 2 * (K * M)) * p'.1) ^ 2 := hball _ _
      _ ≤ D * ((1 + (K + 2 * (K * M))) * p'.1) ^ 2 := by
          refine Nat.mul_le_mul_left D (Nat.pow_le_pow_left ?_ 2)
          rw [Nat.add_mul 1]
          omega
      _ = _ := by ring
  · -- before the conjugation the supports are disjoint
    obtain ⟨p, hp, Ls₂, hs, h1, m, hm, _, h2⟩ := LocalProjection.mem_framedLayers hp'
    rw [h2, List.filter_map, List.length_map]
    refine length_le_card_of_pairwise_disjoint (S := Gate.supp)
      (((h.disjoint p hp).sublist hm).filter _) fun g hg => ?_
    have h5 := (List.mem_filter.mp hg).2
    simp only [Function.comp_apply, decide_eq_true_eq] at h5
    obtain ⟨y, hy, hyZ⟩ := Finset.not_disjoint_iff.mp h5
    obtain ⟨z, hz, hzy⟩ := LocalProjection.exists_dist_le_of_mem_cone hd h hs hy
    refine Finset.not_disjoint_iff.mpr ⟨z, hz, mem_nearSet.mpr ⟨y, hyZ, ?_⟩⟩
    rw [hd.comm y z]
    calc dist z y ≤ K * M * ℓ := hzy
      _ ≤ K * M * p'.1 := Nat.mul_le_mul_left _ (hrad p' hp')
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have h1 : (Ls.map Prod.fst).Pairwise fun s t => t ≤ s := List.pairwise_map.mpr h.sorted
    rw [← LocalProjection.map_fst_framedLayers ℓ Ls] at h1
    exact List.pairwise_map.mp h1
  · rw [LocalProjection.map_fst_framedLayers]
    exact h.sum_len r hr
  · obtain ⟨p, hp, Ls₂, _, h1, m, hm, hweak, h2⟩ := LocalProjection.mem_framedLayers hp'
    rw [h2] at hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Gate.size_conj_of_isUnitary fun g => LocalProjection.isUnitary_of_mem_frameGates, h1]
    exact (h.gates p hp g (hm.subset hg)).resolve_left (hweak g hg)

/-- The case of the torus. -/
theorem PreparationList.weakLayerList_torus {L q K M ℓ X₀ : ℕ} [NeZero L] {c : ℝ}
    {Ls : List (ℕ × List (Gate (Site L) q))} (h : PreparationList Site.dist K M ℓ c Ls)
    (hX : ∀ p ∈ Ls, p.1 ≤ X₀) (hℓ : 1 ≤ ℓ) :
    WeakLayerList Site.dist (K + 2 * (K * M)) M (4 * (1 + (K + 2 * (K * M))) ^ 2) ℓ X₀ c
      (LocalProjection.framedLayers ℓ Ls) :=
  h.weakLayerList hX Site.isDist hℓ card_distBall_site_le

/-! ### Squares on the torus -/

section Torus
variable {L : ℕ} [NeZero L]

theorem nearSet_site_eq_nbhd (Q : Finset (Site L)) (R : ℕ) : nearSet Site.dist Q R = nbhd Q R := by
  ext y; rw [mem_nearSet, mem_nbhd]

/-- The neighborhood of a square. -/
theorem card_nearSet_box_le (a b : ZMod L) (N R : ℕ) :
    #(nearSet Site.dist (box a b N N) R) ≤ (N + 2 * R) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have h1 : nearSet Site.dist (box a b N N) R = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨x, hx, -⟩ := mem_nearSet.mp hy
      obtain ⟨i, hi, -⟩ := mem_box.mp hx
      omega
    rw [h1]; simp
  obtain ⟨Z', h1, h2⟩ := (BoxLE.of_box a b hN hN le_rfl le_rfl).exists_thicken R
  refine (card_le_card fun y hy => h2 ?_).trans h1.card_le
  obtain ⟨x, hx, h3⟩ := mem_nearSet.mp hy
  exact mem_thicken.mpr ⟨x, hx, by rwa [Site.dist_comm]⟩

/-- **Weight concentration in a square of the torus**, for weak layers with lengths between `ℓ ≥ ℓ₀` and
`X₀ ≤ N`. At most `α N²` letters of a square of side `N` are wrong, up to an error `e^{-c₁ N² log ℓ / X₀}`. -/
theorem exists_weight_concentration_box (K M C : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ (ℓ₀ : ℕ) (c₁ : ℝ), 3 ≤ ℓ₀ ∧ 0 < c₁ ∧
    ∀ {L q ℓ X₀ : ℕ} [NeZero L] {Fs : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
      WeakLayerList Site.dist K M C ℓ X₀ c Fs → ∀ {N : ℕ}, X₀ ≤ N → N ≤ L →
      ∀ (a b : ZMod L) {l : List (Gate (Site L) q)}, l.Sublist (Fs.map Prod.snd).flatten →
      ∀ (w : Word (Site L) q) {Φ : Word (Site L) q → ℂ}, vnorm Φ = 1 →
        (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
        vnorm (heavyProj w (box a b N N) (α * (N : ℝ) ^ 2) *ᵥ Φ) ≤
          Real.exp (-(c₁ * ((N : ℝ) ^ 2 * Real.log ℓ / X₀))) := by
  obtain ⟨ℓ₀, c₁, h1, h2, h3⟩ := exists_weight_concentration K M C (B := (1 + 2 * (K * M : ℕ)) ^ 2) hc hα
    (by positivity)
  refine ⟨ℓ₀, c₁, h1, h2, fun {L q ℓ X₀} _ {Fs} hℓ h {N} hXN hNL a b {l} hl w {Φ} hΦ hz => ?_⟩
  have h4 : #(box a b N N) = N ^ 2 := by rw [card_box hNL hNL, sq]
  have h5 : ((#(box a b N N) : ℕ) : ℝ) = (N : ℝ) ^ 2 := by rw [h4]; push_cast; rfl
  have h6 := h3 hℓ Site.isDist h (Q := box a b N N) (by rw [h4]; exact Nat.pow_le_pow_left hXN 2) ?_ hl w
    hΦ hz
  · rwa [h5] at h6
  · rw [h5]
    have h7 : #(nearSet Site.dist (box a b N N) (K * M * X₀)) ≤ ((1 + 2 * (K * M)) * N) ^ 2 := by
      refine (card_nearSet_box_le a b N _).trans (Nat.pow_le_pow_left ?_ 2)
      have := Nat.mul_le_mul_left (K * M) hXN
      calc N + 2 * (K * M * X₀) ≤ N + 2 * (K * M * N) := by omega
        _ = _ := by ring
    calc ((#(nearSet Site.dist (box a b N N) (K * M * X₀)) : ℕ) : ℝ)
        ≤ (((1 + 2 * (K * M)) * N) ^ 2 : ℕ) := by exact_mod_cast h7
      _ = _ := by push_cast; ring

end Torus

/-! ### Blank sites -/

section Blank
variable {L q : ℕ} [NeZero L] [NeZero q]

namespace WeightConcentration

/-- Subtract the letters of `w` on `Q`. -/
def subtractWord (w : Word (Site L) q) (Q : Finset (Site L)) : Equiv.Perm (Word (Site L) q) :=
  WordPhase.shear Q fun _ x => -w x

omit [NeZero L] in
theorem subtractWord_apply (w : Word (Site L) q) (Q : Finset (Site L)) (v : Word (Site L) q) (x : Site L) :
    subtractWord w Q v x = if x ∈ Q then v x - w x else v x := by
  rw [subtractWord, WordPhase.shear_apply]
  split_ifs
  · rw [sub_eq_add_neg]
  · rfl

/-- Subtracting a word is one layer of one-site unitaries. -/
theorem depthOn_subtractWord (w : Word (Site L) q) (Q : Finset (Site L)) :
    DepthOn Q 1 (wordOp (subtractWord w Q) : Op (Site L) q) := by
  have h := WordPhase.depthOn_shear (q := q) (B := Q) (R := fun x : Site L => {x}) (d := 1) (T := Q)
    (f := fun _ x => -w x) (fun x _ y _ hxy => by simpa using hxy)
    (fun x _ U hU hs => .gate (Or.inl ⟨x, rfl⟩) Subset.rfl hs hU) (fun x hx => by simpa using hx)
    fun _ _ _ _ _ _ _ _ => rfl
  exact h.mono_region (biUnion_subset.mpr fun x hx => singleton_subset_iff.mpr hx)

section Test
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset V}

omit [NeZero L] in
/-- The test for blank sites passes on a vector that contains only words with the letter `0` on `A`. -/
theorem one_sub_letterProj_mulVec {φ : Word V q → ℂ} (h : ∀ v, φ v ≠ 0 → ∀ y ∈ A, v y = 0) :
    (1 - letterProj A (0 : Word V q)) *ᵥ φ = 0 := by
  funext v
  rw [sub_mulVec, one_mulVec, letterProj, Pi.sub_apply, mulVec_diagonal]
  by_cases hv : φ v = 0
  · rw [hv]; simp
  · rw [if_pos (show AgreeOn A v 0 from fun y hy => h v hv y hy), one_mul, sub_self]; rfl

omit [NeZero q] in
theorem norm_one_sub_letterProj_le (A : Finset V) (w : Word V q) : ‖(1 - letterProj A w : Op V q)‖ ≤ 1 := by
  have h := letterProj_isProj A w
  refine IsProj.norm_le_one ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, h.sq,
      sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_one, h.adj]

end Test

/-- A circuit for words with few nonzero letters gives one for words with few wrong letters. One more layer
subtracts the word `w`. -/
theorem exists_circuit_of_code {a b : ZMod L} {N d : ℕ} {t : ℝ} {A : Finset (Site L)} {U : Op (Site L) q}
    (hU : DepthOn (box a b N N) d U)
    (hψ : ∀ ψ : Word (Site L) q → ℂ, (∀ v, ψ v ≠ 0 → (#{x ∈ box a b N N | v x ≠ 0} : ℝ) ≤ t) →
      ∀ v, (U *ᵥ ψ) v ≠ 0 → ∀ y ∈ A, v y = 0) (w : Word (Site L) q) :
    ∃ U' : Op (Site L) q, DepthOn (box a b N N) (d + 1) U' ∧ ∀ Φ : Word (Site L) q → ℂ,
      vnorm ((1 - letterProj A 0) *ᵥ (U' *ᵥ Φ)) ≤ vnorm (heavyProj w (box a b N N) t *ᵥ Φ) := by
  set σ := subtractWord w (box a b N N) with hσ
  have hS := depthOn_subtractWord w (box a b N N)
  rw [← hσ] at hS
  refine ⟨U * wordOp σ, hU.mul hS, fun Φ => ?_⟩
  set H := heavyProj w (box a b N N) t with hH
  -- the lower part of the vector
  have h1 : (1 - letterProj A 0) *ᵥ ((U * wordOp σ) *ᵥ ((1 - H) *ᵥ Φ)) = 0 := by
    refine one_sub_letterProj_mulVec ?_
    rw [← mulVec_mulVec]
    refine hψ _ fun v hv => ?_
    rw [wordOp_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, hH, heavyProj_mulVec] at hv
    have h2 : ¬ t < wrongCount w (box a b N N) (σ⁻¹ v) := fun h => hv (by rw [if_pos h, sub_self])
    refine le_of_eq_of_le ?_ (not_lt.mp h2)
    rw [wrongCount]
    congr 2
    refine filter_congr fun x hx => ?_
    have h3 : v x = (σ⁻¹ v) x - w x := by
      have h4 := subtractWord_apply w (box a b N N) (σ⁻¹ v) x
      rwa [if_pos hx, ← hσ, show σ (σ⁻¹ v) = v from σ.apply_symm_apply v] at h4
    rw [h3, Ne, Ne, sub_eq_zero]
  have e : (1 - letterProj A 0) *ᵥ ((U * wordOp σ) *ᵥ Φ) =
      (1 - letterProj A 0) *ᵥ ((U * wordOp σ) *ᵥ (H *ᵥ Φ)) := by
    have h5 : Φ = (1 - H) *ᵥ Φ + H *ᵥ Φ := by rw [sub_mulVec, one_mulVec, sub_add_cancel]
    conv_lhs => rw [h5]
    rw [mulVec_add, mulVec_add, h1, zero_add]
  rw [e]
  calc _ ≤ ‖(1 - letterProj A 0 : Op (Site L) q)‖ * vnorm ((U * wordOp σ) *ᵥ (H *ᵥ Φ)) := vnorm_mulVec_le _ _
    _ ≤ 1 * vnorm ((U * wordOp σ) *ᵥ (H *ᵥ Φ)) :=
        mul_le_mul_of_nonneg_right (norm_one_sub_letterProj_le A 0) (vnorm_nonneg _)
    _ = _ := by rw [one_mul, vnorm_unitary_mulVec (hU.mul hS).unitary]

omit [NeZero L] in
/-- Operators off the square do not matter. -/
theorem vnorm_test_off_le {V : Type*} [Fintype V] [DecidableEq V] {A Q : Finset V} (hA : A ⊆ Q)
    {U O : Op V q} (hU : SupportedOn Q U) (hO : SupportedOn Qᶜ O) (Φ : Word V q → ℂ) :
    vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ (O *ᵥ Φ))) ≤ ‖O‖ * vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ)) := by
  have h1 : SupportedOn Q (letterProj A (0 : Word V q)) := (supportedOn_diagonal fun v v' h =>
    if_congr ⟨fun h' x hx => (h x hx).symm.trans (h' x hx), fun h' x hx => (h x hx).trans (h' x hx)⟩
      rfl rfl).mono hA
  have h2 : SupportedOn Q ((1 - letterProj A 0) * U) := ((SupportedOn.one Q).sub h1).mul hU
  have h3 : (1 - letterProj A 0) * U * O = O * ((1 - letterProj A 0) * U) :=
    h2.mul_comm hO disjoint_compl_right
  calc vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ (O *ᵥ Φ))) = vnorm (((1 - letterProj A 0) * U * O) *ᵥ Φ) := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = vnorm (O *ᵥ ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ))) := by
        rw [h3, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ ≤ _ := vnorm_mulVec_le _ _

end WeightConcentration

end Blank

/-- **Blank sites from a small number of wrong letters.** There are `α, κ > 0`, and for every `q` a constant
`C'`, with the following property. For every word `w` and every set `A` of at most `κ N²` sites of a square of
side `N` there is a circuit `U` of depth `C' N` inside the square with
`‖(1 - P_A) U Φ‖ ≤ ‖1{more than α N² wrong letters} Φ‖` for all vectors `Φ`. Here `P_A` is the test that all
letters on `A` are `0`. The circuit subtracts `w` and applies Lemma 40. -/
theorem exists_blank_circuit_of_weight : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ C' : ℕ,
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
      ∀ A ⊆ box a b N N, (#A : ℝ) ≤ κ * (N : ℝ) ^ 2 → ∀ w : Word (Site L) q,
        ∃ U : Op (Site L) q, DepthOn (box a b N N) (C' * N) U ∧ ∀ Φ : Word (Site L) q → ℂ,
          vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ)) ≤
            vnorm (heavyProj w (box a b N N) (α * (N : ℝ) ^ 2) *ᵥ Φ) := by
  obtain ⟨α, κ, hα, hκ, h⟩ := blank_sites_prescribed
  refine ⟨α, κ, hα, hκ, fun q _ => ?_⟩
  obtain ⟨C, hC⟩ := h q
  refine ⟨C + 1, fun L _ a b N hN A hA hAc w => ?_⟩
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · -- the empty square
    have h1 : A = ∅ := subset_empty.mp fun x hx => by
      obtain ⟨i, hi, -⟩ := mem_box.mp (hA hx)
      omega
    refine ⟨1, .one _ _, fun Φ => ?_⟩
    rw [WeightConcentration.one_sub_letterProj_mulVec fun v _ y hy => absurd (h1 ▸ hy) (notMem_empty y),
      vnorm_zero]
    exact vnorm_nonneg _
  · obtain ⟨U, hU, hψ⟩ := hC L a b N hN A hA hAc
    obtain ⟨U', h1, h2⟩ := WeightConcentration.exists_circuit_of_code hU hψ w
    exact ⟨U', h1.mono_depth (by rw [add_mul, one_mul]; exact Nat.add_le_add_left h0 _), h2⟩

/-- **Lemma 46 for a list without a unitary frame.** There is `κ > 0` such that for all constants of the list
there are `ℓ₀`, `c₁ > 0` and, for every `q`, a constant `C'` with the following property. Let `A` be a set of
at most `κ N²` sites of a square of side `N`, and let `w` be a word. There is a circuit `U` of depth `C' N`
inside the square that makes the sites of `A` blank up to the error `e^{-c₁ N² log ℓ / X₀}`, in every unit
vector `Φ` that is prepared from `w` by a sublist of a list of weak layers with lengths between `ℓ ≥ ℓ₀` and
`X₀ ≤ N`. The circuit depends only on the square, `A` and `w`, and `P_A = letterProj A 0` is the test that all
letters on `A` are `0`. -/
theorem exists_blank_circuit : ∃ κ : ℝ, 0 < κ ∧ ∀ (K M C : ℕ) {c : ℝ}, 0 < c →
    ∃ (ℓ₀ : ℕ) (c₁ : ℝ), 3 ≤ ℓ₀ ∧ 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q], ∃ C' : ℕ,
      ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
        ∀ A ⊆ box a b N N, (#A : ℝ) ≤ κ * (N : ℝ) ^ 2 → ∀ w : Word (Site L) q,
          ∃ U : Op (Site L) q, DepthOn (box a b N N) (C' * N) U ∧
            ∀ {ℓ X₀ : ℕ} {Fs : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
              WeakLayerList Site.dist K M C ℓ X₀ c Fs → X₀ ≤ N →
              ∀ {l : List (Gate (Site L) q)}, l.Sublist (Fs.map Prod.snd).flatten →
              ∀ {Φ : Word (Site L) q → ℂ}, vnorm Φ = 1 → (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
                vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ)) ≤
                  Real.exp (-(c₁ * ((N : ℝ) ^ 2 * Real.log ℓ / X₀))) := by
  obtain ⟨α, κ, hα, hκ, h⟩ := exists_blank_circuit_of_weight
  refine ⟨κ, hκ, fun K M C c hc => ?_⟩
  obtain ⟨ℓ₀, c₁, h1, h2, h3⟩ := exists_weight_concentration_box K M C hc hα
  refine ⟨ℓ₀, c₁, h1, h2, fun q _ => ?_⟩
  obtain ⟨C', hC'⟩ := h q
  refine ⟨C', fun L _ a b N hN A hA hAc w => ?_⟩
  obtain ⟨U, hU, hU'⟩ := hC' L a b N hN A hA hAc w
  exact ⟨U, hU, fun {ℓ X₀ Fs} hℓ hF hXN {l} hl {Φ} hΦ hz => (hU' Φ).trans (h3 hℓ hF hXN hN a b hl w hΦ hz)⟩

/-- The same with a set `A` of at least `κ N²` sites, for squares of any side. The set depends only on the
square. -/
theorem exists_blank_set : ∃ κ : ℝ, 0 < κ ∧ ∀ (K M C : ℕ) {c : ℝ}, 0 < c →
    ∃ (ℓ₀ : ℕ) (c₁ : ℝ), 3 ≤ ℓ₀ ∧ 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q], ∃ C' : ℕ,
      ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
        ∃ A ⊆ box a b N N, κ * (N : ℝ) ^ 2 ≤ #A ∧ ∀ w : Word (Site L) q,
          ∃ U : Op (Site L) q, DepthOn (box a b N N) (C' * N) U ∧
            ∀ {ℓ X₀ : ℕ} {Fs : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
              WeakLayerList Site.dist K M C ℓ X₀ c Fs → X₀ ≤ N →
              ∀ {l : List (Gate (Site L) q)}, l.Sublist (Fs.map Prod.snd).flatten →
              ∀ {Φ : Word (Site L) q → ℂ}, vnorm Φ = 1 → (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
                vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ)) ≤
                  Real.exp (-(c₁ * ((N : ℝ) ^ 2 * Real.log ℓ / X₀))) := by
  obtain ⟨α, κ, hα, hκ, h⟩ := blank_sites
  refine ⟨κ, hκ, fun K M C c hc => ?_⟩
  obtain ⟨ℓ₀, c₁, h1, h2, h3⟩ := exists_weight_concentration_box K M C hc hα
  refine ⟨ℓ₀, c₁, h1, h2, fun q _ => ?_⟩
  obtain ⟨C, hC⟩ := h q
  refine ⟨C + 1, fun L _ a b N hN => ?_⟩
  obtain ⟨U, A, hU, hA, hAc, hψ⟩ := hC L a b N hN
  refine ⟨A, hA, hAc, fun w => ?_⟩
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · -- the empty square
    have h1 : A = ∅ := subset_empty.mp fun x hx => by
      obtain ⟨i, hi, -⟩ := mem_box.mp (hA hx)
      omega
    refine ⟨1, .one _ _, fun {ℓ X₀ Fs} _ _ _ {l} _ {Φ} _ _ => ?_⟩
    rw [WeightConcentration.one_sub_letterProj_mulVec fun v _ y hy => absurd (h1 ▸ hy) (notMem_empty y),
      vnorm_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨U', h4, h5⟩ := WeightConcentration.exists_circuit_of_code hU hψ w
    exact ⟨U', h4.mono_depth (by rw [add_mul, one_mul]; exact Nat.add_le_add_left h0 _),
      fun {ℓ X₀ Fs} hℓ hF hXN {l} hl {Φ} hΦ hz => (h5 Φ).trans (h3 hℓ hF hXN hN a b hl w hΦ hz)⟩

/-- **Blank sites for the list of Section 20.1.** This is `exists_blank_circuit` for the gates of a
`PreparationList` after its unitary frame has been removed. -/
theorem exists_blank_circuit_of_preparation : ∃ κ : ℝ, 0 < κ ∧ ∀ (K M : ℕ) {c : ℝ}, 0 < c →
    ∃ (ℓ₀ : ℕ) (c₁ : ℝ), 3 ≤ ℓ₀ ∧ 0 < c₁ ∧ ∀ (q : ℕ) [NeZero q], ∃ C' : ℕ,
      ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
        ∀ A ⊆ box a b N N, (#A : ℝ) ≤ κ * (N : ℝ) ^ 2 → ∀ w : Word (Site L) q,
          ∃ U : Op (Site L) q, DepthOn (box a b N N) (C' * N) U ∧
            ∀ {ℓ X₀ : ℕ} {Ls : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
              PreparationList Site.dist K M ℓ c Ls → (∀ p ∈ Ls, p.1 ≤ X₀) → X₀ ≤ N →
              ∀ {l : List (Gate (Site L) q)},
                l.Sublist ((LocalProjection.framedLayers ℓ Ls).map Prod.snd).flatten →
              ∀ {Φ : Word (Site L) q → ℂ}, vnorm Φ = 1 → (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
                vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ)) ≤
                  Real.exp (-(c₁ * ((N : ℝ) ^ 2 * Real.log ℓ / X₀))) := by
  obtain ⟨κ, hκ, h⟩ := exists_blank_circuit
  refine ⟨κ, hκ, fun K M c hc => ?_⟩
  obtain ⟨ℓ₀, c₁, h1, h2, h3⟩ := h (K + 2 * (K * M)) M (4 * (1 + (K + 2 * (K * M))) ^ 2) hc
  refine ⟨ℓ₀, c₁, h1, h2, fun q _ => ?_⟩
  obtain ⟨C', hC'⟩ := h3 q
  refine ⟨C', fun L _ a b N hN A hA hAc w => ?_⟩
  obtain ⟨U, hU, hU'⟩ := hC' L a b N hN A hA hAc w
  exact ⟨U, hU, fun {ℓ X₀ Ls} hℓ hL hX hXN {l} hl {Φ} hΦ hz =>
    hU' hℓ (hL.weakLayerList_torus hX (by omega)) hXN hl hΦ hz⟩

/-- **Lemma 46 for the list of Section 20.1 without its frame, at a given accuracy.** For every rate `a'`
there is a constant `D` such that the error is at most `e^{-a' X₀}` on squares of side `N ≥ D X₀`. -/
theorem exists_blank_circuit_rate : ∃ κ : ℝ, 0 < κ ∧ ∀ (K M : ℕ) {c : ℝ}, 0 < c → ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧
    ∀ a' : ℝ, ∃ D : ℕ, 1 ≤ D ∧ ∀ (q : ℕ) [NeZero q], ∃ C' : ℕ,
      ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N : ℕ), N ≤ L →
        ∀ A ⊆ box a b N N, (#A : ℝ) ≤ κ * (N : ℝ) ^ 2 → ∀ w : Word (Site L) q,
          ∃ U : Op (Site L) q, DepthOn (box a b N N) (C' * N) U ∧
            ∀ {ℓ X₀ : ℕ} {Ls : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
              PreparationList Site.dist K M ℓ c Ls → (∀ p ∈ Ls, p.1 ≤ X₀) → D * X₀ ≤ N →
              ∀ {l : List (Gate (Site L) q)},
                l.Sublist ((LocalProjection.framedLayers ℓ Ls).map Prod.snd).flatten →
              ∀ {Φ : Word (Site L) q → ℂ}, vnorm Φ = 1 → (∃ z : ℂ, Φ = z • (gprod l *ᵥ Pi.single w 1)) →
                vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ Φ)) ≤ Real.exp (-(a' * X₀)) := by
  obtain ⟨κ, hκ, h⟩ := exists_blank_circuit_of_preparation
  refine ⟨κ, hκ, fun K M c hc => ?_⟩
  obtain ⟨ℓ₀, c₁, h1, h2, h3⟩ := h K M hc
  refine ⟨ℓ₀, h1, fun a' => ?_⟩
  obtain ⟨D, hD, h4⟩ := WeightConcentration.exists_side_factor h2 a'
  refine ⟨D, hD, fun q _ => ?_⟩
  obtain ⟨C', hC'⟩ := h3 q
  refine ⟨C', fun L _ a b N hN A hA hAc w => ?_⟩
  obtain ⟨U, hU, hU'⟩ := hC' L a b N hN A hA hAc w
  refine ⟨U, hU, fun {ℓ X₀ Ls} hℓ hL hX hXN {l} hl {Φ} hΦ hz => ?_⟩
  refine (hU' hℓ hL hX ((Nat.le_mul_of_pos_left X₀ hD).trans hXN) hl hΦ hz).trans (h4 ?_ hXN)
  have h5 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h1.trans hℓ
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

end GibbsDepth
