import GibbsDepth.MainLegs
import GibbsDepth.FrameBlocks

/-!
# Blocks for the main part of the generator of a step (Part C3 of LEG)

The main part `TermLabels.mainCoeff … n` of the generator of a restoration step is the sum over the main legs
with `n` insertions (`MainLegs.lean`). It is computed by ONE chain (an automaton, `ChainBlocks.autSum`) whose
states are short: the sign, the current interval, the number of the remaining frame steps, the running sum of
the remaining events of the interval and the number of the remaining insertions. A sum over the legs one by
one would cost a power `K ^ nw`.

* `MainChain.gStep`, `gDrift`, `gFold`, `cont`, `sem`: the words of the intervals as linear maps, for any
  algebra and any side factor `θ` (`θ = -1` gives commutators, `θ = 1` the weights). `sem_zero`, `sem_pos`,
  `cont_zero`, `cont_succ`: the recursion of the chain.
* `MainChain.mUL`, `mUR`, `mg`, `mδ`: the letters, the weights and the transitions of the chain.
  `autSum_run`: the chain computes the semantics of its states. `autSum_init`: **the chain is the sum over
  the data of the main legs**.
* `MainChain.restrict_driftWord`, `restrict_foldl`, `restrict_stepLeg_mainLeg`, `restrict_mainCoeff`: on a
  region `S` that contains the cone of the main legs, the frame steps act by circuits on `S`, and the
  restriction of the main part to `S` is the value of the chain with letters on `S`.
* `MainChain.legMaj`, `mainWeight`: the weight of the main legs, with the majorants of
  `LegWeights.norm_legOp_le`. `autSum_mainWeight`: it is the total weight of the chain.
* `hasBlock_mainCoeff`: **an exact block of `restrict S (mainCoeff … n)`** at any scale `α ≥ mainWeight`,
  with a cost polynomial in `#S` and in the cut-offs `K, N₀, m₀, nw`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

namespace MainChain
open Leg

/-! ### Weights of the intervals -/

section Weights
variable {𝕜 : Type*} [Field 𝕜] {m₀ nw : ℕ}

/-- The running sum of a list of insertions: the length plus the sum of the orders. -/
def runsum (d : MainList m₀ nw) : ℕ := d.1 + ∑ i, (d.2 i : ℕ)

/-- The orders of a list of insertions. -/
def orders (d : MainList m₀ nw) : List ℕ := List.ofFn fun i => (d.2 i : ℕ)

/-- **The weight of an interval**: a weight for every insertion and the weights of the running sums. -/
def iw (we : ℕ → 𝕜) (d : MainList m₀ nw) : 𝕜 := (∏ i, we (d.2 i)) * offsetWeight 𝕜 0 (orders d)

theorem runsum_le (d : MainList m₀ nw) : runsum d ≤ nw * (m₀ + 1) := by
  have h1 : ∑ i, (d.2 i : ℕ) ≤ d.1 * m₀ := by
    calc ∑ i, (d.2 i : ℕ) ≤ ∑ _i : Fin d.1, m₀ := sum_le_sum fun i _ => Nat.lt_succ_iff.mp (d.2 i).2
      _ = d.1 * m₀ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : (d.1 : ℕ) ≤ nw := Nat.lt_succ_iff.mp d.1.2
  rw [runsum, mul_add, mul_one]
  nlinarith

theorem offsetWeight_concat (S : ℕ) (l : List ℕ) (m : ℕ) :
    offsetWeight 𝕜 S (l ++ [m]) = offsetWeight 𝕜 S l * ((S + (l.length + l.sum) + (m + 1) : ℕ) : 𝕜)⁻¹ := by
  induction l generalizing S with
  | nil => simp [offsetWeight]
  | cons a l ih =>
    rw [List.cons_append, offsetWeight, ih, offsetWeight, mul_assoc, List.length_cons, List.sum_cons,
      show S + (a + 1) + (l.length + l.sum) = S + (l.length + 1 + (a + l.sum)) by ring]

theorem runsum_snoc {ℓ : ℕ} (hℓ : ℓ + 1 < nw + 1) (e : Fin ℓ → Fin (m₀ + 1)) (m : Fin (m₀ + 1)) :
    runsum (⟨⟨ℓ + 1, hℓ⟩, Fin.snoc e m⟩ : MainList m₀ nw) = runsum (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw) +
        (1 + m) := by
  simp only [runsum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem orders_snoc {ℓ : ℕ} (hℓ : ℓ + 1 < nw + 1) (e : Fin ℓ → Fin (m₀ + 1)) (m : Fin (m₀ + 1)) :
    orders (⟨⟨ℓ + 1, hℓ⟩, Fin.snoc e m⟩ : MainList m₀ nw) = orders (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw) ++
        [(m : ℕ)] := by
  simp only [orders]
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem iw_snoc (we : ℕ → 𝕜) {ℓ : ℕ} (hℓ : ℓ + 1 < nw + 1) (e : Fin ℓ → Fin (m₀ + 1)) (m : Fin (m₀ + 1)) :
    iw we (⟨⟨ℓ + 1, hℓ⟩, Fin.snoc e m⟩ : MainList m₀ nw) = iw we (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw) * we
        m *
      ((runsum (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw) + (1 + m) : ℕ) : 𝕜)⁻¹ := by
  rw [iw, iw, orders_snoc, offsetWeight_concat]
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : (orders (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw)).length = ℓ := by rw [orders, List.length_ofFn]
  have h2 : (orders (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw)).sum = ∑ i, (e i : ℕ) := by
    rw [orders, List.sum_ofFn]
  rw [h1, h2, runsum]
  simp only
  rw [show 0 + (ℓ + ∑ i, (e i : ℕ)) + ((m : ℕ) + 1) = ℓ + ∑ i, (e i : ℕ) + (1 + m) by ring]
  ring

end Weights

/-! ### The words of the intervals, as linear maps -/

section Words
variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {m₀ nw : ℕ} (θ : 𝕜) (E : ℕ → A)

/-- **One event**: `X ↦ E X + θ X E`. For `θ = -1` this is the commutator with `E`. -/
def gStep (m : ℕ) : Module.End 𝕜 A := LinearMap.mulLeft 𝕜 (E m) + θ • LinearMap.mulRight 𝕜 (E m)

theorem gStep_apply (m : ℕ) (X : A) : gStep θ E m X = E m * X + θ • (X * E m) := rfl

/-- The words of one interval: the latest event is innermost. -/
def gDrift (d : MainList m₀ nw) : Module.End 𝕜 A := ((orders d).map (gStep θ E)).prod

/-- The conjugation by a frame step: `X ↦ L X R`. -/
def frameMap (L R : A) : Module.End 𝕜 A := LinearMap.mulLeft 𝕜 L ∘ₗ LinearMap.mulRight 𝕜 R

theorem frameMap_apply (L R X : A) : frameMap (𝕜 := 𝕜) L R X = L * X * R := (mul_assoc L X R).symm

variable (FL FR : ℕ → A)

/-- **The remaining full intervals**, starting after the frame step `j`. -/
def gFold : (f : ℕ) → ℕ → (Fin f → MainList m₀ nw) → Module.End 𝕜 A
  | 0, _, _ => 1
  | f + 1, j, ds => gFold f (j + 1) (fun i => ds i.succ) * gDrift θ E (ds 0) * frameMap (FL j) (FR j)

variable (we : ℕ → ℕ → 𝕜)

/-- The sum over the remaining `f` full intervals with `r` insertions. -/
def cont (m₀ nw j f r : ℕ) : Module.End 𝕜 A :=
  ∑ ds : Fin f → MainList m₀ nw, if ∑ i, ((ds i).1 : ℕ) = r then
    (∏ i : Fin f, iw (we (j + 1 + i)) (ds i)) • gFold θ E FL FR f j ds else 0

/-- **The semantics of a state of the chain**: the interval `j` with the running sum `s` of its remaining
events, `f` full intervals after it, and `r` insertions in all. -/
def sem (m₀ nw j f s r : ℕ) : Module.End 𝕜 A :=
  ∑ d : MainList m₀ nw, if runsum d = s ∧ (d.1 : ℕ) ≤ r then
    iw (we j) d • (cont θ E FL FR we m₀ nw j f (r - d.1) * gDrift θ E d) else 0

theorem cont_zero (j r : ℕ) : cont θ E FL FR we m₀ nw j 0 r = if r = 0 then 1 else 0 := by
  rw [cont, Fintype.sum_unique]
  simp only [univ_eq_empty, sum_empty, prod_empty, one_smul, gFold]
  exact if_congr eq_comm rfl rfl

/-- The empty list of insertions. -/
def nilList (m₀ nw : ℕ) : MainList m₀ nw := ⟨0, Fin.elim0⟩

theorem eq_nilList {d : MainList m₀ nw} (h : (d.1 : ℕ) = 0) : d = nilList m₀ nw := by
  obtain ⟨ℓ, e⟩ := d
  obtain rfl : ℓ = 0 := Fin.ext h
  exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))

theorem sem_zero (j f r : ℕ) : sem θ E FL FR we m₀ nw j f 0 r = cont θ E FL FR we m₀ nw j f r := by
  rw [sem, Fintype.sum_eq_single (nilList m₀ nw)]
  · have h1 : runsum (nilList m₀ nw) = 0 := by simp [runsum, nilList]
    have h2 : iw (we j) (nilList m₀ nw) = 1 := by simp [iw, nilList, orders, offsetWeight]
    have h3 : gDrift θ E (nilList m₀ nw) = 1 := by simp [gDrift, nilList, orders]
    rw [if_pos ⟨h1, by simp [nilList]⟩, h2, h3, one_smul, mul_one]
    simp [nilList]
  · intro d hd
    refine if_neg fun h => hd (eq_nilList ?_)
    have := h.1
    rw [runsum] at this
    omega

theorem gDrift_snoc {ℓ : ℕ} (hℓ : ℓ + 1 < nw + 1) (e : Fin ℓ → Fin (m₀ + 1)) (m : Fin (m₀ + 1)) :
    gDrift θ E (⟨⟨ℓ + 1, hℓ⟩, Fin.snoc e m⟩ : MainList m₀ nw) =
      gDrift θ E (⟨⟨ℓ, by omega⟩, e⟩ : MainList m₀ nw) * gStep θ E m := by
  rw [gDrift, gDrift, orders_snoc, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- The sum over the lists of insertions, by the last insertion. -/
theorem sum_mainList {M : Type*} [AddCommMonoid M] (F : MainList m₀ nw → M) :
    ∑ d, F d = F (nilList m₀ nw) + ∑ ℓ : Fin nw, ∑ e : Fin ℓ → Fin (m₀ + 1), ∑ m : Fin (m₀ + 1),
      F ⟨⟨(ℓ : ℕ) + 1, by omega⟩, Fin.snoc e m⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_succ]
  congr 1
  · refine (sum_congr rfl fun y _ => congrArg F (eq_nilList (d := ⟨0, y⟩) rfl)).trans ?_
    simp
  · refine sum_congr rfl fun ℓ _ => ?_
    have h1 (G : (Fin ((ℓ : ℕ) + 1) → Fin (m₀ + 1)) → M) : ∑ y, G y = ∑ e, ∑ m, G (Fin.snoc e m) := by
      rw [← (Fin.snocEquiv fun _ => Fin (m₀ + 1)).sum_comp, Fintype.sum_prod_type_right]
      rfl
    exact h1 (fun y => F ⟨ℓ.succ, y⟩)

/-- The sum over the lists of insertions, by the length. The longest lists come last. -/
theorem sum_mainList' {M : Type*} [AddCommMonoid M] (F : MainList m₀ nw → M) :
    ∑ d, F d = ∑ ℓ : Fin nw, ∑ e : Fin ℓ → Fin (m₀ + 1), F ⟨⟨ℓ, by omega⟩, e⟩ +
      ∑ e : Fin nw → Fin (m₀ + 1), F ⟨Fin.last nw, e⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]
  rfl

/-- **The recursion in the events.** The latest event of the interval is applied first. -/
theorem sem_pos {j f s r : ℕ} (hr : r ≤ nw) (hs : 0 < s) : sem θ E FL FR we m₀ nw j f s r =
    ∑ m : Fin (m₀ + 1), if 1 + (m : ℕ) ≤ s ∧ 1 ≤ r then
      (we j m * (s : 𝕜)⁻¹) • (sem θ E FL FR we m₀ nw j f (s - (1 + m)) (r - 1) * gStep θ E m) else 0 := by
  rw [sem, sum_mainList, if_neg (by simp [runsum, nilList]; omega), zero_add]
  -- the right side, by the length of the remaining lists
  have h1 (m : Fin (m₀ + 1)) : (if 1 + (m : ℕ) ≤ s ∧ 1 ≤ r then
      (we j m * (s : 𝕜)⁻¹) • (sem θ E FL FR we m₀ nw j f (s - (1 + m)) (r - 1) * gStep θ E m) else 0) =
      ∑ ℓ : Fin nw, ∑ e : Fin ℓ → Fin (m₀ + 1),
        if runsum (⟨⟨(ℓ : ℕ) + 1, by omega⟩, Fin.snoc e m⟩ : MainList m₀ nw) = s ∧ (ℓ : ℕ) + 1 ≤ r then
          iw (we j) (⟨⟨(ℓ : ℕ) + 1, by omega⟩, Fin.snoc e m⟩ : MainList m₀ nw) •
            (cont θ E FL FR we m₀ nw j f (r - ((ℓ : ℕ) + 1)) *
              gDrift θ E (⟨⟨(ℓ : ℕ) + 1, by omega⟩, Fin.snoc e m⟩ : MainList m₀ nw)) else 0 := by
    split_ifs with hm
    · rw [sem, sum_mainList', add_mul, sum_mul, sum_mul, smul_add, smul_sum]
      have h2 : ∑ e : Fin nw → Fin (m₀ + 1), (if runsum (⟨Fin.last nw, e⟩ : MainList m₀ nw) = s - (1 + m) ∧
          ((Fin.last nw : Fin (nw + 1)) : ℕ) ≤ r - 1 then iw (we j) (⟨Fin.last nw, e⟩ : MainList m₀ nw) •
            (cont θ E FL FR we m₀ nw j f (r - 1 - ((Fin.last nw : Fin (nw + 1)) : ℕ)) *
              gDrift θ E (⟨Fin.last nw, e⟩ : MainList m₀ nw)) else 0) * gStep θ E m = 0 :=
        sum_eq_zero fun e _ => by rw [if_neg (by simp only [Fin.val_last]; omega), zero_mul]
      rw [h2, smul_zero, add_zero]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [sum_mul, smul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [runsum_snoc, iw_snoc, gDrift_snoc]
      split_ifs with h3 h4 h4
      · rw [smul_mul_assoc, smul_smul, h4.1]
        dsimp only at h3 h4 ⊢
        rw [show r - 1 - (ℓ : ℕ) = r - ((ℓ : ℕ) + 1) by omega, mul_assoc]
        congr 1
        ring
      · dsimp only at h3 h4
        exact absurd ⟨by omega, by omega⟩ h4
      · dsimp only at h3
        exact absurd ⟨by omega, by omega⟩ h3
      · rw [zero_mul, smul_zero]
    · refine (sum_eq_zero fun ℓ _ => sum_eq_zero fun e _ => if_neg fun h => hm ⟨?_, by omega⟩).symm
      have := h.1
      rw [runsum_snoc] at this
      omega
  rw [sum_congr rfl fun m _ => h1 m, sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [sum_comm]

theorem gFold_succ (f j : ℕ) (ds : Fin (f + 1) → MainList m₀ nw) : gFold θ E FL FR (f + 1) j ds =
    gFold θ E FL FR f (j + 1) (fun i => ds i.succ) * gDrift θ E (ds 0) * frameMap (FL j) (FR j) := rfl

/-- A sum over the values of the running sum. -/
theorem sum_runsum {M : Type*} [AddCommMonoid M] (d : MainList m₀ nw) (G : ℕ → M) :
    ∑ s : Fin (nw * (m₀ + 1) + 1), (if runsum d = s then G s else 0) = G (runsum d) := by
  have h := runsum_le d
  rw [Fintype.sum_eq_single (⟨runsum d, by omega⟩ : Fin (nw * (m₀ + 1) + 1))]
  · rw [if_pos rfl]
  · intro s hs
    exact if_neg fun h' => hs (Fin.ext h'.symm)

/-- **The recursion in the frame steps.** After a frame step the next interval may have any running sum. -/
theorem cont_succ {j f r : ℕ} : cont θ E FL FR we m₀ nw j (f + 1) r =
    ∑ s : Fin (nw * (m₀ + 1) + 1), sem θ E FL FR we m₀ nw (j + 1) f s r * frameMap (FL j) (FR j) := by
  rw [cont, ← (Fin.consEquiv fun _ => MainList m₀ nw).sum_comp,
    Fintype.sum_prod_type (f := fun p : MainList m₀ nw × (Fin f → MainList m₀ nw) =>
      if ∑ i, (((Fin.consEquiv fun _ => MainList m₀ nw) p i).1 : ℕ) = r then
        (∏ i : Fin (f + 1), iw (we (j + 1 + i)) ((Fin.consEquiv fun _ => MainList m₀ nw) p i)) •
          gFold θ E FL FR (f + 1) j ((Fin.consEquiv fun _ => MainList m₀ nw) p) else 0)]
  conv_lhs => simp only [Fin.consEquiv_apply, gFold_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  have h1 (s : Fin (nw * (m₀ + 1) + 1)) : sem θ E FL FR we m₀ nw (j + 1) f s r * frameMap (FL j) (FR j) =
      ∑ d : MainList m₀ nw, if runsum d = s then (if (d.1 : ℕ) ≤ r then iw (we (j + 1)) d •
        (cont θ E FL FR we m₀ nw (j + 1) f (r - d.1) * gDrift θ E d * frameMap (FL j) (FR j)) else 0)
            else 0 := by
    rw [sem, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases h2 : runsum d = s
    · rw [if_pos h2]
      by_cases h3 : (d.1 : ℕ) ≤ r
      · rw [if_pos ⟨h2, h3⟩, if_pos h3, smul_mul_assoc]
      · rw [if_neg fun h => h3 h.2, if_neg h3, zero_mul]
    · rw [if_neg fun h => h2 h.1, if_neg h2, zero_mul]
  simp only [h1]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_runsum (M := Module.End 𝕜 A) d (fun _ => if (d.1 : ℕ) ≤ r then iw (we (j + 1)) d •
    (cont θ E FL FR we m₀ nw (j + 1) f (r - d.1) * gDrift θ E d * frameMap (FL j) (FR j)) else 0)]
  split_ifs with h2
  · rw [cont, sum_mul, sum_mul, smul_sum]
    refine sum_congr rfl fun ds _ => ?_
    by_cases h3 : ∑ i, ((ds i).1 : ℕ) = r - d.1
    · rw [if_pos (by omega), if_pos h3, smul_mul_assoc, smul_mul_assoc, smul_smul]
      have e1 : ∏ x : Fin f, iw (we (j + 1 + ((x.succ : Fin (f + 1)) : ℕ))) (ds x) =
          ∏ i : Fin f, iw (we (j + 1 + 1 + (i : ℕ))) (ds i) :=
        prod_congr rfl fun i _ => by rw [Fin.val_succ, show j + 1 + ((i : ℕ) + 1) = j + 1 + 1 + i by ring]
      rw [e1, Fin.val_zero, add_zero]
    · rw [if_neg (by omega), if_neg h3, zero_mul, zero_mul, smul_zero]
  · refine sum_eq_zero fun ds _ => if_neg ?_
    omega

end Words

/-! ### The chain -/

section Chain
variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {K N₀ m₀ nw : ℕ}

/-- The states of the chain: `none` before the first letter, `some none` after the end, and `some (some y)`
for `y = (σ, j, f, s, r)`: the sign, the current interval, the number of the remaining frame steps, the
running sum of the remaining events of the interval and the number of the remaining insertions. -/
abbrev MState (K m₀ nw : ℕ) := Option
    (Option (Bool × Fin (K + 1) × Fin (K + 1) × Fin (nw * (m₀ + 1) + 1) × Fin (nw + 1)))

/-- The letters of the chain: the start `(σ, k, ord, S₀)`, an event `(m, side)`, a frame step `(σ, j, s)`
with the running sum of the next interval, and the end. -/
abbrev MLetter (K N₀ m₀ nw : ℕ) :=
  (Bool × Fin (K + 1) × Fin (N₀ + 1) × Fin (nw * (m₀ + 1) + 1)) ⊕
    ((Fin (m₀ + 1) × Bool) ⊕ ((Bool × Fin (K + 1) × Fin (nw * (m₀ + 1) + 1)) ⊕ Unit))

/-- The letters on the left. -/
def mUL (E : ℕ → A) (FL : Bool → ℕ → A) : MLetter K N₀ m₀ nw → A
  | Sum.inl x => E x.2.2.1
  | Sum.inr (Sum.inl x) => if x.2 then 1 else E x.1
  | Sum.inr (Sum.inr (Sum.inl x)) => FL x.1 x.2.1
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

/-- The letters on the right. -/
def mUR (E : ℕ → A) (FR : Bool → ℕ → A) : MLetter K N₀ m₀ nw → A
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl x) => if x.2 then E x.1 else 1
  | Sum.inr (Sum.inr (Sum.inl x)) => FR x.1 x.2.1
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

/-- The weights of the transitions. -/
def mg (θ : 𝕜) (ws : Bool → ℕ → ℕ → ℕ → 𝕜) (we : Bool → ℕ → ℕ → 𝕜) : MState K m₀ nw → MLetter K N₀ m₀ nw → 𝕜
  | none, Sum.inl x => ws x.1 x.2.1 x.2.2.1 x.2.2.2
  | some (some y), Sum.inr (Sum.inl x) => if 1 + (x.1 : ℕ) ≤ y.2.2.2.1 ∧ 1 ≤ (y.2.2.2.2 : ℕ) then
      we y.1 y.2.1 x.1 * ((y.2.2.2.1 : ℕ) : 𝕜)⁻¹ * (if x.2 then θ else 1) else 0
  | some (some y), Sum.inr (Sum.inr (Sum.inl x)) =>
      if (y.2.2.2.1 : ℕ) = 0 ∧ 1 ≤ (y.2.2.1 : ℕ) ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 then 1 else 0
  | some (some y), Sum.inr (Sum.inr (Sum.inr _)) =>
      if (y.2.2.1 : ℕ) = 0 ∧ (y.2.2.2.1 : ℕ) = 0 ∧ (y.2.2.2.2 : ℕ) = 0 then 1 else 0
  | some none, Sum.inr (Sum.inr (Sum.inr _)) => 1
  | _, _ => 0

/-- The transitions. -/
def mδ (n : Fin (nw + 1)) : MState K m₀ nw → MLetter K N₀ m₀ nw → MState K m₀ nw
  | none, Sum.inl x => some (some (x.1, 0, x.2.1, x.2.2.2, n))
  | some (some y), Sum.inr (Sum.inl x) => some (some (y.1, y.2.1, y.2.2.1,
      ⟨y.2.2.2.1 - (1 + x.1), by omega⟩, ⟨y.2.2.2.2 - 1, by omega⟩))
  | some (some y), Sum.inr (Sum.inr (Sum.inl x)) => some (some (y.1, ⟨min (y.2.1 + 1) K, by omega⟩,
      ⟨y.2.2.1 - 1, by omega⟩, x.2.2, y.2.2.2.2))
  | _, _ => some none

variable (θ : 𝕜) (ws : Bool → ℕ → ℕ → ℕ → 𝕜) (we : Bool → ℕ → ℕ → 𝕜) (E : ℕ → A) (FL FR : Bool → ℕ → A)
  (n : Fin (nw + 1))

theorem autSum_fin (T : ℕ) (X : A) :
    autSum (mUL (K := K) (N₀ := N₀) (m₀ := m₀) (nw := nw) E FL) (mUR E FR) (mg θ ws we) (mδ n) T (some none)
        X = X := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [autSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [mg, mδ, mUL, mUR, zero_smul, sum_const_zero, zero_add, Fintype.sum_unique, one_smul, one_mul,
      mul_one, ih]

/-- The semantics of the states, as linear maps. -/
abbrev semY (y : Bool × Fin (K + 1) × Fin (K + 1) × Fin (nw * (m₀ + 1) + 1) × Fin (nw + 1)) : Module.End 𝕜
    A :=
  sem θ E (FL y.1) (FR y.1) (we y.1) m₀ nw y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2

/-- **The chain computes the semantics** of its states, if there are enough steps left. -/
theorem autSum_run (T : ℕ) :
    ∀ (y : Bool × Fin (K + 1) × Fin (K + 1) × Fin (nw * (m₀ + 1) + 1) × Fin (nw + 1)),
    (y.2.1 : ℕ) + y.2.2.1 ≤ K → (y.2.2.2.2 : ℕ) + y.2.2.1 + 1 ≤ T → ∀ X : A,
    autSum (mUL (N₀ := N₀) E FL) (mUR E FR) (mg θ ws we) (mδ n) T (some (some y)) X =
      semY θ we E FL FR y X := by
  induction T with
  | zero => intro y _ hT; omega
  | succ T ih =>
    rintro ⟨σ, j, f, s, r⟩ hjf hT X
    dsimp only at hjf hT
    rw [autSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    -- the start letters
    have hS : ∑ x : Bool × Fin (K + 1) × Fin (N₀ + 1) × Fin (nw * (m₀ + 1) + 1),
        mg (N₀ := N₀) θ ws we (some (some (σ, j, f, s, r))) (Sum.inl x) • autSum (mUL (N₀ := N₀) E FL)
            (mUR E FR)
          (mg θ ws we) (mδ n) T (mδ n (some (some (σ, j, f, s, r))) (Sum.inl x))
          (mUL E FL (Sum.inl x) * X * mUR E FR (Sum.inl x)) = 0 :=
      sum_eq_zero fun x _ => by simp only [mg, zero_smul]
    -- the events
    have hE : ∑ x : Fin (m₀ + 1) × Bool,
        mg (N₀ := N₀) θ ws we (some (some (σ, j, f, s, r))) (Sum.inr (Sum.inl x) : MLetter K N₀ m₀ nw) •
            autSum (mUL (N₀ := N₀) E FL)
          (mUR E FR) (mg θ ws we) (mδ n) T
              (mδ n (some (some (σ, j, f, s, r))) (Sum.inr (Sum.inl x) : MLetter K N₀ m₀ nw))
          (mUL E FL (Sum.inr (Sum.inl x) : MLetter K N₀ m₀ nw) * X * mUR E FR
              (Sum.inr (Sum.inl x) : MLetter K N₀ m₀ nw)) =
        ∑ m : Fin (m₀ + 1), if 1 + (m : ℕ) ≤ s ∧ 1 ≤ (r : ℕ) then (we σ j m * ((s : ℕ) : 𝕜)⁻¹) •
          sem θ E (FL σ) (FR σ) (we σ) m₀ nw j f (s - (1 + m)) (r - 1) (gStep θ E m X) else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_bool]
      simp only [mg, mδ, mUL, mUR, if_true, Bool.false_eq_true, if_false, one_mul, mul_one]
      split_ifs with hm
      · rw [ih _ (by dsimp only; omega) (by dsimp only; omega), ih _ (by dsimp only; omega)
          (by dsimp only; omega)]
        simp only [semY, gStep_apply, map_add, map_smul, smul_add, smul_smul]
        rw [add_comm]
      · rw [zero_smul, zero_smul, add_zero]
    -- the frame steps
    have hF : ∑ x : Bool × Fin (K + 1) × Fin (nw * (m₀ + 1) + 1),
        mg (N₀ := N₀) θ ws we (some (some (σ, j, f, s, r)))
            (Sum.inr (Sum.inr (Sum.inl x)) : MLetter K N₀ m₀ nw) • autSum (mUL (N₀ := N₀) E FL)
          (mUR E FR) (mg θ ws we) (mδ n) T
              (mδ n (some (some (σ, j, f, s, r))) (Sum.inr (Sum.inr (Sum.inl x)) : MLetter K N₀ m₀ nw))
          (mUL E FL (Sum.inr (Sum.inr (Sum.inl x)) : MLetter K N₀ m₀ nw) * X * mUR E FR
              (Sum.inr (Sum.inr (Sum.inl x)) : MLetter K N₀ m₀ nw)) =
        if (s : ℕ) = 0 ∧ 1 ≤ (f : ℕ) then ∑ s' : Fin (nw * (m₀ + 1) + 1),
          sem θ E (FL σ) (FR σ) (we σ) m₀ nw (j + 1) (f - 1) s' r (FL σ j * X * FR σ j) else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single σ, Fintype.sum_prod_type, Fintype.sum_eq_single j]
      · simp only [mg, mδ, mUL, mUR, and_true]
        split_ifs with hm
        · refine sum_congr rfl fun s' _ => ?_
          rw [one_smul, ih _ (by dsimp only; omega) (by dsimp only; omega)]
          simp only [semY]
          congr 2
          dsimp only
          omega
        · exact sum_eq_zero fun s' _ => zero_smul _ _
      · intro j' hj'
        refine sum_eq_zero fun s' _ => ?_
        simp only [mg]
        rw [if_neg fun h => hj' h.2.2.2, zero_smul]
      · intro σ' hσ'
        refine sum_eq_zero fun x _ => ?_
        simp only [mg]
        rw [if_neg fun h => hσ' h.2.2.1, zero_smul]
    -- the end
    have hD : ∑ u : Unit, mg (N₀ := N₀) θ ws we (some (some (σ, j, f, s, r)))
        (Sum.inr (Sum.inr (Sum.inr u)) : MLetter K N₀ m₀ nw) •
        autSum (mUL (N₀ := N₀) E FL) (mUR E FR) (mg θ ws we) (mδ n) T
          (mδ n (some (some (σ, j, f, s, r))) (Sum.inr (Sum.inr (Sum.inr u)) : MLetter K N₀ m₀ nw))
          (mUL E FL (Sum.inr (Sum.inr (Sum.inr u)) : MLetter K N₀ m₀ nw) * X *
            mUR E FR (Sum.inr (Sum.inr (Sum.inr u)) : MLetter K N₀ m₀ nw)) =
        if (f : ℕ) = 0 ∧ (s : ℕ) = 0 ∧ (r : ℕ) = 0 then X else 0 := by
      rw [Fintype.sum_unique]
      simp only [mg, mδ, mUL, mUR, one_mul, mul_one, autSum_fin]
      split_ifs <;> simp
    rw [hS, hE, hF, hD, zero_add]
    simp only [semY]
    have hr : (r : ℕ) ≤ nw := Nat.lt_succ_iff.mp r.2
    rcases Nat.eq_zero_or_pos (s : ℕ) with hs | hs
    · rw [hs, sem_zero]
      have h0 : ∑ m : Fin (m₀ + 1), (if 1 + (m : ℕ) ≤ 0 ∧ 1 ≤ (r : ℕ) then (we σ j m * ((0 : ℕ) : 𝕜)⁻¹) •
          sem θ E (FL σ) (FR σ) (we σ) m₀ nw j f (0 - (1 + m)) (r - 1) (gStep θ E m X) else 0) = 0 :=
        sum_eq_zero fun m _ => if_neg (by omega)
      rw [h0, zero_add]
      rcases Nat.eq_zero_or_pos (f : ℕ) with hf | hf
      · rw [hf, cont_zero, if_neg (by omega), zero_add]
        simp only [true_and]
        split_ifs <;> simp
      · obtain ⟨f', hf'⟩ : ∃ f', (f : ℕ) = f' + 1 := ⟨(f : ℕ) - 1, by omega⟩
        rw [hf', cont_succ, if_pos ⟨rfl, by omega⟩, if_neg (by omega), add_zero, LinearMap.sum_apply]
        refine sum_congr rfl fun s' _ => ?_
        rw [Module.End.mul_apply, frameMap_apply, Nat.add_sub_cancel]
    · rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero, sem_pos θ E (FL σ) (FR σ) (we σ) hr hs,
        LinearMap.sum_apply]
      refine sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [LinearMap.smul_apply, Module.End.mul_apply]
      · rfl

/-- The coefficient of the data of a main leg in the chain. -/
def mainCoef (x : MainIdx K N₀ m₀ nw) : 𝕜 :=
  ws x.1 x.2.1 x.2.2.1 (runsum x.2.2.2.1) * iw (we x.1 0) x.2.2.2.1 *
    ∏ i : Fin x.2.1, iw (we x.1 (0 + 1 + (i : ℕ))) (x.2.2.2.2 i)

/-- **The chain is the sum over the main legs.** -/
theorem autSum_init : autSum (mUL (K := K) (N₀ := N₀) (m₀ := m₀) E FL) (mUR E FR) (mg θ ws we) (mδ n)
    (n + K + 2)
    none 1 =
    ∑ x : MainIdx K N₀ m₀ nw, if (x.2.2.2.1.1 : ℕ) + ∑ i, ((x.2.2.2.2 i).1 : ℕ) = n then
      mainCoef ws we x • gFold θ E (FL x.1) (FR x.1) x.2.1 0 x.2.2.2.2 (gDrift θ E x.2.2.2.1 (E x.2.2.1))
          else 0 := by
  rw [show (n : ℕ) + K + 2 = (n + K + 1) + 1 by ring, autSum, Fintype.sum_sum_type]
  have h0 : ∑ x : (Fin (m₀ + 1) × Bool) ⊕ ((Bool × Fin (K + 1) × Fin (nw * (m₀ + 1) + 1)) ⊕ Unit),
      mg (N₀ := N₀) θ ws we none (Sum.inr x : MLetter K N₀ m₀ nw) • autSum (mUL (N₀ := N₀) E FL) (mUR E FR)
        (mg θ ws we) (mδ n) (n + K + 1) (mδ n none (Sum.inr x : MLetter K N₀ m₀ nw))
        (mUL E FL (Sum.inr x : MLetter K N₀ m₀ nw) * 1 * mUR E FR (Sum.inr x : MLetter K N₀ m₀ nw)) = 0 :=
    sum_eq_zero fun x _ => by simp only [mg, zero_smul]
  rw [h0, add_zero]
  simp only [mg, mδ, mUL, mUR, mul_one]
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun k _ => sum_congr rfl fun ord _ => ?_
  have h1 (S₀ : Fin (nw * (m₀ + 1) + 1)) := autSum_run θ ws we E FL FR n (N₀ := N₀) (n + K + 1)
    (σ, 0, k, S₀, n) (by simp; omega) (by simp; omega) (E ord)
  simp only [h1, semY, sem, LinearMap.sum_apply, smul_sum, Fin.val_zero]
  refine Eq.trans ?_ (Fintype.sum_sigma (fun d₀ : MainList m₀ nw => ∑ ds : Fin k → MainList m₀ nw,
    if (d₀.1 : ℕ) + ∑ i, ((ds i).1 : ℕ) = n then mainCoef ws we (σ, ⟨k, (ord, d₀, ds)⟩) •
      (gFold θ E (FL σ) (FR σ) k 0 ds) ((gDrift θ E d₀) (E ord)) else 0))
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d₀ _ => ?_
  have h2 := sum_runsum (M := A) d₀ (fun S₀ => ws σ k ord S₀ • if (d₀.1 : ℕ) ≤ n then
    (iw (we σ 0) d₀ • (cont θ E (FL σ) (FR σ) (we σ) m₀ nw 0 k (n - d₀.1) * gDrift θ E d₀)) (E ord) else 0)
  have h3 (S₀ : Fin (nw * (m₀ + 1) + 1)) : ws σ k ord S₀ • (if runsum d₀ = S₀ ∧ (d₀.1 : ℕ) ≤ n then
      iw (we σ 0) d₀ • (cont θ E (FL σ) (FR σ) (we σ) m₀ nw 0 k (n - d₀.1) * gDrift θ E d₀) else 0) (E ord) =
      if runsum d₀ = S₀ then ws σ k ord S₀ • (if (d₀.1 : ℕ) ≤ n then
        (iw (we σ 0) d₀ • (cont θ E (FL σ) (FR σ) (we σ) m₀ nw 0 k (n - d₀.1) * gDrift θ E d₀)) (E ord)
            else 0)
      else 0 := by
    split_ifs with h4 h5 h5 <;> simp_all
  simp only [h3]
  rw [h2]
  split_ifs with h4
  · rw [LinearMap.smul_apply, Module.End.mul_apply, cont, LinearMap.sum_apply, smul_sum, smul_sum]
    refine sum_congr rfl fun ds _ => ?_
    by_cases h5 : ∑ i, ((ds i).1 : ℕ) = n - d₀.1
    · rw [if_pos h5, if_pos (by omega), LinearMap.smul_apply, smul_smul, smul_smul, mainCoef]
    · rw [if_neg h5, if_neg (by omega), LinearMap.zero_apply, smul_zero, smul_zero]
  · rw [smul_zero]
    exact (sum_eq_zero fun ds _ => if_neg (by omega)).symm

end Chain

/-! ### The main legs on a region -/

section Region
open TermLabels
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} [NeZero q] {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {kS : ℕ} {Z : Finset V} {P : Op V q} {S : Finset V}

omit [NeZero q] in
/-- The restriction to a region is multiplicative for operators on the region. -/
theorem restrict_mul' {A B : Op V q} (hA : SupportedOn S A) : restrict S (A * B) = restrict S A * restrict S
    B :=
  GateBlocks.restrict_mul_left hA B

theorem norm_restrict' {A : Op V q} (hA : SupportedOn S A) : ‖restrict S A‖ = ‖A‖ := by
  rw [← norm_embed, embed_restrict hA]

omit [NeZero q] in
/-- Nested commutators of letters on a set stay on the set, and they commute with the restriction. -/
theorem restrict_nestedComm {A : Finset V} (hAS : A ⊆ S) {F : ℕ → Op V q} (hF : ∀ m, SupportedOn A (F m))
    (L : List ℕ) {Y : Op V q} (hY : SupportedOn A Y) :
    SupportedOn A (nestedComm (L.map F).reverse Y) ∧ restrict S (nestedComm (L.map F).reverse Y) =
      (L.map (gStep (-1 : ℂ) fun m => restrict S (F m))).prod (restrict S Y) := by
  induction L with
  | nil => exact ⟨hY, by simp⟩
  | cons m L ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.map_cons, List.reverse_cons, nestedComm_concat, List.map_cons, List.prod_cons,
        Module.End.mul_apply, ← h2,
      gStep_apply]
    refine ⟨((hF m).mul h1).sub (h1.mul (hF m)), ?_⟩
    rw [map_sub, restrict_mul' ((hF m).mono hAS), restrict_mul' (h1.mono hAS), neg_one_smul, sub_eq_add_neg]

/-- The cones of the main legs: `A j` contains the operators after `j` frame steps. -/
abbrev coneSet (G : TermLabels V ι Λ) (kS : ℕ) (Z : Finset V) (j : ℕ) : Finset V :=
    (G.reach (suzuki Λ kS))^[j + 1] Z

omit [Fintype V] in
theorem coneSet_mono (G : TermLabels V ι Λ) (kS : ℕ) (Z : Finset V) {j j' : ℕ} (h : j ≤ j') :
    coneSet G kS Z j ⊆ coneSet G kS Z j' := iterate_reach_mono _ (by omega) Z

omit [Fintype V] in
theorem coneSet_succ (G : TermLabels V ι Λ) (kS : ℕ) (Z : Finset V) (j : ℕ) :
    G.reach (suzuki Λ kS) (coneSet G kS Z j) = coneSet G kS Z (j + 1) :=
  (Function.iterate_succ_apply' (G.reach (suzuki Λ kS)) (j + 1) Z).symm

omit [NeZero q] in
theorem eventOp_mainEvents (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q)
    {m₀ nw : ℕ}
    (d : MainList m₀ nw) : (Leg.mainEvents (ι := ι) d).map (G.eventOp h kS Z P 1) =
      (orders d).map fun m => G.frameCoeff h (suzuki Λ kS) Z P m := by
  rw [Leg.mainEvents, orders, List.map_ofFn, List.map_ofFn]
  congr 1
  funext i
  simp [eventOp_inr]

omit [NeZero q] in
/-- **The words of a main interval on the region.** -/
theorem restrict_driftWord (hh : G.Terms h b) (hP : SupportedOn Z P) {j : ℕ} (hjS : coneSet G kS Z j ⊆ S)
    {m₀ nw : ℕ} (d : MainList m₀ nw) {Y : Op V q} (hY : SupportedOn (coneSet G kS Z j) Y) :
    SupportedOn (coneSet G kS Z j) (G.driftWord h kS Z P 1 (Leg.mainEvents d) Y) ∧
      restrict S (G.driftWord h kS Z P 1 (Leg.mainEvents d) Y) =
        gDrift (-1 : ℂ) (fun m => restrict S (G.frameCoeff h (suzuki Λ kS) Z P m)) d (restrict S Y) := by
  have hF (m : ℕ) : SupportedOn (coneSet G kS Z j) (G.frameCoeff h (suzuki Λ kS) Z P m) :=
    (hh.supportedOn_frameCoeff _ hP m).mono (by
      have := coneSet_mono G kS Z (Nat.zero_le j)
      simpa [coneSet] using this)
  rw [driftWord, eventOp_mainEvents]
  exact restrict_nestedComm hjS hF (orders d) hY

omit [NeZero q] in
/-- **The full steps of the main legs on the region.** The frame steps act through circuits on the region. -/
theorem restrict_foldl (hh : G.Terms h b) (hP : SupportedOn Z P) {K : ℕ} (hS : coneSet G kS Z K ⊆ S) {u : ℝ}
    {U : ℕ → Op V q} (hU : ∀ j < K, SupportedOn S (U j) ∧ ∀ X, SupportedOn (coneSet G kS Z j) X →
      G.fconj h kS u X = (U j)ᴴ * X * U j) {m₀ nw : ℕ} :
    ∀ (f j : ℕ) (ds : Fin f → MainList m₀ nw) (X : Op V q), j + f ≤ K → SupportedOn (coneSet G kS Z j) X →
    SupportedOn (coneSet G kS Z (j + f))
        ((List.ofFn fun i => Leg.mainEvents (ι := ι) (ds i)).foldl
          (fun X c => G.driftWord h kS Z P 1 c (G.fconj h kS u X)) X) ∧
      restrict S ((List.ofFn fun i => Leg.mainEvents (ι := ι) (ds i)).foldl
          (fun X c => G.driftWord h kS Z P 1 c (G.fconj h kS u X)) X) =
        gFold (-1 : ℂ) (fun m => restrict S (G.frameCoeff h (suzuki Λ kS) Z P m))
          (fun j => if j < K then (restrict S (U j))ᴴ else 1) (fun j => if j < K then restrict S (U j) else 1)
              f j ds
          (restrict S X) := by
  intro f
  induction f with
  | zero => intro j ds X _ hX; exact ⟨by simpa using hX, by simp [gFold]⟩
  | succ f ih =>
    intro j ds X hjf hX
    have hj : j < K := by omega
    have hjS : coneSet G kS Z (j + 1) ⊆ S := (coneSet_mono G kS Z (by omega)).trans hS
    obtain ⟨hU1, hU2⟩ := hU j hj
    -- the frame step
    have h1 : SupportedOn (coneSet G kS Z (j + 1)) (G.fconj h kS u X) := by
      rw [← coneSet_succ]
      exact hh.supportedOn_conj _ hX u
    have h2 : restrict S (G.fconj h kS u X) = (restrict S (U j))ᴴ * restrict S X * restrict S (U j) := by
      have hXS : SupportedOn S X := hX.mono ((coneSet_mono G kS Z (Nat.le_succ j)).trans hjS)
      rw [hU2 X hX, restrict_mul' (hU1.conjTranspose.mul hXS), restrict_mul' hU1.conjTranspose,
          restrict_conjTranspose]
    -- the events of the interval
    obtain ⟨h3, h4⟩ := restrict_driftWord hh hP hjS (ds 0) h1
    rw [List.ofFn_succ, List.foldl_cons]
    obtain ⟨h5, h6⟩ := ih (j + 1) (fun i => ds i.succ) _ (by omega) h3
    refine ⟨by rwa [show j + 1 + f = j + (f + 1) by ring] at h5, ?_⟩
    rw [h6, h4, h2, gFold_succ, Module.End.mul_apply, Module.End.mul_apply, frameMap_apply, if_pos hj, if_pos
        hj]

/-! ### The coefficients of the main legs -/

/-- The weights of the start of the chain: the kernel moment and the factors of the partial step. -/
def mws (ν : ℝ → ℂ) (a : ℝ) (σ : Bool) (k ord S₀ : ℕ) : ℂ :=
  -Complex.I * kernelMoment ν a σ k (ord + S₀) * (((ord + S₀).factorial : ℂ) * (-1) ^ (ord + S₀))

/-- The weights of the events: `-i` in the partial step, `-i (-σ a) ^ (1 + m)` in the full steps. -/
def mwe (a : ℝ) (σ : Bool) (j m : ℕ) : ℂ :=
  if j = 0 then -Complex.I else -Complex.I * ((-(timeSign σ * a) : ℝ) : ℂ) ^ (1 + m)

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem length_mainEvents' {m₀ nw : ℕ} (d : MainList m₀ nw) : (Leg.mainEvents (ι := ι) d).length = d.1 :=
  Leg.length_mainEvents d

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem map_eventDeg_mainEvents {m₀ nw : ℕ} (d : MainList m₀ nw) :
    (Leg.mainEvents (ι := ι) d).map TermLabels.eventDeg = orders d := by
  rw [Leg.mainEvents, orders, List.map_ofFn]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem sum_orders {m₀ nw : ℕ} (d : MainList m₀ nw) : (orders d).sum = ∑ i, (d.2 i : ℕ) := by
  rw [orders, List.sum_ofFn]

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem iw_zero {m₀ nw : ℕ} (a : ℝ) (σ : Bool) (d : MainList m₀ nw) :
    iw (mwe a σ 0) d = (-Complex.I) ^ (d.1 : ℕ) * (simplexWeight (orders d) : ℂ) := by
  rw [iw, ← ChainBlocks.offsetWeight_zero, ChainBlocks.ofReal_offsetWeight]
  simp only [mwe, if_true, prod_const, card_univ, Fintype.card_fin]

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem iw_succ {m₀ nw : ℕ} (a : ℝ) (σ : Bool) (j : ℕ) (d : MainList m₀ nw) :
    iw (mwe a σ (j + 1)) d = Leg.ivCoef (-(timeSign σ * a)) (Leg.mainEvents (ι := ι) d) := by
  rw [iw, Leg.ivCoef, IntervalDyson.coef, length_mainEvents', map_eventDeg_mainEvents,
    ← ChainBlocks.offsetWeight_zero, Complex.ofReal_mul, ChainBlocks.ofReal_offsetWeight]
  simp only [mwe, Nat.add_one_ne_zero, if_false, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum, Complex.ofReal_pow, sum_orders]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
/-- **The coefficient of a main leg** is the weight of its path in the chain. -/
theorem stepCoef_mainLeg (ν : ℝ → ℂ) (a : ℝ) {K N₀ m₀ nw : ℕ} (x : MainIdx K N₀ m₀ nw) :
    -Complex.I * kernelMoment ν a (Leg.mainLeg ι x).1 (Leg.mainLeg ι x).2.1
        (Leg.legDeg (Leg.mainLeg ι x).2.2) *
      Leg.legCoef' (Leg.mainLeg ι x).1 a (Leg.mainLeg ι x).2.2 = mainCoef (mws ν a) (mwe a) x := by
  obtain ⟨σ, k, ord, d₀, ds⟩ := x
  simp only [Leg.mainLeg, Leg.legCoef', Leg.legDeg, mainCoef, length_mainEvents', map_eventDeg_mainEvents,
      mws,
    iw_zero, sum_orders]
  have e1 : ((ord : ℕ) + ((d₀.1 : ℕ) + ∑ i, (d₀.2 i : ℕ))) = (ord : ℕ) + runsum d₀ := by rw [runsum]
  have e2 : ∏ i : Fin k, iw (mwe a σ (0 + 1 + (i : ℕ))) (ds i) =
      ∏ j : Fin k, Leg.ivCoef (-(timeSign σ * a)) (Leg.mainEvents (ι := ι) (ds j)) :=
    prod_congr rfl fun i _ => by rw [show 0 + 1 + (i : ℕ) = i + 1 by ring, iw_succ]
  rw [e2, show (ord : ℕ) + (d₀.1 : ℕ) + ∑ i, (d₀.2 i : ℕ) = (ord : ℕ) + runsum d₀ by rw [runsum]; ring]
  ring_nf
  rfl

/-! ### The main part of a step on the region -/

/-- The letters of the main legs on the region. -/
abbrev mainE (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (S : Finset V)
    (m : ℕ) :
    Op S q := restrict S (G.frameCoeff h (suzuki Λ kS) Z P m)

/-- The frame steps on the region, from circuits `U σ j`. -/
abbrev mainFL (S : Finset V) (K : ℕ) (U : Bool → ℕ → Op V q) (σ : Bool) (j : ℕ) : Op S q :=
  if j < K then (restrict S (U σ j))ᴴ else 1

abbrev mainFR (S : Finset V) (K : ℕ) (U : Bool → ℕ → Op V q) (σ : Bool) (j : ℕ) : Op S q :=
  if j < K then restrict S (U σ j) else 1

omit [NeZero q] in
/-- **A main leg on the region.** -/
theorem restrict_stepLeg_mainLeg (hh : G.Terms h b) (hP : SupportedOn Z P) {K N₀ m₀ nw : ℕ}
    (hS : coneSet G kS Z K ⊆ S) (ν : ℝ → ℂ) (a : ℝ) {U : Bool → ℕ → Op V q}
    (hU : ∀ σ, ∀ j < K, SupportedOn S (U σ j) ∧ ∀ X, SupportedOn (coneSet G kS Z j) X →
      G.fconj h kS (-(timeSign σ * a)) X = (U σ j)ᴴ * X * U σ j) (x : MainIdx K N₀ m₀ nw) :
    restrict S (G.stepLeg h kS Z P ν a (Leg.mainLeg ι x)) = mainCoef (mws ν a) (mwe a) x •
      gFold (-1 : ℂ) (mainE G h kS Z P S) (mainFL S K U x.1) (mainFR S K U x.1) x.2.1 0 x.2.2.2.2
        (gDrift (-1 : ℂ) (mainE G h kS Z P S) x.2.2.2.1 (mainE G h kS Z P S x.2.2.1)) := by
  rw [TermLabels.stepLeg, map_smul, stepCoef_mainLeg]
  congr 1
  obtain ⟨σ, k, ord, d₀, ds⟩ := x
  have h0 : coneSet G kS Z 0 ⊆ S := (coneSet_mono G kS Z (Nat.zero_le K)).trans hS
  have hF : SupportedOn (coneSet G kS Z 0) (G.frameCoeff h (suzuki Λ kS) Z P ord) := by
    simpa [coneSet] using hh.supportedOn_frameCoeff (suzuki Λ kS) hP (ord : ℕ)
  obtain ⟨h1, h2⟩ := restrict_driftWord hh hP h0 d₀ hF
  obtain ⟨-, h3⟩ := restrict_foldl hh hP hS (hU σ) (k : ℕ) 0 ds _ (by omega) h1
  simp only [Leg.mainLeg, TermLabels.legOp]
  rw [h3, h2]

omit [NeZero q] in
/-- **The main part of the generator of a step on the region is a chain.** -/
theorem restrict_mainCoeff (hh : G.Terms h b) (hP : SupportedOn Z P) {K N₀ m₀ nw : ℕ}
    (hS : coneSet G kS Z K ⊆ S) (ν : ℝ → ℂ) (a : ℝ) {U : Bool → ℕ → Op V q}
    (hU : ∀ σ, ∀ j < K, SupportedOn S (U σ j) ∧ ∀ X, SupportedOn (coneSet G kS Z j) X →
      G.fconj h kS (-(timeSign σ * a)) X = (U σ j)ᴴ * X * U σ j) {n : ℕ} (hn : n ≤ nw) :
    restrict S (G.mainCoeff h kS Z P ν a K N₀ m₀ nw n) =
      autSum (mUL (K := K) (N₀ := N₀) (m₀ := m₀) (mainE G h kS Z P S) (mainFL S K U))
        (mUR (mainE G h kS Z P S) (mainFR S K U)) (mg (-1 : ℂ) (mws ν a) (mwe a))
        (mδ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (nw + 1))) (n + K + 2)
        none 1 := by
  rw [TermLabels.mainCoeff, map_sum, Leg.sum_mainLegs hn,
    autSum_init (-1 : ℂ) (mws ν a) (mwe a) (mainE G h kS Z P S) (mainFL S K U) (mainFR S K U)
      (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (nw + 1))]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h1
  · exact restrict_stepLeg_mainLeg hh hP hS ν a hU x
  · rfl

/-! ### The weights -/

/-- **The majorant of the operator of a leg**: the frame coefficient and twice the norms of the events, as in
`LegWeights.norm_legOp_le`. -/
def legMaj (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) {k : ℕ}
    (ω : LegData ι k) : ℝ :=
  ‖G.frameCoeff h (suzuki Λ kS) Z P ω.1‖ * ((ω.2.1.map fun e => 2 * ‖G.eventOp h kS Z P 1 e‖).prod *
    ∏ j, ((ω.2.2 j).map fun e => 2 * ‖G.eventOp h kS Z P 1 e‖).prod)

/-- **The weight of the main part of a step**: the sum over the main legs of the coefficient times the
majorant. -/
def mainWeight (G : TermLabels V ι Λ) (h : ι → Op V q) (kS : ℕ) (Z : Finset V) (P : Op V q) (ν : ℝ → ℂ)
    (a : ℝ)
    (K N₀ m₀ nw n : ℕ) : ℝ :=
  ∑ p ∈ (Leg.mainLegs ι K N₀ m₀ nw).filter (fun p => Leg.legIns p.2.2 = n),
    ‖-Complex.I * kernelMoment ν a p.1 p.2.1 (Leg.legDeg p.2.2) * Leg.legCoef' p.1 a p.2.2‖ * legMaj G h kS Z
        P p.2.2

theorem gStep_real (E' : ℕ → ℝ) (m : ℕ) (X : ℝ) : gStep (1 : ℝ) E' m X = 2 * E' m * X := by
  rw [gStep_apply, one_smul]; ring

theorem gDrift_real {m₀ nw : ℕ} (E' : ℕ → ℝ) (d : MainList m₀ nw) (X : ℝ) :
    gDrift (1 : ℝ) E' d X = ((orders d).map fun m => 2 * E' m).prod * X := by
  rw [gDrift]
  generalize orders d = L
  induction L generalizing X with
  | nil => simp
  | cons m L ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, gStep_real, List.map_cons,
      List.prod_cons]; ring

theorem gFold_real {m₀ nw : ℕ} (E' : ℕ → ℝ) : ∀ (f j : ℕ) (ds : Fin f → MainList m₀ nw) (X : ℝ),
    gFold (1 : ℝ) E' (fun _ => 1) (fun _ => 1) f j ds X =
        (∏ i, ((orders (ds i)).map fun m => 2 * E' m).prod) * X := by
  intro f
  induction f with
  | zero => intro j ds X; simp [gFold]
  | succ f ih =>
    intro j ds X
    rw [gFold_succ, Module.End.mul_apply, Module.End.mul_apply, frameMap_apply, ih, gDrift_real,
        Fin.prod_univ_succ]
    ring

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem norm_iw {m₀ nw : ℕ} (we : ℕ → ℂ) (d : MainList m₀ nw) : ‖iw we d‖ = iw (fun m => ‖we m‖) d := by
  rw [iw, iw, norm_mul, norm_prod, ← ChainBlocks.ofReal_offsetWeight, Complex.norm_real,
    Real.norm_of_nonneg (ChainBlocks.offsetWeight_pos _ _).le]

omit [Fintype V] [DecidableEq V] [Fintype ι] [NeZero q] in
theorem norm_mainCoef {K N₀ m₀ nw : ℕ} (ws : Bool → ℕ → ℕ → ℕ → ℂ) (we : Bool → ℕ → ℕ → ℂ)
    (x : MainIdx K N₀ m₀ nw) :
    ‖mainCoef ws we x‖ = mainCoef (fun σ k o s => ‖ws σ k o s‖) (fun σ j m => ‖we σ j m‖) x := by
  rw [mainCoef, mainCoef, norm_mul, norm_mul, norm_prod, norm_iw]
  simp only [norm_iw]

omit [NeZero q] in
theorem legMaj_mainLeg {K N₀ m₀ nw : ℕ} (x : MainIdx K N₀ m₀ nw) :
    legMaj G h kS Z P (Leg.mainLeg ι x).2.2 =
      gFold (1 : ℝ) (fun m => ‖G.frameCoeff h (suzuki Λ kS) Z P m‖) (fun _ => 1) (fun _ => 1) x.2.1 0
          x.2.2.2.2
        (gDrift (1 : ℝ) (fun m => ‖G.frameCoeff h (suzuki Λ kS) Z P m‖) x.2.2.2.1
          ‖G.frameCoeff h (suzuki Λ kS) Z P x.2.2.1‖) := by
  have e (d : MainList m₀ nw) : (Leg.mainEvents (ι := ι) d).map (fun e => 2 * ‖G.eventOp h kS Z P 1 e‖) =
      (orders d).map fun m => 2 * ‖G.frameCoeff h (suzuki Λ kS) Z P m‖ := by
    rw [Leg.mainEvents, orders, List.map_ofFn, List.map_ofFn]
    congr 1
    funext i
    simp [TermLabels.eventOp_inr]
  rw [gFold_real, gDrift_real, legMaj]
  simp only [Leg.mainLeg, e]
  ring_nf
  rfl

omit [NeZero q] in
theorem norm_mg {K N₀ m₀ nw : ℕ} (ν : ℝ → ℂ) (a : ℝ) :
    (fun y x => ‖mg (K := K) (N₀ := N₀) (m₀ := m₀) (nw := nw) (-1 : ℂ) (mws ν a) (mwe a) y x‖) =
      mg (1 : ℝ) (fun σ k o s => ‖mws ν a σ k o s‖) (fun σ j m => ‖mwe a σ j m‖) := by
  funext y x
  rcases y with _ | _ | ⟨σ, j, f, s, r⟩ <;> rcases x with x | x | x | x <;> simp only
      [mg, norm_zero, norm_one] <;>
    split_ifs <;> simp

omit [NeZero q] in
/-- **The total weight of the chain is the weight of the main legs.** -/
theorem autSum_mainWeight (ν : ℝ → ℂ) (a : ℝ) {K N₀ m₀ nw n : ℕ} (hn : n ≤ nw) :
    autSum (mUL (K := K) (N₀ := N₀) (m₀ := m₀) (fun m => ‖G.frameCoeff h (suzuki Λ kS) Z P m‖)
        (fun _ _ => (1 : ℝ)))
      (mUR (fun m => ‖G.frameCoeff h (suzuki Λ kS) Z P m‖) (fun _ _ => (1 : ℝ)))
      (fun y x => ‖mg (-1 : ℂ) (mws ν a) (mwe a) y x‖) (mδ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (nw + 1)))
          (n + K + 2)
      none 1 = mainWeight G h kS Z P ν a K N₀ m₀ nw n := by
  rw [norm_mg, autSum_init (1 : ℝ) _ _ _ (fun _ _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)), mainWeight,
      Leg.sum_mainLegs hn]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h1
  · rw [stepCoef_mainLeg, norm_mainCoef, legMaj_mainLeg, smul_eq_mul]
  · rfl

end Region

end MainChain

open MainChain in
/-- **Blocks of the main part of the generator of a step** (on a region `S` that contains the cone of the
main legs). The scale is any number `α ≥ mainWeight`, the weight of the main legs with the majorants of their
operators. The cost is polynomial in the size of the region and in the cut-offs `K, N₀, m₀, nw`. The
constants depend only on `q`, on the number of colours, on the order of the product formula, on the size `n₀`
of the supports and on the bound `N` for the cone of the slope. -/
theorem hasBlock_mainCoeff (q : ℕ) [NeZero q] (hq : 2 ≤ q) (Λ kS n₀ N : ℕ) : ∃ C K' : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] (G : TermLabels V ι Λ) {h : ι → Op V q}
        {b : ℝ},
    G.Terms h b → (∀ i, #(G.supp i) ≤ n₀) → ∀ {Z : Finset V} {P : Op V q}, SupportedOn Z P →
    #(G.reach (suzuki Λ kS) Z) ≤ N → ∀ (ν : ℝ → ℂ) (a : ℝ) (K N₀ m₀ nw n : ℕ) (S : Finset V),
    (G.reach (suzuki Λ kS))^[K + 1] Z ⊆ S → ∀ α : ℝ, 0 < α → mainWeight G h kS Z P ν a K N₀ m₀ nw n ≤ α →
    HasBlock (C * (#S + K + N₀ + m₀ + nw + 1) ^ K') (C * (#S + K + N₀ + m₀ + nw + 1) ^ K') α
      (restrict S (G.mainCoeff h kS Z P ν a K N₀ m₀ nw n)) := by
  obtain ⟨C₁, K₁, key⟩ := hasBlock_autSum_of_zero.{0, 0} q hq
  set D₀ := WordPhase.synthDepth q (N + 1) + TermLabels.frameStepDepth q n₀ (suzuki Λ kS).length with hD₀
  refine ⟨C₁ * (D₀ + 16) ^ K₁ + WordPhase.synthDepth q 1 + 1, 5 * K₁,
    fun {V} _ _ {ι} _ G h b hh hn₀ Z P hP hN ν a K N₀ m₀ nw n S hS α hα hw => ?_⟩
  set x := #S + K + N₀ + m₀ + nw + 1 with hx
  have hx1 : 1 ≤ x ^ (5 * K₁) := Nat.one_le_pow _ _ (by omega)
  by_cases hn : n ≤ nw
  swap
  · rw [TermLabels.mainCoeff_eq_zero G h kS Z P ν a (by omega), map_zero]
    refine (HasBlock.zero hq hα).mono ?_ ?_
    · calc WordPhase.synthDepth q 1 ≤ (C₁ * (D₀ + 16) ^ K₁ + WordPhase.synthDepth q 1 + 1) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hx1
    · calc 1 ≤ (C₁ * (D₀ + 16) ^ K₁ + WordPhase.synthDepth q 1 + 1) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hx1
  -- the circuits for the frame steps
  have hcone : ∀ σ : Bool, ∀ j : ℕ, j < K → ∃ U : Op V q, SupportedOn S U ∧
      FreeDepth (1 * TermLabels.frameStepDepth q n₀ (suzuki Λ kS).length) (restrict S U) ∧
      ∀ X, SupportedOn (coneSet G kS Z j) X → G.fconj h kS (-(timeSign σ * a)) X = Uᴴ * X * U := by
    intro σ j hj
    obtain ⟨U, h1, h2, h3⟩ := hh.exists_cone_circuit hn₀ (suzuki Λ kS) (-(timeSign σ * a)) 1
      (A := coneSet G kS Z j) (S := S) (by
        rw [Function.iterate_one, coneSet_succ]
        exact (coneSet_mono G kS Z (by omega)).trans hS)
    refine ⟨U, h1, h2, fun X hX => ?_⟩
    rw [TermLabels.fconj, ← h3 X hX, pow_one]
  choose! U hU using hcone
  rw [restrict_mainCoeff hh hP hS ν a (fun σ j hj => ⟨(hU σ j hj).1, (hU σ j hj).2.2⟩) hn]
  -- the letters
  have hZS : G.reach (suzuki Λ kS) Z ⊆ S := by
    have := (coneSet_mono G kS Z (Nat.zero_le K)).trans hS
    simpa [coneSet] using this
  have hE (m : ℕ) (hm : mainE G h kS Z P S m ≠ 0) :
      HasBlock (D₀ + 1) (D₀ + 1) ‖G.frameCoeff h (suzuki Λ kS) Z P m‖ (mainE G h kS Z P S m) := by
    have h1 : G.frameCoeff h (suzuki Λ kS) Z P m ≠ 0 := fun h0 => hm (by simp [mainE, h0])
    exact (TermLabels.hasBlock_restrict hq hZS (hh.supportedOn_frameCoeff _ hP m) hN (norm_pos_iff.mpr h1)
      le_rfl).mono (by omega) (by omega)
  have hone : HasBlock (D₀ + 1) (D₀ + 1) 1 (1 : Op S q) := HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
  have hF (σ : Bool) (j : ℕ) : HasBlock (D₀ + 1) (D₀ + 1) 1 (mainFL S K U σ j) ∧
      HasBlock (D₀ + 1) (D₀ + 1) 1 (mainFR S K U σ j) := by
    simp only [mainFL, mainFR]
    split_ifs with hj
    · have h1 := HasBlock.of_circuit (hU σ j hj).2.1
      exact ⟨h1.conjTranspose.mono (by omega) (Nat.zero_le _), h1.mono (by omega) (Nat.zero_le _)⟩
    · exact ⟨hone, hone⟩
  have h1 := key (V := S) (Y := MState K m₀ nw) (Λ := MLetter K N₀ m₀ nw) (T := n + K + 2) (D := D₀ + 1)
    (UL := mUL (mainE G h kS Z P S) (mainFL S K U)) (UR := mUR (mainE G h kS Z P S) (mainFR S K U)) (M := 1)
    (βL := mUL (fun m => ‖G.frameCoeff h (suzuki Λ kS) Z P m‖) (fun _ _ => (1 : ℝ)))
    (βR := mUR (fun m => ‖G.frameCoeff h (suzuki Λ kS) Z P m‖) (fun _ _ => (1 : ℝ))) (βM := 1)
    (fun y => by rcases y with y | y | y | y <;> simp only [mUL] <;> (try split_ifs) <;> positivity)
    (fun y => by rcases y with y | y | y | y <;> simp only [mUR] <;> (try split_ifs) <;> positivity)
    (fun y hy => by
      rcases y with y | ⟨m, b⟩ | y | y <;> simp only [mUL] at hy ⊢
      · exact hE _ hy
      · split_ifs with hb
        · exact hone
        · exact hE _ (by simpa [hb] using hy)
      · exact (hF _ _).1
      · exact hone)
    (fun y hy => by
      rcases y with y | ⟨m, b⟩ | y | y <;> simp only [mUR] at hy ⊢
      · exact hone
      · split_ifs with hb
        · exact hE _ (by simpa [hb] using hy)
        · exact hone
      · exact (hF _ _).2
      · exact hone) hone (mg (-1 : ℂ) (mws ν a) (mwe a)) (mδ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (nw + 1))) none
          α hα
    (by rw [autSum_mainWeight ν a hn]; exact hw)
  -- the cost
  have a1 : K + 1 ≤ x := by omega
  have a2 : N₀ + 1 ≤ x := by omega
  have a3 : m₀ + 1 ≤ x := by omega
  have a4 : nw + 1 ≤ x := by omega
  have a5 : nw * (m₀ + 1) + 1 ≤ x * x := by nlinarith
  have cY : Fintype.card (MState K m₀ nw) ≤ 2 * x ^ 5 + 2 := by
    simp only [MState, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ 2 * (x * (x * ((x * x) * x))) + 1 + 1 := by gcongr
      _ = 2 * x ^ 5 + 2 := by ring
  have cL : Fintype.card (MLetter K N₀ m₀ nw) ≤ 2 * x ^ 4 + 2 * x + 2 * x ^ 3 + 1 := by
    simp only [MLetter, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    calc _ ≤ 2 * (x * (x * (x * x))) + (x * 2 + (2 * (x * (x * x)) + 1)) := by gcongr
      _ = 2 * x ^ 4 + 2 * x + 2 * x ^ 3 + 1 := by ring
  have cS : Fintype.card S = #S := Fintype.card_coe S
  have p1 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
  have p2 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p3 : x ^ 4 ≤ x ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p0 : 1 ≤ x := by omega
  have hsum : Fintype.card S + Fintype.card (MState K m₀ nw) + Fintype.card (MLetter K N₀ m₀ nw) +
      (n + K + 2) +
      (D₀ + 1) + 1 ≤ (D₀ + 16) * x ^ 5 := by
    have : (D₀ + 16) * x ^ 5 = D₀ * x ^ 5 + 16 * x ^ 5 := by ring
    have hD : D₀ ≤ D₀ * x ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hcost : C₁ * (Fintype.card S + Fintype.card (MState K m₀ nw) + Fintype.card (MLetter K N₀ m₀ nw) +
      (n + K + 2) + (D₀ + 1) + 1) ^ K₁ ≤ (C₁ * (D₀ + 16) ^ K₁ + WordPhase.synthDepth q 1 + 1) * x ^
          (5 * K₁) := by
    calc _ ≤ C₁ * ((D₀ + 16) * x ^ 5) ^ K₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)
      _ = C₁ * (D₀ + 16) ^ K₁ * x ^ (5 * K₁) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact h1.mono hcost hcost

end GibbsDepth
