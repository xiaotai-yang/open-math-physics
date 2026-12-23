import GibbsDepth.LocalUpdates
import GibbsDepth.LengthStepsAux
import GibbsDepth.Reduction

/-!
# The exact ensemble by local updates

`LocalUpdates.lean` prepares the unit vector of one branch. This file combines the branches to an exact
ensemble with approximate circuits, `ExactEnsemble` of Eq. (23).

The density is written as `S (t D A D†) S†` up to normalization. Here `A` has an exact resolution at the base
length `ℓ` (`BranchSum`), `D` is the product of the thermal corrections with lengths between `ℓ` and `X₀`, and
`S` collects the longer corrections. The mixed inputs of the branches are resolved into words. So every
branch vector has the form `S D G |v⟩` with a branch product `G` and a word `v`. The circuits ignore `S`,
which costs `2 ‖S⁻¹ - 1‖` by Lemma 1, and prepare the direction of `D G |v⟩` by local updates.

**Main results**
* `exactEnsemble_of_branches`: circuits for the branch vectors give an exact ensemble. The weights are those
  of Eq. (15), and one more layer prepares the words from the word of zeros.
* `exists_ensemble_circuit`: the result for any list of corrections and any resolution at the base length.
* `exists_gibbs_circuit`: the result for `H.gibbs β`, with the corrections of Proposition 5 through the length
  `X₀` (`LengthSteps.correctionList`) and the error `e^{-2 E}`, `E = log (2 L / ε)`.
* `exists_gibbs_circuit_of_synthesis`: the same without hypotheses on circuits, by exact synthesis of the
  phases. Its depth is exponential in the number of data sites.

In `exists_ensemble_circuit` and `exists_gibbs_circuit` the depth is
`(number of layers) * (number of colors) * (depth of one update) + (depth of the unitary frame) + 1`.
The circuits for the phases (H1) and the work space (H2) are hypotheses, for all branches, all words and all
sublists of the framed lists.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open LocalUpdates

/-! ### Branch vectors and the exact ensemble -/

namespace LocalUpdates

section Words
variable {L q : ℕ} [NeZero L]

/-- A product of one-site unitaries is one layer of gates. -/
theorem depthOn_productOp {M : Site L → Matrix (Fin q) (Fin q) ℂ}
    (hM : ∀ x, M x ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) : DepthOn univ 1 (productOp M) := by
  refine .layer ⟨(univ : Finset (Site L)).toList.map fun x =>
    ({x}, productOp fun y => if y = x then M x else 1), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (nodup_toList _).imp fun h => ?_
    rw [disjoint_singleton]; exact h
  · intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
    refine ⟨subset_univ _, .inl ⟨x, rfl⟩, LocalStability.supportedOn_productOp fun y hy => ?_,
      productOp_mem_unitary fun y => ?_⟩
    · exact if_neg (by simpa using hy)
    · dsimp only
      split_ifs
      · exact hM x
      · exact one_mem _
  · rw [List.map_map]
    have := BlockEnsemble.prod_site_ops M (univ : Finset (Site L)).toList (nodup_toList _)
    simp only [mem_toList, mem_univ, if_true] at this
    exact this.symm

/-- One layer of one-site gates maps the word of zeros to a given word. -/
theorem exists_word_layer [NeZero q] (v : Word (Site L) q) : ∃ X : Op (Site L) q,
    DepthOn univ 1 X ∧ X *ᵥ Pi.single 0 1 = Pi.single v 1 := by
  refine ⟨productOp fun x => siteShift (v x), depthOn_productOp fun x => siteShift_mem_unitary _, ?_⟩
  ext i
  rw [mulVec_single_one, col_apply, productOp_apply]
  simp only [siteShift, of_apply, Pi.zero_apply, zero_add]
  rw [Pi.single_apply]
  by_cases h : i = v
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, i x ≠ v x := by
      by_contra h'; push Not at h'; exact h (funext h')
    exact prod_eq_zero (mem_univ x) (if_neg hx)

/-- The unit vector of a list after an operator close to the identity: the direction of `S (gprod l) |w⟩` is
within `2 τ` of the unit vector of `l` if `‖S⁻¹ - 1‖ ≤ τ`. -/
theorem vnorm_normalize_sub_gateVec_le {S Si : Op (Site L) q} (hS : Si * S = 1) {τ : ℝ}
    (hτ : ‖Si - 1‖ ≤ τ) (w : Word (Site L) q) (l : List (Gate (Site L) q)) :
    vnorm (normalize (S *ᵥ (gprod l *ᵥ Pi.single w 1)) - gateVec w l) ≤ 2 * τ := by
  have h0 : S *ᵥ (gprod l *ᵥ Pi.single w 1) ≠ 0 := fun h => by
    have h1 := congrArg (Si *ᵥ ·) h
    simp only [mulVec_mulVec _ Si S, hS, one_mulVec, mulVec_zero] at h1
    exact gprod_mulVec_single_ne_zero w l h1
  have h1 : ‖(1 : Op (Site L) q) * Si - 1‖ ≤ τ := by rwa [Matrix.one_mul]
  have h2 := normalize_replace hS h1 (gprod l *ᵥ Pi.single w 1) h0
  rwa [one_mulVec] at h2

end Words

end LocalUpdates

section Ensemble
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **From circuits for the branches to an exact ensemble.** Let `B = S (∑ a_z |ψ_z⟩⟨ψ_z|) S†` with `a_z ≥ 0`
and branch vectors `ψ_z = gprod (l z) |w z⟩`, where `S` is invertible with `‖S⁻¹ - 1‖ ≤ τ`. If for every
branch a circuit of depth `D` maps the word `w z` to a unit multiple of the unit vector of `l z` up to the
error `ε`, then `B / Tr B` has an exact ensemble with circuits of depth `D + 1` and vector error `ε + 2 τ`.
The probabilities are those of Eq. (15). The operator `S` changes the weights and the vectors of the
ensemble, but the circuits ignore it. -/
theorem exactEnsemble_of_branches {ι : Type*} [Fintype ι] {S Si B : Op (Site L) q} (hS : Si * S = 1)
    {τ ε : ℝ} (hτ : ‖Si - 1‖ ≤ τ) {a : ι → ℝ} (ha : ∀ z, 0 ≤ a z) {w : ι → Word (Site L) q}
    {l : ι → List (Gate (Site L) q)}
    (hB : B = S * (∑ z, (a z : ℂ) • ket (gprod (l z) *ᵥ Pi.single (w z) 1)) * Sᴴ) (hB0 : B ≠ 0) {D : ℕ}
    (hU : ∀ z, ∃ U : Op (Site L) q, HasDepth D U ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧
      vnorm (U *ᵥ Pi.single (w z) 1 - θ • gateVec (w z) (l z)) ≤ ε) :
    ExactEnsemble (D + 1) (ε + 2 * τ) ((trace B)⁻¹ • B) := by
  classical
  have hne : ∑ z, (a z : ℂ) • ket (gprod (l z) *ᵥ (Pi.single (w z) 1 : Word (Site L) q → ℂ)) ≠ 0 := by
    intro h0
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hB
    exact hB0 hB
  obtain ⟨-, hp0, hp1, hρ⟩ := transformed_ensemble hS ha _ hne
  rw [← hB] at hρ
  set ψ : ι → Word (Site L) q → ℂ := fun z => gprod (l z) *ᵥ Pi.single (w z) 1 with hψ
  set p : ι → ℝ := fun z => a z * vnorm (S *ᵥ ψ z) ^ 2 / ∑ z', a z' * vnorm (S *ᵥ ψ z') ^ 2 with hp
  choose U hUd θ hθ hUe using hU
  choose X hXd hXw using fun z => exists_word_layer (w z)
  let e := Fintype.equivFin ι
  refine ⟨_, fun i => p (e.symm i), fun i => normalize (S *ᵥ ψ (e.symm i)),
    fun i => U (e.symm i) * X (e.symm i), fun i => hp0 _, ?_, fun i => ?_, fun i => ?_, ?_,
    fun i => ⟨θ (e.symm i), hθ _, ?_⟩⟩
  · rw [e.symm.sum_comp p]; exact hp1
  · exact ((depthOn_univ.mpr (hUd _)).mul (hXd _)).hasDepth
  · refine vnorm_normalize fun h => ?_
    have h1 := congrArg (Si *ᵥ ·) h
    simp only [mulVec_mulVec _ Si S, hS, one_mulVec, mulVec_zero] at h1
    exact gprod_mulVec_single_ne_zero _ _ h1
  · rw [e.symm.sum_comp fun z => (p z : ℂ) • ket (normalize (S *ᵥ ψ z))]
    exact hρ
  · rw [← mulVec_mulVec, hXw]
    refine (vnorm_sub_le_add _ (θ (e.symm i) • gateVec (w (e.symm i)) (l (e.symm i))) _).trans
      (add_le_add (hUe _) ?_)
    rw [← smul_sub, vnorm_smul, hθ, one_mul, vnorm_sub_comm]
    exact vnorm_normalize_sub_gateVec_le hS hτ _ _

/-- A branch sum, resolved into basis letters. Every branch has the form `gprod (l ++ G) |v⟩` with a branch
list `G` and a word `v`. The list `l` acts after all branches. -/
theorem exists_word_branches {k r : ℕ} {η : ℝ} {A : Op (Site L) q} (hA : BranchSum k r η A)
    (l : List (Gate (Site L) q)) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ)
      (G : ι → List (List (Gate (Site L) q))) (v : ι → Word (Site L) q),
      (∀ z, 0 ≤ a z) ∧ (∀ z, IsBranch k r η (G z)) ∧
      gprod l * A * (gprod l)ᴴ = ∑ z, (a z : ℂ) • ket (gprod (l ++ (G z).flatten) *ᵥ Pi.single (v z) 1) := by
  classical
  obtain ⟨Z, _, c, G, w, R, hc, hG, -, hsum⟩ := hA
  refine ⟨Z × Word (Site L) q, inferInstance,
    fun z => c z.1 * if ∀ x, x ∉ R z.1 → z.2 x = w z.1 x then ((q : ℝ)⁻¹) ^ #(R z.1) else 0,
    fun z => G z.1, fun z => z.2, fun z => mul_nonneg (hc _) (by split_ifs <;> positivity),
    fun z => hG z.1, ?_⟩
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [BlockEnsemble.inputDens_eq_sum, Matrix.mul_sum, Matrix.sum_mul, smul_sum, Matrix.mul_sum,
    Matrix.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [wordState_eq_ket, gprod_append, ← mulVec_mulVec, ← mul_ket_mul, ← mul_ket_mul,
    Complex.ofReal_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

end Ensemble

/-! ### The ensemble from a resolution at the base length and a list of corrections -/

/-- **The exact ensemble by local updates.** The constants `K`, `M`, `c` of the list of corrections and the
number `k` of layers of a branch determine a length `ℓ₀` and a rate `c₂ > 0`. Let

`B = S (t D A D†) S†`, with `t > 0`, `S` invertible and `‖S⁻¹ - 1‖ ≤ τ`,

where `A` has an exact resolution `BranchSum` at the base length `ℓ ≥ ℓ₀`, with at most `k` layers of diameter
`K ℓ` and weak changes of size `e^{-c ℓ log ℓ}`, and `D` is the product of the list `Ts` of corrections with
lengths between `ℓ` and `X₀`. The operator `S` collects what is dropped. Suppose that for every branch list
`G`, every word `w` and every sublist `l` of the framed list of `Ts ++ G` the hypotheses `PhaseCircuits` (H1)
and `WorkSpace` (H2) hold. Then `B / Tr B` has an exact ensemble with circuits of depth

`(#Ts + k) * ((4 X₂ + 1)² * (2 d₁ + 2 d₂)) + frameDepth q K (M + k) ℓ + 1`

and any vector error `δ ≥ (#Ts + k) * L² * (4 ε₁ + 4 ε₂ + 10 lineError c₂ ρ r ℓ) + 2 τ` with
`ρ = K X₀ + K (M + k) ℓ`. -/
theorem exists_ensemble_circuit (K M k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q ℓ X₀ r X₁ Xd Xw X₂ T d₁ d₂ : ℕ} [NeZero L] [NeZero q] {ε₁ ε₂ τ δ t : ℝ}
      {Ts : List (ℕ × List (Gate (Site L) q))} {S Si A B : Op (Site L) q}, ℓ₀ ≤ ℓ → ℓ ≤ X₀ →
      PreparationList Site.dist K M ℓ c Ts → (∀ p ∈ Ts, p.1 ≤ X₀) →
      BranchSum k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) A →
      Si * S = 1 → ‖Si - 1‖ ≤ τ → 0 < t →
      B = S * ((t : ℂ) • (gprod (Ts.map Prod.snd).flatten * A * (gprod (Ts.map Prod.snd).flatten)ᴴ)) * Sᴴ →
      B ≠ 0 →
      K * X₀ + K * (M + k) * ℓ + r ≤ X₁ → X₁ + coneConst K (M + k) * X₀ ≤ Xd → Xw ≤ X₂ → 0 ≤ ε₁ →
      (∀ G : List (List (Gate (Site L) q)),
        IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) G → ∀ (w : Word (Site L) q)
          (l : List (Gate (Site L) q)), l.Sublist (framedGates ℓ (Ts ++ G.map fun m => (ℓ, m))) →
            PhaseCircuits w X₁ Xd Xw X₂ T d₁ ε₁ l) →
      (∀ G : List (List (Gate (Site L) q)),
        IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) G → ∀ (w : Word (Site L) q)
          (l : List (Gate (Site L) q)), l.Sublist (framedGates ℓ (Ts ++ G.map fun m => (ℓ, m))) →
            WorkSpace w Xd Xw T d₂ ε₂ l) →
      ((Ts.length + k : ℕ) : ℝ) * ((L : ℝ) ^ 2 *
        (4 * ε₁ + 4 * ε₂ + 10 * lineError c₂ (K * X₀ + K * (M + k) * ℓ) r ℓ)) + 2 * τ ≤ δ →
      ExactEnsemble ((Ts.length + k) * ((4 * X₂ + 1) ^ 2 * (2 * d₁ + 2 * d₂)) +
        frameDepth q K (M + k) ℓ + 1) δ ((trace B)⁻¹ • B) := by
  obtain ⟨ℓ₀, c₂, h1, h2, h3⟩ := exists_branch_circuit K (M + k) hc
  refine ⟨ℓ₀, c₂, h1, h2, ?_⟩
  intro L q ℓ X₀ r X₁ Xd Xw X₂ T d₁ d₂ _ _ ε₁ ε₂ τ δ t Ts S Si A B hℓ hℓX hT hlen hA hS hτ ht hB hB0 hX₁
    hXd hX hε₁ hphase hwork hδ
  obtain ⟨ι, _, a, G, v, ha, hG, hsum⟩ := exists_word_branches hA (Ts.map Prod.snd).flatten
  have hB' : B = S * (∑ z, ((t * a z : ℝ) : ℂ) • ket (gprod ((Ts.map Prod.snd).flatten ++ (G z).flatten) *ᵥ
      Pi.single (v z) 1)) * Sᴴ := by
    rw [hB, hsum, smul_sum]
    congr 2
    exact sum_congr rfl fun z _ => by rw [smul_smul, Complex.ofReal_mul]
  -- the error of one branch
  set u : ℝ := (L : ℝ) ^ 2 * (4 * ε₁ + 4 * ε₂ + 10 * lineError c₂ (K * X₀ + K * (M + k) * ℓ) r ℓ) with hu
  have hens := exactEnsemble_of_branches hS hτ (fun z => mul_nonneg ht.le (ha z)) hB' hB0
    (D := (Ts.length + k) * ((4 * X₂ + 1) ^ 2 * (2 * d₁ + 2 * d₂)) + frameDepth q K (M + k) ℓ)
    (ε := ((Ts.length + k : ℕ) : ℝ) * u) fun z => ?_
  · obtain ⟨n, p, φ, U, e1, e2, e3, e4, e5, e6⟩ := hens
    refine ⟨n, p, φ, U, e1, e2, e3, e4, e5, fun z => ?_⟩
    obtain ⟨θ, hθ, h4⟩ := e6 z
    exact ⟨θ, hθ, h4.trans hδ⟩
  · have hLs := hT.append_branch (hG z)
    have hlen' : ∀ p ∈ Ts ++ (G z).map (fun m => (ℓ, m)), p.1 ≤ X₀ := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact hlen p hp
      · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
        exact hℓX
    obtain ⟨U, hU, θ, hθ, h4⟩ := h3 (v z) hℓ hℓX hLs hlen' hX₁ hXd hX hε₁ (hphase (G z) (hG z) (v z))
      (hwork (G z) (hG z) (v z))
    have hn : (Ts ++ (G z).map fun m => (ℓ, m)).length ≤ Ts.length + k := by
      rw [List.length_append, List.length_map]
      exact Nat.add_le_add_left (hG z).1.1 _
    refine ⟨U, ((depthOn_univ.mpr hU).mono_depth (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hn) _)).hasDepth, θ, hθ, ?_⟩
    rw [flatten_append_branch] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ?_)
    -- the error is nonnegative
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h5⟩ := hwork (G z) (hG z) (v z) [] (List.nil_sublist _) 0
    have h6 : 0 ≤ ε₂ := (vnorm_nonneg _).trans h5
    have h7 : 0 ≤ lineError c₂ (K * X₀ + K * (M + k) * ℓ) r ℓ := by unfold lineError; positivity
    positivity

/-! ### Gibbs states -/

namespace LengthSteps
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- The thermal corrections with lengths above `ℓ` and at most `X₀`, with the largest length first. -/
def correctionList (G : Scales L r₀) (H : Interaction L q r₀ b) (ℓ X₀ : ℕ) :
    List (ℕ × List (Gate (Site L) q)) :=
  stageList (fun j => G.len (cut G ℓ + j)) (fun j => G.lengthLayers H (cut G ℓ + j)) (cut G X₀ - cut G ℓ)

variable {G : Scales L r₀} {H : Interaction L q r₀ b} {ℓ X₀ : ℕ}

/-- The amplitude through the length `X₀` is the product of the corrections, applied to the amplitude through
the length `ℓ`. -/
theorem gprod_correctionList_mul (h : ℓ ≤ X₀) :
    gprod ((correctionList G H ℓ X₀).map Prod.snd).flatten * ampProd G H (cut G ℓ) =
      ampProd G H (cut G X₀) := by
  have h1 := thermalProd_mul_ampProd G H (cut G ℓ) (cut G X₀ - cut G ℓ)
  rw [Nat.add_sub_cancel' (cut_mono G h)] at h1
  rw [correctionList, gprod_stageList]
  exact h1

theorem length_stageList_le {len : ℕ → ℕ} {T : ℕ → List (List (Gate (Site L) q))} {n k : ℕ}
    (h : ∀ j < n, (T j).length ≤ k) : (stageList len T n).length ≤ k * n := by
  induction n with
  | zero => simp [stageList]
  | succ n ih =>
    rw [stageList, List.length_append, List.length_map, Nat.mul_succ, add_comm]
    exact Nat.add_le_add (ih fun j hj => h j (hj.trans (Nat.lt_succ_self n))) (h n (Nat.lt_succ_self n))

theorem Facts.length_correctionList_le {C : ℕ} {c : ℝ} (h : Facts C c G H) :
    (correctionList G H ℓ X₀).length ≤ 256 * (cut G X₀ - cut G ℓ) :=
  length_stageList_le fun j hj => (h.layered (cut G ℓ + j) (by have := cut_le G X₀; omega)).1

theorem correctionList_len_le {p : ℕ × List (Gate (Site L) q)} (hp : p ∈ correctionList G H ℓ X₀) :
    p.1 ≤ X₀ := by
  obtain ⟨j, hj, h1, -⟩ := mem_stageList hp
  rw [h1]
  exact len_le_of_lt_cut G _ (by omega)

/-- The corrections form a preparation list. -/
theorem Facts.preparationList {C K : ℕ} {c c' : ℝ} (h : Facts C c G H) (hK : C ≤ K) (hc : c' ≤ c) :
    PreparationList Site.dist K (2 * 256) ℓ c' (correctionList G H ℓ X₀) := by
  have hp := cut_le G X₀
  refine preparationList_stageList (fun j _ => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj g hg => ?_
  · rw [← add_assoc, G.len_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) G.hM)
  · exact (lt_len_cut G (y := ℓ) (by omega)).le.trans (G.len_mono (Nat.le_add_right _ _))
  · exact (h.layered (cut G ℓ + j) (by omega)).mono le_rfl (Nat.mul_le_mul_right _ hK)
  · refine (h.size (cut G ℓ + j) (by omega) g hg).trans (Real.exp_le_exp.mpr ?_)
    have h1 : (1 : ℝ) ≤ G.len (cut G ℓ + j) := by exact_mod_cast G.len_pos _
    have h2 : 0 ≤ (G.len (cut G ℓ + j) : ℝ) * Real.log (G.len (cut G ℓ + j)) :=
      mul_nonneg (by linarith) (Real.log_nonneg h1)
    have h3 := mul_le_mul_of_nonneg_right hc h2
    linarith

end LengthSteps

open LengthSteps in
/-- **The Gibbs state by local updates.** The constants `K`, `k`, `c` of the resolution at the base length
determine a length `ℓ₀` and a rate `c₂ > 0`. Let `H' = β H` without its scalar term, let `G` be the scales of
the thermal list, and let `V_n = ampProd G H' n` be the amplitude with the first `n` corrections. Suppose
that at a base length `ℓ ≥ ℓ₀` the operator `V V†` with `V = V_{cut ℓ}` has an exact resolution with at most
`k` layers of diameter `K ℓ` and weak changes of size `e^{-c ℓ log ℓ}`. The corrections with lengths between
`ℓ` and `X₀` are applied by local updates, and the longer ones are dropped. If the two hypotheses on circuits
hold for all sublists of the framed lists, and if the total error is at most `e^{-2 E}` with
`E = log (2 L / ε)`, then the Gibbs state has an exact ensemble as in Eq. (23), with circuits of depth

`(256 (cut X₀ - cut ℓ) + k) * ((4 X₂ + 1)² * (2 d₁ + 2 d₂)) + frameDepth q K (512 + k) ℓ + 1`.

The first factor bounds the number of layers, `(4 X₂ + 1)²` is the number of colors, `2 d₁ + 2 d₂` is the
depth of one update, and one layer prepares the word of the branch. By `ExactEnsemble.preparable` and
`exp_budget_le` this bounds the minimum depth at accuracy `ε`. -/
theorem exists_gibbs_circuit (K k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q r₀ ℓ X₀ r X₁ Xd Xw X₂ T d₁ d₂ C₁ : ℕ} [NeZero L] [NeZero q] {J β ε ε₁ ε₂ c₁ : ℝ}
      (H : Interaction L q r₀ J) (hβ : 0 ≤ β) {G : Scales L r₀}, Facts C₁ c₁ G (scaled H hβ) →
      C₁ ≤ K → c ≤ c₁ → ℓ₀ ≤ ℓ → ℓ ≤ X₀ →
      8 * ((C₁ : ℝ) + 1) * Real.exp (-(c₁ / 2) * (X₀ * Real.log X₀)) ≤ 1 →
      BranchSum k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ))))
        (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ) →
      K * X₀ + K * (2 * 256 + k) * ℓ + r ≤ X₁ → X₁ + coneConst K (2 * 256 + k) * X₀ ≤ Xd → Xw ≤ X₂ →
      0 ≤ ε₁ →
      (∀ Gs : List (List (Gate (Site L) q)),
        IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) Gs → ∀ (w : Word (Site L) q)
          (l : List (Gate (Site L) q)),
          l.Sublist (framedGates ℓ (correctionList G (scaled H hβ) ℓ X₀ ++ Gs.map fun m => (ℓ, m))) →
            PhaseCircuits w X₁ Xd Xw X₂ T d₁ ε₁ l) →
      (∀ Gs : List (List (Gate (Site L) q)),
        IsBranch k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ)))) Gs → ∀ (w : Word (Site L) q)
          (l : List (Gate (Site L) q)),
          l.Sublist (framedGates ℓ (correctionList G (scaled H hβ) ℓ X₀ ++ Gs.map fun m => (ℓ, m))) →
            WorkSpace w Xd Xw T d₂ ε₂ l) →
      ((256 * (cut G X₀ - cut G ℓ) + k : ℕ) : ℝ) * ((L : ℝ) ^ 2 *
          (4 * ε₁ + 4 * ε₂ + 10 * lineError c₂ (K * X₀ + K * (2 * 256 + k) * ℓ) r ℓ)) +
        2 * (Real.exp ((L : ℝ) ^ 2 * Real.exp (-(c₁ / 2) * (X₀ * Real.log X₀))) - 1) ≤
          Real.exp (-2 * budget L ε) →
      ExactEnsemble ((256 * (cut G X₀ - cut G ℓ) + k) * ((4 * X₂ + 1) ^ 2 * (2 * d₁ + 2 * d₂)) +
        frameDepth q K (2 * 256 + k) ℓ + 1) (Real.exp (-2 * budget L ε)) (H.gibbs β) := by
  obtain ⟨ℓ₀, c₂, h1, h2, h3⟩ := exists_ensemble_circuit K (2 * 256) k hc
  refine ⟨ℓ₀, c₂, h1, h2, ?_⟩
  intro L q r₀ ℓ X₀ r X₁ Xd Xw X₂ T d₁ d₂ C₁ _ _ J β ε ε₁ ε₂ c₁ H hβ G hF hCK hcc hℓ hℓX hsmall hA hX₁ hXd
    hX hε₁ hphase hwork herr
  -- the density with the corrections up to the length `X₀`
  obtain ⟨S, Si, t, ht, hS, hSi, hexp⟩ := hF.exists_tail (hc.trans_le hcc) (cut_le G X₀)
    (h1.trans (hℓ.trans hℓX)) (fun h => (lt_len_cut G h).le) hsmall
  obtain ⟨t', ht', hexp'⟩ := exp_scaled H hβ
  have hamp : ampProd G (scaled H hβ) (cut G X₀) * (ampProd G (scaled H hβ) (cut G X₀))ᴴ =
      gprod ((correctionList G (scaled H hβ) ℓ X₀).map Prod.snd).flatten *
        (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ) *
        (gprod ((correctionList G (scaled H hβ) ℓ X₀).map Prod.snd).flatten)ᴴ := by
    rw [← gprod_correctionList_mul hℓX, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  set B := NormedSpace.exp (-((β : ℂ) • H.energy)) with hB
  have hB1 : B = S * (((t' * t : ℝ) : ℂ) • (
      gprod ((correctionList G (scaled H hβ) ℓ X₀).map Prod.snd).flatten *
      (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ) *
      (gprod ((correctionList G (scaled H hβ) ℓ X₀).map Prod.snd).flatten)ᴴ)) * Sᴴ := by
    rw [hexp', hexp, hamp, Complex.ofReal_mul, ← smul_smul, Matrix.mul_smul (M := S) (t' : ℂ),
      Matrix.smul_mul (t' : ℂ)]
  have hB0 : B ≠ 0 := fun h0 => by
    have h4 := (posSemidef_exp (isHermitian_smul_energy H β).neg).trace_pos
    rw [← hB, h0, trace_zero] at h4
    exact lt_irrefl _ h4
  have hn := hF.length_correctionList_le (ℓ := ℓ) (X₀ := X₀)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h5⟩ := hwork [] ⟨⟨Nat.zero_le _, by simp⟩, by simp⟩ 0 []
    (List.nil_sublist _) 0
  have h6 : 0 ≤ ε₂ := (vnorm_nonneg _).trans h5
  have h7 : 0 ≤ lineError c₂ (K * X₀ + K * (2 * 256 + k) * ℓ) r ℓ := by unfold lineError; positivity
  have hens := h3 (δ := Real.exp (-2 * budget L ε)) hℓ hℓX (hF.preparationList hCK hcc)
    (fun p hp => correctionList_len_le hp) hA hS hSi (mul_pos ht' ht) hB1 hB0 hX₁ hXd hX hε₁ hphase hwork ?_
  · obtain ⟨n, p, φ, U, e1, e2, e3, e4, e5, e6⟩ := hens
    refine ⟨n, p, φ, U, e1, e2, fun z => ((depthOn_univ.mpr (e3 z)).mono_depth ?_).hasDepth, e4, e5, e6⟩
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn k)) _) 1
  · refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) _) herr
    exact_mod_cast Nat.add_le_add_right hn k

open LengthSteps in
/-- **The Gibbs state by local updates with exact synthesis.** Without borrowed sites and with exact synthesis
of the phases on squares of side `2 Xd + 1`, both hypotheses on circuits of `exists_gibbs_circuit` hold. The
depth is then exponential in the square of `Xd`. This is of use only for small budgets, and it shows that the
two hypotheses can be satisfied together. -/
theorem exists_gibbs_circuit_of_synthesis (K k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q r₀ ℓ X₀ r Xd C₁ : ℕ} [NeZero L] [NeZero q] {J β ε c₁ : ℝ}
      (H : Interaction L q r₀ J) (hβ : 0 ≤ β) {G : Scales L r₀}, Facts C₁ c₁ G (scaled H hβ) →
      C₁ ≤ K → c ≤ c₁ → ℓ₀ ≤ ℓ → ℓ ≤ X₀ →
      8 * ((C₁ : ℝ) + 1) * Real.exp (-(c₁ / 2) * (X₀ * Real.log X₀)) ≤ 1 →
      BranchSum k (K * ℓ) (Real.exp (-(c * (ℓ * Real.log ℓ))))
        (ampProd G (scaled H hβ) (cut G ℓ) * (ampProd G (scaled H hβ) (cut G ℓ))ᴴ) →
      K * X₀ + K * (2 * 256 + k) * ℓ + r + coneConst K (2 * 256 + k) * X₀ ≤ Xd → 2 * Xd + 1 ≤ L →
      ((256 * (cut G X₀ - cut G ℓ) + k : ℕ) : ℝ) * ((L : ℝ) ^ 2 *
          (10 * lineError c₂ (K * X₀ + K * (2 * 256 + k) * ℓ) r ℓ)) +
        2 * (Real.exp ((L : ℝ) ^ 2 * Real.exp (-(c₁ / 2) * (X₀ * Real.log X₀))) - 1) ≤
          Real.exp (-2 * budget L ε) →
      ExactEnsemble ((256 * (cut G X₀ - cut G ℓ) + k) *
          ((4 * (2 * Xd) + 1) ^ 2 * (2 * (144 * q ^ 2) ^ (2 * Xd + 1) ^ 2)) +
        frameDepth q K (2 * 256 + k) ℓ + 1) (Real.exp (-2 * budget L ε)) (H.gibbs β) := by
  obtain ⟨ℓ₁, c₂, h1, h2, h3⟩ := exists_gibbs_circuit K k hc
  obtain ⟨ℓ₂, _, -, -, h4⟩ := exists_line_projection_framed K (2 * 256 + k) hc
  refine ⟨max ℓ₁ ℓ₂, c₂, h1.trans (le_max_left _ _), h2, ?_⟩
  intro L q r₀ ℓ X₀ r Xd C₁ _ _ J β ε c₁ H hβ G hF hCK hcc hℓ hℓX hsmall hA hXd hL herr
  have h5 := h3 (T := 0) (d₁ := (144 * q ^ 2) ^ (2 * Xd + 1) ^ 2) (d₂ := 0) (ε₁ := 0) (ε₂ := 0) (Xw := 2 * Xd)
    (X₁ := K * X₀ + K * (2 * 256 + k) * ℓ + r) (Xd := Xd) (X₂ := 2 * Xd) (ε := ε) H hβ hF hCK hcc
    ((le_max_left _ _).trans hℓ) hℓX hsmall hA le_rfl hXd le_rfl le_rfl (fun Gs hGs w l hl => ?_)
    (fun _ _ w l _ => workSpace_zero w l _ _) (by simpa using herr)
  · simpa using h5
  · have hLs := (hF.preparationList (ℓ := ℓ) (X₀ := X₀) hCK hcc).append_branch hGs
    refine phaseCircuits_of_synthesis (fun x => ?_) hL le_rfl
    refine ((h4 ((le_max_right _ _).trans hℓ) hLs hl w _).2 X₀ hℓX fun p hp => ?_).mono ?_
    · rcases List.mem_append.mp hp with hp | hp
      · exact correctionList_len_le hp
      · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
        exact hℓX
    · rw [nbhd_nbhd]
      exact nbhd_mono Subset.rfl hXd

end GibbsDepth
