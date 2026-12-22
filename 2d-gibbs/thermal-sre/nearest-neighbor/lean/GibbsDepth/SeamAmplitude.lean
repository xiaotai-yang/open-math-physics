import GibbsDepth.RegularAmplitude

/-!
# Amplitudes with seams, Section 12.2

A replaced amplitude is built in two stages. First the terms outside a curve are restored as in a given
amplitude, the *base*. The interior of the curve consists of large pieces with exact Gibbs roots. Then the
terms across the *seams*, that is, across the curve and between the pieces, are restored with the steps of the
flow (87). This file shows that the result is again an amplitude of two local gate rules, so that the exact
cut identities of `RegularAmplitude.lean` apply, and that it is regular if the base is.

**The full schedule.** `Schedule.Seams` adds to a schedule `σ₀` the root atoms `extra` and the anchors `seams`
with regions `Ω a`. A new atom can use the index of an atom of `σ₀`, which is then deleted from the base. In
the applications the index of a term is its support, so a term that crosses the curve has the same index in
the base and at the seam.
* `Seams.full`: the full schedule. `Seams.base k` and `Seams.patch k` are the operators of the base and the
  patchwork of the seams for the operators `k`. In this patchwork all other atoms are root atoms.
* `Seams.glue`, `Seams.left`, `Seams.right`: the rules of the base on the anchors of `σ₀`, and the steps of
  the flow at the seams.

**The amplitude.** The nonzero atoms of the base lie in `X₀`, and those of `extra` in a disjoint set `X₁`, see
`Seams.Fits`.
* `Seams.amp_eq`: `L = U† (L₀ ⊗ S) V` with the products `U`, `V` of the steps at the seams.
* `Seams.amp_regular`: if `L₀ = Z₀ e^{-K₀/2} E₀`, then `L = Z e^{-K/2} E`, where `K` is the sum of all atoms,
  `Z = (U† Z₀ U) Z_P` and `E = E_P (V⁻¹ E₀ V)`. `Patchwork.full_regular` is the case of a base with restricted
  evolutions on the left and any rule on the right, and `Patchwork.full_regular_piece` is for tensor factors.
* `Patchwork.norm_seam_errors_le`, `norm_full_errors_le`: bounds for the errors after a similarity.

All operators `k` are allowed, so the results hold after deletions, with `k.cut C` or `k.keep A` in place of
`k`, see `Seams.base_cut`.

**Cuts through both parts.**
* `Seams.exact_cut`: Eq. (251). `Seams.ratio_right`: the ratio is `V'⁻¹ G₀ V`, where `G₀` is the ratio of the
  base. `Seams.ratio_right_costLE`: its cost.
* `Seams.zone_glue`: the zone in terms of the layouts of the two parts. `Seams.coneLE_glue`: the radii of
  cones add up.
* `GateRule.exact_cuts_of_ne`: several cuts and pieces, with conditions on nonzero atoms only.

**Equal data near a cut.**
* `GateRule.SameIn`: two rules agree in a set `W`. Then ratios and pieces in `W` agree, by `SameIn.ratio_eq`
  and `SameIn.amp_keep_eq`. `Seams.SameIn` is for two choices of new atoms over the same base.
* `Seams.ratio_eq_base`, `Seams.amp_keep_eq_base`: cuts and pieces away from the seams are those of the
  original amplitude. `Seams.exact_cut_replaced`: a replacement in one region changes the inner factor in
  Eq. (251) only. `Seams.replaced_amp_eq`: for several regions the replaced amplitude is
  `(∏ U_v)† (∏ L'_j) ∏ G_v` with the matrices `U_v` and `G_v` of the original amplitude.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open Schedule

/-! ### Technical lemmas -/

namespace SeamAmplitude

/-- Relative changes multiply after the similarity by `X`. The change `N` of the second factor is measured
after the similarity by `B` and `X`. -/
theorem conj_mul_conj_sub_one_le {n : Type*} [Fintype n] [DecidableEq n] (p : MatNorm n)
    {X Xi B Bi M N : Matrix n n ℂ} (hX : X * Xi = 1) (hB : B * Bi = 1) {e₁ e₂ : ℝ}
    (h₁ : p (Xi * (M - 1) * X) ≤ e₁) (h₂ : p (Xi * Bi * (N - 1) * (B * X)) ≤ e₂) :
    p (Xi * (M * (Bi * N * B) - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 ∧
      p (Xi * (Bi * N * B * M - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 := by
  have hX' : Xi * X = 1 := mul_eq_one_comm.mp hX
  have hB' : Bi * B = 1 := mul_eq_one_comm.mp hB
  have e : ∀ Q : Matrix n n ℂ, Xi * (Q - 1) * X = Xi * Q * X - 1 := fun Q => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX']
  have e' : Xi * Bi * (N - 1) * (B * X) = Xi * (Bi * N * B) * X - 1 := by
    rw [← e]
    calc Xi * Bi * (N - 1) * (B * X) = Xi * (Bi * N * B - Bi * B) * X := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hB']
  -- the product of two relative changes
  have key : ∀ {Q R : Matrix n n ℂ} {a b : ℝ}, p (Xi * (Q - 1) * X) ≤ a → p (Xi * (R - 1) * X) ≤ b →
      p (Xi * (Q * R - 1) * X) ≤ (1 + a) * (1 + b) - 1 := fun {Q R a b} ha hb => by
    have h0 := (p.nonneg _).trans ha
    have h1 : Xi * (Q * R - 1) * X = (Xi * (Q - 1) * X) * (Xi * (R - 1) * X) +
        (Xi * (Q - 1) * X) + (Xi * (R - 1) * X) := by
      have h2 : Xi * (Q * R) * X = (Xi * Q * X) * (Xi * R * X) := by
        calc Xi * (Q * R) * X = Xi * Q * 1 * R * X := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hX]; simp only [Matrix.mul_assoc]
      rw [e, e, e, h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [h1]
    calc _ ≤ p (Xi * (Q - 1) * X) * p (Xi * (R - 1) * X) + p (Xi * (Q - 1) * X) +
          p (Xi * (R - 1) * X) := (p.add_le _ _).trans (add_le_add ((p.add_le _ _).trans
            (add_le_add (p.mul_le _ _) le_rfl)) le_rfl)
      _ ≤ a * b + a + b := add_le_add (add_le_add (mul_le_mul ha hb (p.nonneg _) h0) ha) hb
      _ = _ := by ring
  rw [e', ← e] at h₂
  exact ⟨key h₁ h₂, (key h₂ h₁).trans_eq (by ring)⟩

section Lists
variable {V ι : Type*} [DecidableEq V] {S S' : ι → Finset V} {l : List ι}

theorem suppUnion_congr (h : ∀ i ∈ l, S i = S' i) : suppUnion S l = suppUnion S' l := by
  rw [suppUnion, suppUnion, List.map_congr_left h]

/-- Unmarked positions whose sets miss `Z` are not reached from `Z`. -/
theorem reached_eq_nil_of_disjoint {D : ι → Prop} [DecidablePred D] {Z : Finset V}
    (h : ∀ i ∈ l, ¬ D i ∧ Disjoint (S i) Z) : reached S D l Z = [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    rw [reached_cons_of_neg (by tauto), ih fun j hj => h j (List.mem_cons_of_mem i hj)]

end Lists

end SeamAmplitude

open SeamAmplitude

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι)

/-! ### Supports of the errors of a regular amplitude -/

/-- The patchwork in which all regions are the whole set. Its steps use the exact evolutions. -/
def exactPatch : Patchwork V q ι := ⟨P.toSchedule, P.k, fun _ => univ, fun _ _ => subset_univ _⟩

theorem exactPatch_steps : P.exactPatch.steps = P.exSteps :=
  List.map_congr_left fun a _ => Prod.ext (by
    change ∑ c ∈ P.before a with P.S c ⊆ univ, P.k c = ∑ c ∈ P.before a, P.k c
    rw [filter_true_of_mem fun c _ => subset_univ _]) rfl

theorem exactPatch_factors : P.exactPatch.Uamp = P.Uex ∧ P.exactPatch.Vamp = P.Vex ∧
    P.exactPatch.Vinv = P.VexInv := by
  rw [Uamp, Vamp, Vinv, exactPatch_steps]; exact ⟨rfl, rfl, rfl⟩

variable {P} {X : Finset V} (h : ∀ c ∈ P.atoms, P.k c ≠ 0 → P.S c ⊆ X)
include h

theorem supportedOn_factors :
    SupportedOn X P.Uamp ∧ SupportedOn X P.Vamp ∧ SupportedOn X P.Vinv := by
  have h1 : SupportedOn X P.Vamp := by
    rw [Vamp_eq_rule]; exact GateRule.supportedOn_prod h
  refine ⟨?_, h1, h1.of_mul_eq_one P.Vamp_mul_Vinv⟩
  rw [Uamp_eq_rule]; exact GateRule.supportedOn_prod h

theorem supportedOn_exact :
    SupportedOn X P.Uex ∧ SupportedOn X P.Vex ∧ SupportedOn X P.VexInv := by
  obtain ⟨e1, e2, e3⟩ := P.exactPatch_factors
  have h1 := supportedOn_factors (P := P.exactPatch) h
  rwa [e1, e2, e3] at h1

/-- **The errors of a tensor factor.** If all nonzero atoms lie in `X`, the errors `Z`, `E` and `E⁻¹` of
Eq. (249) are supported on `X` as well. -/
theorem supportedOn_errors : SupportedOn X P.Z ∧ SupportedOn X P.E ∧ SupportedOn X P.Einv := by
  obtain ⟨h1, h2, h3⟩ := supportedOn_factors h
  obtain ⟨h4, h5, h6⟩ := supportedOn_exact h
  exact ⟨h1.conjTranspose.mul h4, h6.mul h2, h3.mul h5⟩

/-- The same for the right error of a modified right rule. -/
theorem supportedOn_errorOf (R : GateRule P.toSchedule q) :
    SupportedOn X (P.errorOf (R.gate P.k)) ∧ SupportedOn X (P.errorOfInv (R.gate P.k)) := by
  obtain ⟨-, h5, h6⟩ := supportedOn_exact h
  have h1 : SupportedOn X (R.prod P.k) := GateRule.supportedOn_prod h
  exact ⟨h6.mul h1, (h1.of_mul_eq_one (R.prod_mul_prodInv P.k)).mul h5⟩

end Patchwork

/-! ### Restoring seams over a regular amplitude -/

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι)

/-- The left error after the steps of `P`, if the root of `P` is not `e^{-K₀/2}` but `Z₀ e^{-K₀/2} E₀`. -/
def seamZ (Z₀ : Op V q) : Op V q := P.Uampᴴ * Z₀ * P.Uamp * P.Z

/-- The right error after the steps of `P`, if the root of `P` is not `e^{-K₀/2}` but `Z₀ e^{-K₀/2} E₀`. -/
def seamE (E₀ : Op V q) : Op V q := P.E * (P.Vinv * E₀ * P.Vamp)

/-- The inverse of the right error, for the inverse `E₀i` of `E₀`. -/
def seamEinv (E₀i : Op V q) : Op V q := P.Vinv * E₀i * P.Vamp * P.Einv

/-- **Regularity is inherited by the steps of `P`.** If the root `e^{-K₀/2}` is replaced by the regular
amplitude `Z₀ e^{-K₀/2} E₀`, the steps give the regular amplitude `Z e^{-K/2} E` with `Z = (U† Z₀ U) Z_P` and
`E = E_P (V⁻¹ E₀ V)`. -/
theorem seam_exact (Z₀ E₀ : Op V q) : P.Uampᴴ * (Z₀ * gibbsRoot P.K₀ * E₀) * P.Vamp =
    P.seamZ Z₀ * gibbsRoot P.K * P.seamE E₀ := by
  have hU : P.Uamp * P.Uampᴴ = 1 := P.Uamp_mem_unitary.2
  have h1 : P.Z * gibbsRoot P.K * P.E = P.Uampᴴ * gibbsRoot P.K₀ * P.Vamp := P.amp_eq.symm
  calc P.Uampᴴ * (Z₀ * gibbsRoot P.K₀ * E₀) * P.Vamp
      = P.Uampᴴ * Z₀ * (P.Uamp * P.Uampᴴ) * gibbsRoot P.K₀ * (P.Vamp * P.Vinv) * E₀ * P.Vamp := by
        rw [hU, Vamp_mul_Vinv, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P.Uampᴴ * Z₀ * P.Uamp * (P.Uampᴴ * gibbsRoot P.K₀ * P.Vamp) * (P.Vinv * E₀ * P.Vamp) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h1, seamZ, seamE]; simp only [Matrix.mul_assoc]

variable {P} {Z₀ E₀ E₀i : Op V q}

theorem seamZ_mem_unitary (h : Z₀ ∈ unitary (Op V q)) : P.seamZ Z₀ ∈ unitary (Op V q) :=
  mul_mem (mul_mem (mul_mem (Unitary.star_mem P.Uamp_mem_unitary) h) P.Uamp_mem_unitary) P.Z_mem_unitary

theorem seamE_mul_seamEinv (h : E₀ * E₀i = 1) : P.seamE E₀ * P.seamEinv E₀i = 1 := by
  calc P.seamE E₀ * P.seamEinv E₀i
      = P.E * (P.Vinv * (E₀ * (P.Vamp * P.Vinv) * E₀i) * P.Vamp) * P.Einv := by
        rw [seamE, seamEinv]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Vamp_mul_Vinv, Matrix.mul_one, h, Matrix.mul_one, Vinv_mul_Vamp, Matrix.mul_one,
        E_mul_Einv]

theorem seamZ_conjTranspose : (P.seamZ Z₀)ᴴ = P.Zᴴ * (P.Uampᴴ * Z₀ᴴ * P.Uamp) := by
  rw [seamZ, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem seamE_conjTranspose : (P.seamE E₀)ᴴ = P.Vampᴴ * E₀ᴴ * P.Vinvᴴ * P.Eᴴ := by
  rw [seamE, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem seamEinv_conjTranspose : (P.seamEinv E₀i)ᴴ = P.Einvᴴ * (P.Vampᴴ * E₀iᴴ * P.Vinvᴴ) := by
  rw [seamEinv, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- If all nonzero atoms and the errors of the root lie in `X`, the errors after the steps lie in `X`. -/
theorem supportedOn_seam {X : Finset V} (h : ∀ c ∈ P.atoms, P.k c ≠ 0 → P.S c ⊆ X)
    (hZ : SupportedOn X Z₀) (hE : SupportedOn X E₀) (hEi : SupportedOn X E₀i) :
    SupportedOn X (P.seamZ Z₀) ∧ SupportedOn X (P.seamE E₀) ∧ SupportedOn X (P.seamEinv E₀i) := by
  obtain ⟨h1, h2, h3⟩ := supportedOn_factors h
  obtain ⟨h4, h5, h6⟩ := supportedOn_errors h
  exact ⟨((h1.conjTranspose.mul hZ).mul h1).mul h4, h5.mul ((h3.mul hE).mul h2),
    ((h3.mul hEi).mul h2).mul h6⟩

/-! #### Bounds -/

section Bounds
variable (p : MatNorm (Word V q)) {X Xi : Op V q} (hX : X * Xi = 1) {e₁ e₂ : ℝ}
include hX

/-- **The right error** after the similarity by `X`. The error `E₀` of the root is measured after the
similarity by the steps of `P` and by `X`. -/
theorem seamE_sub_one_le (h₁ : p (Xi * (P.E - 1) * X) ≤ e₁)
    (h₂ : p (Xi * P.Vinv * (E₀ - 1) * (P.Vamp * X)) ≤ e₂) :
    p (Xi * (P.seamE E₀ - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 :=
  (conj_mul_conj_sub_one_le p hX P.Vamp_mul_Vinv h₁ h₂).1

theorem seamEinv_sub_one_le (h₁ : p (Xi * (P.Einv - 1) * X) ≤ e₁)
    (h₂ : p (Xi * P.Vinv * (E₀i - 1) * (P.Vamp * X)) ≤ e₂) :
    p (Xi * (P.seamEinv E₀i - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 :=
  (conj_mul_conj_sub_one_le p hX P.Vamp_mul_Vinv h₁ h₂).2

/-- The adjoint of the right error. Here the similarity is by the adjoints of the inverse steps. -/
theorem seamE_adjoint_sub_one_le (h₁ : p (Xi * (P.Eᴴ - 1) * X) ≤ e₁)
    (h₂ : p (Xi * P.Vampᴴ * (E₀ᴴ - 1) * (P.Vinvᴴ * X)) ≤ e₂) :
    p (Xi * ((P.seamE E₀)ᴴ - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 := by
  have hB : P.Vinvᴴ * P.Vampᴴ = 1 := by rw [← conjTranspose_mul, Vamp_mul_Vinv, conjTranspose_one]
  rw [seamE_conjTranspose]
  exact (conj_mul_conj_sub_one_le p hX hB h₁ h₂).2

theorem seamEinv_adjoint_sub_one_le (h₁ : p (Xi * (P.Einvᴴ - 1) * X) ≤ e₁)
    (h₂ : p (Xi * P.Vampᴴ * (E₀iᴴ - 1) * (P.Vinvᴴ * X)) ≤ e₂) :
    p (Xi * ((P.seamEinv E₀i)ᴴ - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 := by
  have hB : P.Vinvᴴ * P.Vampᴴ = 1 := by rw [← conjTranspose_mul, Vamp_mul_Vinv, conjTranspose_one]
  rw [seamEinv_conjTranspose]
  exact (conj_mul_conj_sub_one_le p hX hB h₁ h₂).1

/-- **The left error** after the similarity by `X`. Here the similarity is by the unitary steps. -/
theorem seamZ_sub_one_le (h₁ : p (Xi * (P.Z - 1) * X) ≤ e₁)
    (h₂ : p (Xi * P.Uampᴴ * (Z₀ - 1) * (P.Uamp * X)) ≤ e₂) :
    p (Xi * (P.seamZ Z₀ - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 :=
  (conj_mul_conj_sub_one_le p hX P.Uamp_mem_unitary.2 h₁ h₂).2

theorem seamZ_adjoint_sub_one_le (h₁ : p (Xi * (P.Zᴴ - 1) * X) ≤ e₁)
    (h₂ : p (Xi * P.Uampᴴ * (Z₀ᴴ - 1) * (P.Uamp * X)) ≤ e₂) :
    p (Xi * ((P.seamZ Z₀)ᴴ - 1) * X) ≤ (1 + e₁) * (1 + e₂) - 1 := by
  rw [seamZ_conjTranspose]
  exact (conj_mul_conj_sub_one_le p hX P.Uamp_mem_unitary.2 h₁ h₂).1

end Bounds

/-! #### Bounds for lists of gates -/

variable (P)

/-- The right steps as a list of gates. -/
def rightGates : List (Gate V q) := P.order.map (P.gate rapid_F)

/-- The adjoints of the inverse right steps as a list of gates. They have the supports and the costs of the
right steps. -/
def rightGatesAdj : List (Gate V q) := P.order.map fun a => (P.gate rapid_F a).adj.symm

/-- The unitary left steps as a list of gates. -/
def leftGates : List (Gate V q) := P.order.map (P.gate rapid_A)

theorem gprod_rightGates : gprod P.rightGates = P.Vamp ∧ ginv P.rightGates = P.Vinv :=
  ⟨P.Vamp_eq.symm, P.Vinv_eq.symm⟩

theorem gprod_leftGates : gprod P.leftGates = P.Uamp ∧ ginv P.leftGates = P.Uampᴴ :=
  ⟨P.Uamp_eq.symm, P.Uamp_conjTranspose.symm⟩

theorem gprod_rightGatesAdj : gprod P.rightGatesAdj = P.Vinvᴴ ∧ ginv P.rightGatesAdj = P.Vampᴴ := by
  have e : P.rightGatesAdj = P.rightGates.map fun g => g.adj.symm := by
    rw [rightGatesAdj, rightGates, List.map_map]; rfl
  rw [e, ← P.gprod_rightGates.1, ← P.gprod_rightGates.2]
  exact ⟨by rw [conjTranspose_ginv, ← gprod_map_symm], by rw [conjTranspose_gprod, ← ginv_map_symm]⟩

/-- All three lists have the regions of `P` as supports, and the costs `flowConst * ‖k a‖`. -/
theorem seamGates_costLE {a : ι} (ha : a ∈ P.order) :
    ((P.gate rapid_F a).supp = P.Ω a ∧ (P.gate rapid_F a).CostLE (flowConst * ‖P.k a‖)) ∧
      ((P.gate rapid_F a).adj.symm.supp = P.Ω a ∧
        (P.gate rapid_F a).adj.symm.CostLE (flowConst * ‖P.k a‖)) ∧
      ((P.gate rapid_A a).supp = P.Ω a ∧ (P.gate rapid_A a).CostLE (flowConst * ‖P.k a‖)) :=
  ⟨⟨P.gate_supp rapid_F ha, P.gate_costLE rapid_F a⟩,
    ⟨P.gate_supp rapid_F ha, (P.gate_costLE rapid_F a).adj.symm⟩,
    ⟨P.gate_supp rapid_A ha, P.gate_costLE rapid_A a⟩⟩

/-- **The right steps are the most expensive list.** Let `c` be a cost of gates that does not change under
adjoints and inverses together and that vanishes for unitary gates, for instance the least logarithmic cost.
For every set `W` the gates in the cone of `W` in one of the three lists, followed by `m`, cost at most as
much as those in the right steps, followed by `m`. So a condition on such costs has to be checked for the
right steps only. -/
theorem sum_hit_seamGates_le {c : Gate V q → ℝ} (h0 : ∀ g, 0 ≤ c g) (hadj : ∀ g, c g.adj.symm = c g)
    (hU : ∀ g : Gate V q, g.IsUnitary → c g = 0) (m : List (Gate V q)) (W : Finset V) :
    ∀ s ∈ [P.rightGates, P.rightGatesAdj, P.leftGates],
      ((hit (s ++ m) W).map c).sum ≤ ((hit (P.rightGates ++ m) W).map c).sum := by
  -- the three lists have the same supports
  have key : ∀ G : ι → Gate V q, (∀ a, (G a).supp = P.Ω a ∪ P.S a) →
      (∀ a, c (G a) ≤ c (P.gate rapid_F a)) →
      ((hit (P.order.map G ++ m) W).map c).sum ≤ ((hit (P.rightGates ++ m) W).map c).sum :=
    fun G hG hc => by
      have e1 : (fun a => (G a).supp) = fun a => (P.gate rapid_F a).supp := funext hG
      rw [rightGates, hit_append, hit_append, cone_map, cone_map, hit_map, hit_map, e1, List.map_append,
        List.map_append, List.sum_append, List.sum_append, List.map_map, List.map_map]
      exact add_le_add (List.sum_le_sum fun a _ => hc a) le_rfl
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact le_rfl
  · exact key _ (fun _ => rfl) fun a => (hadj _).le
  · exact key _ (fun _ => rfl) fun a => (hU _ (P.gate_isUnitary a)).trans_le (h0 _)

variable {P}

/-- **The errors after the similarity by a product of gates.** Let `e₁` bound the errors of the steps of `P`
after the similarity by the list `m`, and let `e₂` bound the errors of the root after the similarity by the
steps of `P`, followed by `m`. Then all errors are at most `(1 + e₁) (1 + e₂) - 1`. For the adjoints the steps
are replaced by the adjoints of their inverses, and for the left error by the unitary steps. -/
theorem norm_seam_errors_le {m : List (Gate V q)} {e₁ e₂ : ℝ}
    (h₁ : ∀ Y ∈ [P.E, P.Einv, P.Eᴴ, P.Einvᴴ, P.Z, P.Zᴴ], ‖ginv m * (Y - 1) * gprod m‖ ≤ e₁)
    (hE : ∀ Y ∈ [E₀, E₀i],
      ‖ginv (P.rightGates ++ m) * (Y - 1) * gprod (P.rightGates ++ m)‖ ≤ e₂)
    (hE' : ∀ Y ∈ [E₀ᴴ, E₀iᴴ],
      ‖ginv (P.rightGatesAdj ++ m) * (Y - 1) * gprod (P.rightGatesAdj ++ m)‖ ≤ e₂)
    (hZ : ∀ Y ∈ [Z₀, Z₀ᴴ],
      ‖ginv (P.leftGates ++ m) * (Y - 1) * gprod (P.leftGates ++ m)‖ ≤ e₂) :
    ∀ Y ∈ [P.seamE E₀, P.seamEinv E₀i, (P.seamE E₀)ᴴ, (P.seamEinv E₀i)ᴴ, P.seamZ Z₀, (P.seamZ Z₀)ᴴ],
      ‖ginv m * (Y - 1) * gprod m‖ ≤ (1 + e₁) * (1 + e₂) - 1 := by
  have hX := gprod_mul_ginv m
  simp only [gprod_append, ginv_append, P.gprod_rightGates.1, P.gprod_rightGates.2,
    P.gprod_rightGatesAdj.1, P.gprod_rightGatesAdj.2, P.gprod_leftGates.1, P.gprod_leftGates.2,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h₁ hE hE' hZ ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
  exact ⟨seamE_sub_one_le (MatNorm.op _) hX a1 hE.1, seamEinv_sub_one_le (MatNorm.op _) hX a2 hE.2,
    seamE_adjoint_sub_one_le (MatNorm.op _) hX a3 hE'.1,
    seamEinv_adjoint_sub_one_le (MatNorm.op _) hX a4 hE'.2,
    seamZ_sub_one_le (MatNorm.op _) hX a5 hZ.1, seamZ_adjoint_sub_one_le (MatNorm.op _) hX a6 hZ.2⟩

end Patchwork

/-! ### New atoms for a schedule -/

/-- **New atoms for a schedule** `σ₀`. The atoms in `extra` are further root atoms. The atoms in the list
`seams` are restored after all anchors of `σ₀`, and `Ω a` is the region of the restoration of `a`. A new atom
can use the index of an atom of `σ₀`. Then it takes the place of the old atom, which is deleted. This occurs
for terms that cross a curve: they are deleted in the base amplitude and restored at the seam. -/
structure Schedule.Seams {V ι : Type*} (σ₀ : Schedule V ι) where
  extra : Finset ι
  seams : List ι
  nodup : seams.Nodup
  notMem_extra : ∀ a ∈ seams, a ∉ extra
  Ω : ι → Finset V
  subset : ∀ a ∈ seams, σ₀.S a ⊆ Ω a

namespace Schedule.Seams

variable {V ι : Type*} [DecidableEq ι] {σ₀ : Schedule V ι} (T : σ₀.Seams)

/-- The index `a` is not used for a new atom. -/
def Old (a : ι) : Prop := a ∉ T.extra ∧ a ∉ T.seams

instance : DecidablePred T.Old := fun a => by unfold Old; infer_instance

/-- **The full schedule**: the root atoms of `σ₀` and `extra` are present from the beginning. The anchors of
`σ₀` are restored first, and then the seams. -/
def full : Schedule V ι where
  S := σ₀.S
  root := σ₀.root.filter T.Old ∪ T.extra
  order := (σ₀.order.filter fun a => T.Old a) ++ T.seams
  nodup := List.nodup_append.mpr ⟨σ₀.nodup.filter _, T.nodup, fun a ha b hb e =>
    (show T.Old a by simpa using (List.mem_filter.mp ha).2).2 (e ▸ hb)⟩
  notMem_root a ha h := by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      have h2 : T.Old a := by simpa using h2
      rcases mem_union.mp h with h | h
      exacts [σ₀.notMem_root a h1 (mem_filter.mp h).1, h2.1 h]
    · rcases mem_union.mp h with h | h
      exacts [(mem_filter.mp h).2.2 ha, T.notMem_extra a ha h]

/-- The schedule of the seams alone. All atoms of `σ₀` and the atoms in `extra` are root atoms. -/
def top : Schedule V ι where
  S := σ₀.S
  root := σ₀.atoms.filter T.Old ∪ T.extra
  order := T.seams
  nodup := T.nodup
  notMem_root a ha h := by
    rcases mem_union.mp h with h | h
    exacts [(mem_filter.mp h).2.2 ha, T.notMem_extra a ha h]

variable {T} {a : ι}

theorem mem_full_order : a ∈ T.full.order ↔ a ∈ σ₀.order ∧ T.Old a ∨ a ∈ T.seams := by
  change a ∈ (σ₀.order.filter fun a => T.Old a) ++ T.seams ↔ _
  rw [List.mem_append, List.mem_filter, decide_eq_true_eq]

/-- An anchor of the full schedule that is no seam is an old anchor of `σ₀`. -/
theorem mem_order_of_notMem (ha : a ∈ T.full.order) (h : a ∉ T.seams) : a ∈ σ₀.order ∧ T.Old a :=
  (mem_full_order.mp ha).resolve_right h

theorem mem_full_of_mem_seams (h : a ∈ T.seams) : a ∈ T.full.order := mem_full_order.mpr (Or.inr h)

theorem mem_full_atoms : a ∈ T.full.atoms ↔ a ∈ σ₀.atoms ∧ T.Old a ∨ a ∈ T.extra ∨ a ∈ T.seams := by
  rw [mem_atoms, mem_full_order, mem_atoms]
  change a ∈ σ₀.root.filter T.Old ∪ T.extra ∨ _ ↔ _
  rw [mem_union, mem_filter]
  tauto

variable (T)

/-- The full schedule and the schedule of the seams have the same atoms. -/
theorem atoms_full : T.full.atoms = T.top.atoms := by
  ext a
  rw [mem_full_atoms, mem_atoms (σ := T.top)]
  change _ ↔ a ∈ σ₀.atoms.filter T.Old ∪ T.extra ∨ a ∈ T.seams
  rw [mem_union, mem_filter, or_assoc]

/-- All atoms of `σ₀` are present when a seam is restored. -/
theorem before_full (ha : a ∈ T.seams) : T.full.before a = T.top.before a := by
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem ha
  rw [before_eq (σ := T.top) (show T.top.order = _ from e),
    before_eq (σ := T.full) (l₁ := (σ₀.order.filter fun a => T.Old a) ++ l₁) (l₂ := l₂)
      (by change _ ++ T.seams = _; rw [e, List.append_assoc])]
  ext c
  change c ∈ σ₀.root.filter T.Old ∪ T.extra ∪ _ ↔ c ∈ σ₀.atoms.filter T.Old ∪ T.extra ∪ _
  simp only [mem_union, mem_filter, List.mem_toFinset, List.mem_append, List.mem_filter, mem_atoms,
    decide_eq_true_eq]
  tauto

/-! #### Operators -/

section Operators
variable {q : ℕ}

/-- The operators of the atoms of `σ₀`. The indices of the new atoms get the operator zero. -/
def base (k : T.full.Ops q) : σ₀.Ops q := (⟨k.toFun, k.herm, k.supp⟩ : σ₀.Ops q).keep T.Old

/-- The same operators for the schedule of the seams. -/
def upper (k : T.full.Ops q) : T.top.Ops q := ⟨k.toFun, k.herm, k.supp⟩

variable {T} {k : T.full.Ops q}

theorem base_of_old (h : T.Old a) : T.base k a = k a := if_pos h

theorem base_of_new (h : ¬ T.Old a) : T.base k a = 0 := if_neg h

theorem base_keep (A : ι → Prop) [DecidablePred A] : T.base (k.keep A) = (T.base k).keep A := by
  rw [base, base, Ops.keep_keep]
  ext1 a
  change (if T.Old a then (if A a then k a else 0) else 0) = if T.Old a ∧ A a then k a else 0
  by_cases h1 : T.Old a <;> by_cases h2 : A a <;> simp [h1, h2]

/-- A cut of the full schedule is a cut of `σ₀` and of the seams. -/
theorem base_cut (C : Finset ι) : T.base (k.cut C) = (T.base k).cut C := base_keep _

theorem upper_keep (A : ι → Prop) [DecidablePred A] : T.upper (k.keep A) = (T.upper k).keep A := rfl

theorem upper_cut (C : Finset ι) : T.upper (k.cut C) = (T.upper k).cut C := rfl

variable (T) (k)

/-- The Hamiltonian of the further root atoms. -/
def extraHam : Op V q := ∑ a ∈ T.extra, k a

theorem extraHam_isHermitian : (T.extraHam k).IsHermitian := k.sum_isHermitian _

theorem disjoint_filter_extra (s : Finset ι) : Disjoint (s.filter T.Old) T.extra :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2.1 h2

theorem K₀_full : k.K₀ = (T.base k).K₀ + T.extraHam k := by
  rw [Ops.K₀, Ops.K₀, extraHam]
  change ∑ a ∈ σ₀.root.filter T.Old ∪ T.extra, k a = (∑ a ∈ σ₀.root, if T.Old a then k a else 0) + _
  rw [sum_union (T.disjoint_filter_extra _), sum_filter]

/-- The root Hamiltonian for the seams consists of all atoms of `σ₀` and of the further root atoms. -/
theorem K₀_upper : (T.upper k).K₀ = (T.base k).K + T.extraHam k := by
  rw [Ops.K₀, Ops.K, extraHam]
  change ∑ a ∈ σ₀.atoms.filter T.Old ∪ T.extra, k a = (∑ a ∈ σ₀.atoms, if T.Old a then k a else 0) + _
  rw [sum_union (T.disjoint_filter_extra _), sum_filter]

theorem K_upper : (T.upper k).K = k.K := by
  rw [Ops.K, Ops.K, atoms_full]; rfl

variable [Fintype V] [DecidableEq V]

/-- The Gibbs root of the further root atoms. -/
def extraRoot : Op V q := gibbsRoot (T.extraHam k)

/-- **The patchwork of the seams.** All atoms of `σ₀` and `extra` are root atoms, and the seams are
restored. -/
def patch : Patchwork V q ι := ⟨T.top, T.upper k, T.Ω, T.subset⟩

theorem patch_K : (T.patch k).K = k.K := T.K_upper k

theorem patch_K₀ : (T.patch k).K₀ = (T.base k).K + T.extraHam k := T.K₀_upper k

/-- **The total Hamiltonian** consists of the atoms of `σ₀`, the further root atoms and the seams. -/
theorem K_full : k.K = (T.base k).K + T.extraHam k + (T.seams.map k).sum := by
  rw [← patch_K, Patchwork.K_eq_add, patch_K₀]; rfl

/-- **The hypothesis on the supports.** The nonzero atoms of `σ₀` lie in `X₀`, and the nonzero further root
atoms lie in the disjoint set `X₁`. The seams can connect the two sets. -/
structure Fits (k : T.full.Ops q) (X₀ X₁ : Finset V) : Prop where
  disjoint : Disjoint X₀ X₁
  base : ∀ c ∈ σ₀.atoms, T.base k c ≠ 0 → σ₀.S c ⊆ X₀
  extra : ∀ c ∈ T.extra, k c ≠ 0 → σ₀.S c ⊆ X₁

variable {T k} {X₀ X₁ : Finset V}

/-- The hypothesis is inherited if some of the operators are deleted. -/
theorem Fits.keep (h : T.Fits k X₀ X₁) (A : ι → Prop) [DecidablePred A] : T.Fits (k.keep A) X₀ X₁ where
  disjoint := h.disjoint
  base c hc h0 := h.base c hc fun h1 => h0 (by
    rw [base_keep]
    by_cases h2 : A c
    · rw [Ops.keep_of_pos h2, h1]
    · exact Ops.keep_of_neg h2)
  extra c hc h0 := h.extra c hc fun h1 => h0 (by
    by_cases h2 : A c
    · rw [Ops.keep_of_pos h2, h1]
    · exact Ops.keep_of_neg h2)

theorem Fits.cut (h : T.Fits k X₀ X₁) (C : Finset ι) : T.Fits (k.cut C) X₀ X₁ := h.keep _

theorem Fits.supportedOn_extraHam (h : T.Fits k X₀ X₁) : SupportedOn X₁ (T.extraHam k) :=
  Ops.supportedOn_sum h.extra

theorem Fits.supportedOn_extraRoot (h : T.Fits k X₀ X₁) : SupportedOn X₁ (T.extraRoot k) :=
  (h.supportedOn_extraHam.smul _).exp

theorem Fits.supportedOn_base (h : T.Fits k X₀ X₁) {s : Finset ι} (hs : s ⊆ σ₀.atoms) :
    SupportedOn X₀ (∑ c ∈ s, T.base k c) := Ops.supportedOn_sum fun c hc => h.base c (hs hc)

/-- The initial root is a product. -/
theorem Fits.S₀_full (h : T.Fits k X₀ X₁) : k.S₀ = (T.base k).S₀ * T.extraRoot k := by
  rw [Ops.S₀, K₀_full, Restoration.gibbsRoot_add]
  · rfl
  · exact (h.supportedOn_base fun _ => mem_atoms_of_mem_root).commute h.supportedOn_extraHam h.disjoint

/-- The Gibbs root of the root atoms for the seams is a product. -/
theorem Fits.gibbsRoot_patch (h : T.Fits k X₀ X₁) :
    gibbsRoot (T.patch k).K₀ = gibbsRoot (T.base k).K * T.extraRoot k := by
  rw [patch_K₀, Restoration.gibbsRoot_add]
  · rfl
  · exact (h.supportedOn_base fun _ => id).commute h.supportedOn_extraHam h.disjoint

end Operators

end Schedule.Seams

/-! ### Rules with seams -/

namespace Schedule.Seams

section Layouts
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {σ₀ : Schedule V ι} (T : σ₀.Seams)

/-- The regions `Λ₀` for the anchors of `σ₀` and the regions `Λ₁` for the seams. -/
def glueLayout (Λ₀ : σ₀.Layout) (Λ₁ : T.top.Layout) : T.full.Layout where
  Ω a := if a ∈ T.seams then Λ₁.Ω a else Λ₀.Ω a
  data a := if a ∈ T.seams then Λ₁.data a else (Λ₀.data a).filter T.Old
  self_mem a ha := by
    split_ifs with h
    · exact Λ₁.self_mem a h
    · obtain ⟨h1, h2⟩ := mem_order_of_notMem ha h
      exact mem_filter.mpr ⟨Λ₀.self_mem a h1, h2⟩
  data_atoms a ha c hc := by
    split_ifs at hc with h
    · rw [atoms_full]; exact Λ₁.data_atoms a h c hc
    · obtain ⟨h1, h2⟩ := mem_filter.mp hc
      exact mem_full_atoms.mpr (Or.inl ⟨Λ₀.data_atoms a (mem_order_of_notMem ha h).1 c h1, h2⟩)
  data_subset a ha c hc := by
    split_ifs at hc ⊢ with h
    · exact Λ₁.data_subset a h c hc
    · exact Λ₀.data_subset a (mem_order_of_notMem ha h).1 c (mem_filter.mp hc).1

/-- The regions `Ω a` of the seams, and the atoms on which the steps at the seams depend. -/
def seamLayout : T.top.Layout := T.top.flowLayout T.Ω T.subset

end Layouts

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ₀ : Schedule V ι}
  (T : σ₀.Seams)

/-- **A rule with seams.** The gates of the rule `R₀` restore the anchors of `σ₀`, and the gates of the rule
`F` restore the seams. The atoms of `σ₀` are present when the seams are restored. -/
def glue (R₀ : GateRule σ₀ q) (F : GateRule T.top q) : GateRule T.full q where
  toLayout := T.glueLayout R₀.toLayout F.toLayout
  gate k a := if a ∈ T.seams then F.gate (T.upper k) a else R₀.gate (T.base k) a
  gate_supp k a ha := by
    change _ ⊆ if a ∈ T.seams then F.Ω a else R₀.Ω a
    split_ifs with h
    · exact F.gate_supp _ a h
    · exact R₀.gate_supp _ a (mem_order_of_notMem ha h).1
  gate_congr k k' a ha hk := by
    change ∀ c ∈ (if a ∈ T.seams then F.data a else (R₀.data a).filter T.Old), _ at hk
    split_ifs at hk ⊢ with h
    · exact F.gate_congr (T.upper k) (T.upper k') a h hk
    · refine R₀.gate_congr (T.base k) (T.base k') a (mem_order_of_notMem ha h).1 fun c hc => ?_
      by_cases h1 : T.Old c
      · rw [base_of_old h1, base_of_old h1]; exact hk c (mem_filter.mpr ⟨hc, h1⟩)
      · rw [base_of_new h1, base_of_new h1]
  gate_idle k a ha h0 := by
    split_ifs with h
    · exact F.gate_idle (T.upper k) a h h0
    · obtain ⟨h1, h2⟩ := mem_order_of_notMem ha h
      exact R₀.gate_idle (T.base k) a h1 ((base_of_old h2).trans h0)
  gate_inside k a ha X hk := by
    change ∀ c ∈ (if a ∈ T.seams then F.data a else (R₀.data a).filter T.Old), _ at hk
    split_ifs at hk ⊢ with h
    · exact F.gate_inside (T.upper k) a h X hk
    · refine R₀.gate_inside (T.base k) a (mem_order_of_notMem ha h).1 X fun c hc h0 => ?_
      by_cases h1 : T.Old c
      · rw [base_of_old h1] at h0; exact hk c (mem_filter.mpr ⟨hc, h1⟩) h0
      · exact absurd (base_of_new h1) h0
  gate_split k a ha A _ X Y hXY hA hk := by
    change ∀ c ∈ (if a ∈ T.seams then F.data a else (R₀.data a).filter T.Old), _ at hk
    split_ifs at hk ⊢ with h
    · exact F.gate_split (T.upper k) a h A X Y hXY hA hk
    · rw [base_keep]
      refine R₀.gate_split (T.base k) a (mem_order_of_notMem ha h).1 A X Y hXY hA fun c hc h0 => ?_
      by_cases h1 : T.Old c
      · rw [base_of_old h1] at h0; exact hk c (mem_filter.mpr ⟨hc, h1⟩) h0
      · exact absurd (base_of_new h1) h0

/-- **The left rule of a replaced amplitude**: the rule `L₀` on `σ₀`, and the unitary steps of the flow at the
seams. -/
def left (L₀ : GateRule σ₀ q) : GateRule T.full q := T.glue L₀ (flowRule T.top T.Ω T.subset rapid_A)

/-- **The right rule of a replaced amplitude**: the rule `R₀` on `σ₀`, and the right steps of the flow at the
seams. -/
def right (R₀ : GateRule σ₀ q) : GateRule T.full q := T.glue R₀ (flowRule T.top T.Ω T.subset rapid_F)

variable {T} {L₀ R₀ : GateRule σ₀ q} {F : GateRule T.top q} {k k' : T.full.Ops q} {a : ι}

theorem glue_gate_seam (h : a ∈ T.seams) : (T.glue R₀ F).gate k a = F.gate (T.upper k) a := if_pos h

theorem glue_gate_base (h : a ∉ T.seams) : (T.glue R₀ F).gate k a = R₀.gate (T.base k) a := if_neg h

/-- **The product of a rule with seams**: first the anchors of `σ₀`, then the seams. -/
theorem prod_glue : (T.glue R₀ F).prod k = R₀.prod (T.base k) * F.prod (T.upper k) := by
  change gprod (((σ₀.order.filter fun a => T.Old a) ++ T.seams).map ((T.glue R₀ F).gate k)) = _
  rw [List.map_append, gprod_append]
  congr 1
  · rw [GateRule.prod, ← RegularAmplitude.gprod_map_filter (fun a => decide (T.Old a)) (R₀.gate (T.base k))
      σ₀.order fun a ha h => R₀.gate_idle _ a ha (base_of_new (by simpa using h))]
    exact gprod_map_congr fun a ha => by
      rw [glue_gate_base (show T.Old a by simpa using (List.mem_filter.mp ha).2).2]
  · exact gprod_map_congr fun a ha => by rw [glue_gate_seam ha]

theorem prodInv_glue : (T.glue R₀ F).prodInv k = F.prodInv (T.upper k) * R₀.prodInv (T.base k) := by
  have h1 : (T.glue R₀ F).prodInv k * (R₀.prod (T.base k) * F.prod (T.upper k)) = 1 := by
    rw [← prod_glue]; exact GateRule.prodInv_mul_prod _ _
  have h2 : (R₀.prod (T.base k) * F.prod (T.upper k)) *
      (F.prodInv (T.upper k) * R₀.prodInv (T.base k)) = 1 := by
    calc _ = R₀.prod (T.base k) * (F.prod (T.upper k) * F.prodInv (T.upper k)) *
          R₀.prodInv (T.base k) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [GateRule.prod_mul_prodInv, Matrix.mul_one, GateRule.prod_mul_prodInv]
  calc (T.glue R₀ F).prodInv k = (T.glue R₀ F).prodInv k * ((R₀.prod (T.base k) * F.prod (T.upper k)) *
        (F.prodInv (T.upper k) * R₀.prodInv (T.base k))) := by rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem prod_left : (T.left L₀).prod k = L₀.prod (T.base k) * (T.patch k).Uamp := by
  rw [Patchwork.Uamp_eq_rule]; exact prod_glue

theorem prod_right : (T.right R₀).prod k = R₀.prod (T.base k) * (T.patch k).Vamp := by
  rw [Patchwork.Vamp_eq_rule]; exact prod_glue

/-- A left rule with unitary gates and the unitary steps at the seams form a left rule with unitary
gates. -/
theorem left_isUnitary (hL : L₀.IsUnitary) : (T.left L₀).IsUnitary := fun k a ha => by
  by_cases h : a ∈ T.seams
  · rw [left, glue_gate_seam h]; exact flowRule_isUnitary _ _ _ _ a h
  · rw [left, glue_gate_base h]; exact hL _ a (mem_order_of_notMem ha h).1

/-- **The costs of the gates.** -/
theorem glue_costLE {c : ι → ℝ} (h₀ : ∀ a ∈ σ₀.order, T.Old a → (R₀.gate (T.base k) a).CostLE (c a))
    (h₁ : ∀ a ∈ T.seams, (F.gate (T.upper k) a).CostLE (c a)) :
    ∀ a ∈ T.full.order, ((T.glue R₀ F).gate k a).CostLE (c a) := fun a ha => by
  by_cases h : a ∈ T.seams
  · rw [glue_gate_seam h]; exact h₁ a h
  · rw [glue_gate_base h]
    obtain ⟨h2, h3⟩ := mem_order_of_notMem ha h
    exact h₀ a h2 h3

/-- The costs of the right gates, for the steps of the flow at the seams. -/
theorem right_costLE {c : ι → ℝ} (h₀ : ∀ a ∈ σ₀.order, T.Old a → (R₀.gate (T.base k) a).CostLE (c a))
    (h₁ : ∀ a ∈ T.seams, flowConst * ‖k a‖ ≤ c a) :
    ∀ a ∈ T.full.order, ((T.right R₀).gate k a).CostLE (c a) :=
  glue_costLE h₀ fun a ha => (flowRule_costLE _ _ _ rapid_F (T.upper k) a).mono (h₁ a ha)

/-! ### The amplitude -/

variable {X₀ X₁ : Finset V}

/-- **The amplitude with seams.** It is `U† (L ⊗ S) V`, where `L` is the amplitude of `σ₀`, the matrix `S` is
the Gibbs root of the further root atoms, and `U`, `V` are the products of the steps at the seams. The steps
use all atoms of `σ₀` and all further root atoms. -/
theorem amp_eq (h : T.Fits k X₀ X₁) : (T.left L₀).amp (T.right R₀) k =
    (T.patch k).Uampᴴ * (L₀.amp R₀ (T.base k) * T.extraRoot k) * (T.patch k).Vamp := by
  have hc : R₀.prod (T.base k) * T.extraRoot k = T.extraRoot k * R₀.prod (T.base k) :=
    (GateRule.supportedOn_prod h.base).mul_comm h.supportedOn_extraRoot h.disjoint
  rw [GateRule.amp, GateRule.amp, prod_left, prod_right, h.S₀_full, conjTranspose_mul]
  calc (T.patch k).Uampᴴ * (L₀.prod (T.base k))ᴴ * ((T.base k).S₀ * T.extraRoot k) *
        (R₀.prod (T.base k) * (T.patch k).Vamp)
      = (T.patch k).Uampᴴ * ((L₀.prod (T.base k))ᴴ * (T.base k).S₀ *
          (T.extraRoot k * R₀.prod (T.base k))) * (T.patch k).Vamp := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hc]; simp only [Matrix.mul_assoc]

/-- The two factors of the amplitude before the seams commute. -/
theorem amp_base_commute (h : T.Fits k X₀ X₁) : Commute (L₀.amp R₀ (T.base k)) (T.extraRoot k) :=
  (GateRule.supportedOn_amp h.base).commute h.supportedOn_extraRoot h.disjoint

/-- **Without new atoms nothing changes.** If the operators of all new atoms are zero, the amplitude is that
of `σ₀`. This holds for the part of a replaced amplitude outside the replaced region. -/
theorem amp_eq_base (h : ∀ a, a ∈ T.extra ∨ a ∈ T.seams → k a = 0) :
    (T.left L₀).amp (T.right R₀) k = L₀.amp R₀ (T.base k) := by
  have key : ∀ F : GateRule T.top q, F.prod (T.upper k) = 1 := fun F => by
    rw [GateRule.prod, gprod]
    refine List.prod_eq_one fun M hM => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact F.gate_idle _ a ha (h a (Or.inr ha))
  have hS : k.S₀ = (T.base k).S₀ := by
    have h1 : T.extraHam k = 0 := sum_eq_zero fun a ha => h a (Or.inl ha)
    rw [Ops.S₀, Ops.S₀, K₀_full, h1, add_zero]
  rw [GateRule.amp, GateRule.amp, left, right, prod_glue, prod_glue, key, key, Matrix.mul_one,
    Matrix.mul_one, hS]

/-! ### Regularity -/

/-- **An amplitude with seams is regular**, Eq. (249). Let the amplitude of `σ₀` be `Z₀ e^{-K₀/2} E₀`, where
`E₀` acts in the set `X₀` of the atoms of `σ₀`. Then the amplitude with seams is `Z e^{-K/2} E`. Here `K` is
the sum of all atoms, `Z = (U† Z₀ U) Z_P` and `E = E_P (V⁻¹ E₀ V)`, and `Z_P`, `E_P` are the errors of the
patchwork of the seams. The bounds are in `Patchwork.norm_seam_errors_le`. -/
theorem amp_regular (h : T.Fits k X₀ X₁) {Z₀ E₀ : Op V q}
    (h₀ : L₀.amp R₀ (T.base k) = Z₀ * gibbsRoot (T.base k).K * E₀) (hE : SupportedOn X₀ E₀) :
    (T.left L₀).amp (T.right R₀) k =
      (T.patch k).seamZ Z₀ * gibbsRoot k.K * (T.patch k).seamE E₀ := by
  have hc : E₀ * T.extraRoot k = T.extraRoot k * E₀ :=
    hE.mul_comm h.supportedOn_extraRoot h.disjoint
  have e : L₀.amp R₀ (T.base k) * T.extraRoot k = Z₀ * gibbsRoot (T.patch k).K₀ * E₀ := by
    rw [h₀, h.gibbsRoot_patch, Matrix.mul_assoc _ E₀, hc]; simp only [Matrix.mul_assoc]
  rw [amp_eq h, e, Patchwork.seam_exact, patch_K]

end Schedule.Seams

/-- **Regularity over a base with restricted evolutions.** The base is the schedule of a patchwork `P` with
its unitary steps on the left and any rule `R₀` on the right, for instance the corrected gates of Lemma 13.
Then the errors `Z₀` and `E₀` of the base are those of `P`, for the operators of the base. -/
theorem Patchwork.seam_regular {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
    (P : Patchwork V q ι) (T : P.toSchedule.Seams) (R₀ : GateRule P.toSchedule q) {k : T.full.Ops q}
    {X₀ X₁ : Finset V} (h : T.Fits k X₀ X₁) :
    (T.left (P.rule rapid_A)).amp (T.right R₀) k =
      (T.patch k).seamZ (P.withOps (T.base k)).Z * gibbsRoot k.K *
        (T.patch k).seamE ((P.withOps (T.base k)).errorOf (R₀.gate (T.base k))) :=
  Seams.amp_regular h ((P.withOps (T.base k)).amp_rule_eq R₀)
    (Patchwork.supportedOn_errorOf (P := P.withOps (T.base k)) h.base R₀).1

/-- The support of a deleted anchor lies in the zone of the cut. -/
theorem Schedule.Layout.supp_subset_zone {V ι : Type*} [DecidableEq ι] [DecidableEq V] {σ : Schedule V ι}
    (Λ : σ.Layout) {C : Finset ι} {c : ι} (hc : c ∈ C) (h : c ∈ σ.order) : σ.S c ⊆ Λ.zone C :=
  (Λ.subset h).trans (Layout.region_subset_zone (Layout.mem_reach_of_affected h ⟨c, hc, Λ.self_mem c h⟩))

/-! ### Zones of cuts through both parts -/

namespace Schedule.Seams

section Zones
variable {V ι : Type*} [DecidableEq ι] [DecidableEq V] {σ₀ : Schedule V ι} (T : σ₀.Seams)
  (Λ₀ : σ₀.Layout) (Λ₁ : T.top.Layout) (C : Finset ι)

/-- **The reached seams**: those that are affected by the cut `C`, or whose regions meet `Z` or the region of
an earlier reached seam. -/
def reachSeams (Z : Finset V) : List ι := reached Λ₁.Ω (Λ₁.Affected C) T.seams Z

variable {T Λ₀ Λ₁ C} {a : ι} {Z W : Finset V}

theorem region_glue_seam (h : a ∈ T.seams) : (T.glueLayout Λ₀ Λ₁).Ω a = Λ₁.Ω a := if_pos h

theorem region_glue_base (h : a ∉ T.seams) : (T.glueLayout Λ₀ Λ₁).Ω a = Λ₀.Ω a := if_neg h

theorem data_glue_seam (h : a ∈ T.seams) : (T.glueLayout Λ₀ Λ₁).data a = Λ₁.data a := if_pos h

theorem data_glue_base (h : a ∉ T.seams) : (T.glueLayout Λ₀ Λ₁).data a = (Λ₀.data a).filter T.Old :=
  if_neg h

theorem affected_glue_seam (h : a ∈ T.seams) : (T.glueLayout Λ₀ Λ₁).Affected C a ↔ Λ₁.Affected C a := by
  rw [Layout.Affected, data_glue_seam h, Layout.Affected]

theorem affected_glue_base (h : a ∉ T.seams) :
    (T.glueLayout Λ₀ Λ₁).Affected C a ↔ (Λ₀.sub T.Old).Affected C a := by
  rw [Layout.Affected, data_glue_base h]; rfl

theorem old_of_mem_filter (h : a ∈ σ₀.order.filter fun a => T.Old a) : a ∈ σ₀.order ∧ T.Old a := by
  simpa using List.mem_filter.mp h

/-- Reaching along the full schedule: first along the anchors of `σ₀`, then along the seams. -/
theorem reached_full {D D₀ D₁ : ι → Prop} [DecidablePred D] [DecidablePred D₀] [DecidablePred D₁]
    (h₀ : ∀ a ∈ σ₀.order, T.Old a → (D a ↔ D₀ a)) (h₁ : ∀ a ∈ T.seams, (D a ↔ D₁ a)) (Z : Finset V) :
    let l := reached Λ₀.Ω D₀ (σ₀.order.filter fun a => T.Old a) Z
    reached (T.glueLayout Λ₀ Λ₁).Ω D T.full.order Z = l ++
        reached Λ₁.Ω D₁ T.seams (Z ∪ suppUnion Λ₀.Ω l) ∧
      suppUnion (T.glueLayout Λ₀ Λ₁).Ω (reached (T.glueLayout Λ₀ Λ₁).Ω D T.full.order Z) =
        suppUnion Λ₀.Ω l ∪ suppUnion Λ₁.Ω (reached Λ₁.Ω D₁ T.seams (Z ∪ suppUnion Λ₀.Ω l)) := by
  intro l
  have e1 : reached (T.glueLayout Λ₀ Λ₁).Ω D (σ₀.order.filter fun a => T.Old a) Z = l :=
    reached_congr (fun a ha => region_glue_base (old_of_mem_filter ha).2.2) fun a ha =>
      h₀ a (old_of_mem_filter ha).1 (old_of_mem_filter ha).2
  have e2 : suppUnion (T.glueLayout Λ₀ Λ₁).Ω l = suppUnion Λ₀.Ω l := suppUnion_congr fun a ha =>
    region_glue_base (old_of_mem_filter ((reached_sublist _ _ _ _).subset ha)).2.2
  have e3 : ∀ Y, reached (T.glueLayout Λ₀ Λ₁).Ω D T.seams Y = reached Λ₁.Ω D₁ T.seams Y := fun Y =>
    reached_congr (fun a ha => region_glue_seam ha) h₁
  have e4 : reached (T.glueLayout Λ₀ Λ₁).Ω D T.full.order Z = l ++
      reached Λ₁.Ω D₁ T.seams (Z ∪ suppUnion Λ₀.Ω l) := by
    change reached _ D ((σ₀.order.filter fun a => T.Old a) ++ T.seams) Z = _
    rw [reached_append, e1, e2, e3]
  refine ⟨e4, ?_⟩
  rw [e4, suppUnion_append, e2, suppUnion_congr fun a ha =>
    region_glue_seam (Λ₀ := Λ₀) (Λ₁ := Λ₁) ((reached_sublist _ _ _ _).subset ha)]

theorem reached_glue (C : Finset ι) :
    (T.glueLayout Λ₀ Λ₁).reach C =
        (Λ₀.sub T.Old).reach C ++ T.reachSeams Λ₁ C ((Λ₀.sub T.Old).zone C) ∧
      (T.glueLayout Λ₀ Λ₁).zone C = (Λ₀.sub T.Old).zone C ∪
        suppUnion Λ₁.Ω (T.reachSeams Λ₁ C ((Λ₀.sub T.Old).zone C)) := by
  have h := reached_full (T := T) (Λ₀ := Λ₀) (Λ₁ := Λ₁) (D := (T.glueLayout Λ₀ Λ₁).Affected C)
    (D₀ := (Λ₀.sub T.Old).Affected C) (D₁ := Λ₁.Affected C)
    (fun a _ h => affected_glue_base h.2) (fun a h => affected_glue_seam h) ∅
  simp only [empty_union] at h
  exact h

/-- **The reached anchors** of a cut: those of the base, and then the seams that are affected or reached from
the zone in the base. -/
theorem reach_glue (C : Finset ι) : (T.glueLayout Λ₀ Λ₁).reach C =
    (Λ₀.sub T.Old).reach C ++ T.reachSeams Λ₁ C ((Λ₀.sub T.Old).zone C) := (reached_glue C).1

/-- **The zone of a cut** in terms of the layouts of the two parts: the zone in the base, and the regions of
the reached seams. -/
theorem zone_glue (C : Finset ι) : (T.glueLayout Λ₀ Λ₁).zone C = (Λ₀.sub T.Old).zone C ∪
    suppUnion Λ₁.Ω (T.reachSeams Λ₁ C ((Λ₀.sub T.Old).zone C)) := (reached_glue C).2

theorem reachSeams_mono {Z Z' : Finset V} (h : Z ⊆ Z') :
    (T.reachSeams Λ₁ C Z).Sublist (T.reachSeams Λ₁ C Z') := reached_mono h

/-- An upper bound for the zone in terms of all anchors of the base. -/
theorem zone_glue_subset (C : Finset ι) : (T.glueLayout Λ₀ Λ₁).zone C ⊆
    Λ₀.zone C ∪ suppUnion Λ₁.Ω (T.reachSeams Λ₁ C (Λ₀.zone C)) := by
  have h := (Λ₀.sub_subset T.Old).1 C
  rw [zone_glue]
  exact union_subset_union h (suppUnion_mono (reachSeams_mono h).subset)

/-- The zone lies in the cone along the seams of the zone in the base and of the affected seams. -/
theorem zone_glue_subset_coneOf (C : Finset ι) :
    (T.glueLayout Λ₀ Λ₁).zone C ⊆ Λ₁.coneOf (Λ₀.zone C ∪ Λ₁.affectedZone C) :=
  (zone_glue_subset C).trans (RegularAmplitude.suppUnion_reached_subset_cone (S := Λ₁.Ω)
    (D := Λ₁.Affected C) T.seams subset_union_left fun _ ha h =>
      (subset_suppUnion (List.mem_filter.mpr ⟨ha, by simpa using h⟩)).trans subset_union_right)

theorem affectedZone_glue (C : Finset ι) : (T.glueLayout Λ₀ Λ₁).affectedZone C =
    (Λ₀.sub T.Old).affectedZone C ∪ Λ₁.affectedZone C := by
  change suppUnion _ (((σ₀.order.filter fun a => T.Old a) ++ T.seams).filter _) = _
  rw [List.filter_append, suppUnion_append]
  congr 1
  · have e : (σ₀.order.filter fun a => T.Old a).filter
        (fun a => (T.glueLayout Λ₀ Λ₁).Affected C a) =
        (σ₀.order.filter fun a => T.Old a).filter fun a => (Λ₀.sub T.Old).Affected C a :=
      List.filter_congr fun a ha => by
        rw [decide_eq_decide]; exact affected_glue_base (old_of_mem_filter ha).2.2
    rw [e]
    exact suppUnion_congr fun a ha =>
      region_glue_base (old_of_mem_filter (List.mem_filter.mp ha).1).2.2
  · have e : T.seams.filter (fun a => (T.glueLayout Λ₀ Λ₁).Affected C a) =
        T.seams.filter fun a => Λ₁.Affected C a := List.filter_congr fun a ha => by
      rw [decide_eq_decide]; exact affected_glue_seam ha
    rw [e]
    exact suppUnion_congr fun a ha => region_glue_seam (List.mem_filter.mp ha).1

/-- **Cones** along the full schedule are cones along the seams of cones along the base. -/
theorem coneOf_glue (Z : Finset V) :
    (T.glueLayout Λ₀ Λ₁).coneOf Z = Λ₁.coneOf ((Λ₀.sub T.Old).coneOf Z) := by
  have h := (reached_full (T := T) (Λ₀ := Λ₀) (Λ₁ := Λ₁) (D := fun _ => False) (D₀ := fun _ => False)
    (D₁ := fun _ => False) (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) Z).2
  rw [Layout.coneOf, Layout.reachFrom, h, ← union_assoc]
  rfl

/-! #### Cuts that miss the seams -/

theorem reachSeams_eq_nil (h : ∀ a ∈ T.seams, ¬ Λ₁.Affected C a ∧ Disjoint (Λ₁.Ω a) Z) :
    T.reachSeams Λ₁ C Z = [] := reached_eq_nil_of_disjoint h

/-- **A cut that misses the seams.** If no seam is affected and all regions of the seams are disjoint from the
zone in the base, the reached anchors and the zone are those of the base. -/
theorem glue_of_miss (h : ∀ a ∈ T.seams, ¬ Λ₁.Affected C a ∧ Disjoint (Λ₁.Ω a) (Λ₀.zone C)) :
    (T.glueLayout Λ₀ Λ₁).reach C = (Λ₀.sub T.Old).reach C ∧
      (T.glueLayout Λ₀ Λ₁).zone C = (Λ₀.sub T.Old).zone C ∧
      (T.glueLayout Λ₀ Λ₁).zone C ⊆ Λ₀.zone C := by
  have hs := (Λ₀.sub_subset T.Old).1 C
  have h1 : T.reachSeams Λ₁ C ((Λ₀.sub T.Old).zone C) = [] := reachSeams_eq_nil fun a ha =>
    ⟨(h a ha).1, disjoint_of_subset_right hs (h a ha).2⟩
  rw [reach_glue, zone_glue, h1, List.append_nil, suppUnion_nil, union_empty]
  exact ⟨rfl, rfl, hs⟩

/-- A cut through anchors of `σ₀` with nonempty supports misses the seams if all regions of the seams are
disjoint from the zone in the base. -/
theorem miss_of_disjoint (hC : ∀ c ∈ C, c ∈ T.full.atoms → c ∈ σ₀.order ∧ (σ₀.S c).Nonempty)
    (h : ∀ a ∈ T.seams, Disjoint (Λ₁.Ω a) (Λ₀.zone C)) :
    ∀ a ∈ T.seams, ¬ Λ₁.Affected C a ∧ Disjoint (Λ₁.Ω a) (Λ₀.zone C) := fun a ha =>
  ⟨fun ⟨c, hc, h1⟩ => by
    obtain ⟨h2, x, hx⟩ := hC c hc (by rw [atoms_full]; exact Λ₁.data_atoms a ha c h1)
    exact Finset.disjoint_left.mp (h a ha) (Λ₁.data_subset a ha c h1 hx) (Λ₀.supp_subset_zone hc h2 hx),
    h a ha⟩

/-! #### Anchors near a set -/

theorem near_glue_seam (h : a ∈ T.seams) : (T.glueLayout Λ₀ Λ₁).Near W a ↔ Λ₁.Near W a := by
  rw [Layout.Near, region_glue_seam h]; rfl

theorem near_glue_base (h : a ∉ T.seams) : (T.glueLayout Λ₀ Λ₁).Near W a ↔ Λ₀.Near W a := by
  rw [Layout.Near, region_glue_base h]; rfl

/-- The anchors near `W` in the full schedule. -/
theorem filter_near_glue : (T.full.order.filter fun a => (T.glueLayout Λ₀ Λ₁).Near W a) =
    ((σ₀.order.filter fun a => Λ₀.Near W a).filter fun a => T.Old a) ++
      T.seams.filter fun a => Λ₁.Near W a := by
  change ((σ₀.order.filter fun a => T.Old a) ++ T.seams).filter _ = _
  rw [List.filter_append]
  congr 1
  · have e : ((σ₀.order.filter fun a => T.Old a).filter fun a => (T.glueLayout Λ₀ Λ₁).Near W a) =
        (σ₀.order.filter fun a => T.Old a).filter fun a => Λ₀.Near W a :=
      List.filter_congr fun a ha => by
        rw [decide_eq_decide]; exact near_glue_base (old_of_mem_filter ha).2.2
    rw [e, List.filter_comm]
  · exact List.filter_congr fun a ha => by
      rw [decide_eq_decide]; exact near_glue_seam ha

end Zones

/-- **The radius of cones** along the full schedule is at most the sum of the radii in the two parts. Then
the zone of a cut lies in the neighborhood of this radius of the affected regions, see
`Layout.ConeLE.zone_subset`. -/
theorem coneLE_glue {L : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι] {σ₀ : Schedule (Site L) ι}
    {T : σ₀.Seams} {Λ₀ : σ₀.Layout} {Λ₁ : T.top.Layout} {ρ₀ ρ₁ : ℕ} (h₀ : Λ₀.ConeLE ρ₀)
    (h₁ : Λ₁.ConeLE ρ₁) : (T.glueLayout Λ₀ Λ₁).ConeLE (ρ₀ + ρ₁) := fun Z => by
  rw [coneOf_glue, ← nbhd_nbhd]
  exact (h₁ _).trans (nbhd_mono (h₀.sub T.Old Z) le_rfl)

/-! ### Ratios of cuts through both parts -/

section Ratios
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ₀ : Schedule V ι}
  {T : σ₀.Seams} {L₀ R₀ : GateRule σ₀ q} {F : GateRule T.top q} {k k' : T.full.Ops q} {C : Finset ι}

theorem base_congr {T : σ₀.Seams} {k k' : T.full.Ops q} {c : ι} (h : k' c = k c) :
    T.base k' c = T.base k c := by
  by_cases h1 : T.Old c
  · rw [base_of_old h1, base_of_old h1, h]
  · rw [base_of_new h1, base_of_new h1]

/-- **The ratio of a rule with seams**: the ratio of the base between the products over the seams. -/
theorem ratio_glue : (T.glue R₀ F).ratio k' k =
    F.prodInv (T.upper k') * R₀.ratio (T.base k') (T.base k) * F.prod (T.upper k) := by
  rw [GateRule.ratio, prod_glue, prodInv_glue, GateRule.ratio]; simp only [Matrix.mul_assoc]

/-- The left ratio. -/
theorem ratio_left : (T.left L₀).ratio k' k =
    (T.patch k').Uampᴴ * L₀.ratio (T.base k') (T.base k) * (T.patch k).Uamp := by
  rw [Patchwork.Uamp_eq_rule, Patchwork.Uamp_eq_rule,
    (T.patch k').rule_isUnitary.prod_conjTranspose]
  exact ratio_glue

/-- **The right ratio** is `V'⁻¹ G₀ V`, where `G₀` is the ratio of the base, and `V`, `V'` are the products
of the steps at the seams for the operators `k` and `k'`. -/
theorem ratio_right : (T.right R₀).ratio k' k =
    (T.patch k').Vinv * R₀.ratio (T.base k') (T.base k) * (T.patch k).Vamp := by
  rw [Patchwork.Vamp_eq_rule, Patchwork.Vinv_eq_rule]
  exact ratio_glue

/-- **Only the reached seams enter the ratio.** -/
theorem ratio_glue_reach (hk : ∀ c, c ∉ C → k' c = k c) : (T.glue R₀ F).ratio k' k =
    ginv ((T.reachSeams F.toLayout C (R₀.zone C)).map (F.gate (T.upper k'))) *
      R₀.ratio (T.base k') (T.base k) *
      gprod ((T.reachSeams F.toLayout C (R₀.zone C)).map (F.gate (T.upper k))) := by
  rw [ratio_glue]
  exact conj_eq_reached (S := F.Ω) (D := F.Affected C)
    (GateRule.supportedOn_ratio fun c hc => base_congr (hk c hc)) (F.gate_supp _) (F.gate_supp _)
    fun a ha h => GateRule.gate_op_of_not_affected (k := T.upper k) (k' := T.upper k') hk ha h

/-- **The support of the ratio** in terms of all anchors of the base. -/
theorem supportedOn_ratio_glue (hk : ∀ c, c ∉ C → k' c = k c) :
    SupportedOn (R₀.zone C ∪ suppUnion F.Ω (T.reachSeams F.toLayout C (R₀.zone C)))
      ((T.glue R₀ F).ratio k' k) :=
  (GateRule.supportedOn_ratio hk).mono (zone_glue_subset C)

/-- **A cut that misses the seams has the ratio of the base.** -/
theorem ratio_glue_of_miss (hk : ∀ c, c ∉ C → k' c = k c)
    (h : ∀ a ∈ T.seams, ¬ F.Affected C a ∧ Disjoint (F.Ω a) (R₀.zone C)) :
    (T.glue R₀ F).ratio k' k = R₀.ratio (T.base k') (T.base k) := by
  rw [ratio_glue_reach hk, reachSeams_eq_nil h, List.map_nil, List.map_nil, ginv_nil, gprod_nil,
    Matrix.one_mul, Matrix.mul_one]

/-- A criterion for a cut to keep the root atoms of the full schedule. -/
theorem disjoint_full_root (h₀ : Disjoint C σ₀.root) (h₁ : Disjoint C T.extra) :
    Disjoint C T.full.root := by
  change Disjoint C (σ₀.root.filter T.Old ∪ T.extra)
  exact disjoint_union_right.mpr ⟨disjoint_of_subset_right (filter_subset _ _) h₀, h₁⟩

/-- **Eq. (251) for an amplitude with seams.** The set `C` consists of anchors of `σ₀` and of seams, see
`disjoint_full_root`. This is `GateRule.exact_cut` for the full schedule. The amplitude after the cut
factorizes by `GateRule.cut_eq_prod_keep` or `GateRule.amp_eq_prod_keep`. The version for several cuts and
pieces is `GateRule.exact_cuts_of_ne`. -/
theorem exact_cut (hL : L₀.IsUnitary) (R₀ : GateRule σ₀ q) (k : T.full.Ops q)
    (hC : Disjoint C T.full.root) :
    (T.left L₀).ratio (k.cut C) k * (T.left L₀).amp (T.right R₀) k =
      (T.left L₀).amp (T.right R₀) (k.cut C) * (T.right R₀).ratio (k.cut C) k :=
  GateRule.exact_cut (left_isUnitary hL) _ k hC

/-- **The cost of the right ratio** of a cut: the costs of the reached anchors of the base, and
`2 flowConst` times the slope of the reached seams. -/
theorem ratio_right_costLE {c c' : ι → ℝ}
    (hc' : ∀ a ∈ (R₀.toLayout.sub T.Old).reach C, (R₀.gate ((T.base k).cut C) a).CostLE (c' a))
    (hc : ∀ a ∈ (R₀.toLayout.sub T.Old).reach C, (R₀.gate (T.base k) a).CostLE (c a)) :
    ((T.right R₀).ratioGate (k.cut C) k C fun _ h => Ops.cut_of_notMem h).CostLE
      (∑ a ∈ ((R₀.toLayout.sub T.Old).reach C).toFinset, (c' a + c a) + 2 * flowConst *
        ∑ a ∈ (T.reachSeams T.seamLayout C ((R₀.toLayout.sub T.Old).zone C)).toFinset, ‖k a‖) := by
  set f : ι → ℝ := fun a => if a ∈ T.seams then flowConst * ‖k a‖ else c a with hf
  set f' : ι → ℝ := fun a => if a ∈ T.seams then flowConst * ‖k a‖ else c' a with hf'
  have e : (T.right R₀).reach C = (R₀.toLayout.sub T.Old).reach C ++
      T.reachSeams T.seamLayout C ((R₀.toLayout.sub T.Old).zone C) := reach_glue C
  have hm : ∀ a ∈ (T.right R₀).reach C, a ∉ T.seams → a ∈ (R₀.toLayout.sub T.Old).reach C :=
    fun a ha h => by
      rw [e] at ha
      exact (List.mem_append.mp ha).resolve_right fun h1 => h ((reached_sublist _ _ _ _).subset h1)
  have h1 := GateRule.ratioGate_costLE (R := T.right R₀) (k := k) (k' := k.cut C) (C := C) (c := f)
    (c' := f') (fun _ h => Ops.cut_of_notMem h) (fun a ha => ?_) (fun a ha => ?_)
  · refine h1.mono (le_of_eq ?_)
    have hd := (T.right R₀).nodup_reach C
    rw [e] at hd ⊢
    rw [List.sum_toFinset _ hd, List.map_append, List.sum_append]
    obtain ⟨hd1, hd2, -⟩ := List.nodup_append.mp hd
    rw [← List.sum_toFinset _ hd1, ← List.sum_toFinset _ hd2, mul_sum]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      have h2 := (mem_sub_order.mp (Layout.mem_order_of_mem_reach (List.mem_toFinset.mp ha))).2.2
      rw [hf, hf']; simp only [if_neg h2]
    · refine sum_congr rfl fun a ha => ?_
      have h2 : a ∈ T.seams := (reached_sublist _ _ _ _).subset (List.mem_toFinset.mp ha)
      rw [hf, hf']; simp only [if_pos h2]; ring
  · by_cases h : a ∈ T.seams
    · rw [right, glue_gate_seam h, hf']
      simp only [if_pos h]
      refine (flowRule_costLE _ _ _ rapid_F _ a).mono (mul_le_mul_of_nonneg_left ?_ flowConst_nonneg)
      exact (T.patch k).norm_cut_le C a
    · rw [right, glue_gate_base h, hf', base_cut]
      simp only [if_neg h]
      exact hc' a (hm a ha h)
  · by_cases h : a ∈ T.seams
    · rw [right, glue_gate_seam h, hf]
      simp only [if_pos h]
      exact flowRule_costLE _ _ _ rapid_F _ a
    · rw [right, glue_gate_base h, hf]
      simp only [if_neg h]
      exact hc a (hm a ha h)

end Ratios

end Schedule.Seams

/-! ### A ratio as a list of local gates -/

namespace GateRule

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ : Schedule V ι}

/-- The gates of a ratio: the inverse gates for `k'` in the reversed order, and then the gates for `k`, at the
reached anchors. This list can be used for the similarity in the bounds of errors. -/
def ratioList (R : GateRule σ q) (k' k : σ.Ops q) (C : Finset ι) : List (Gate V q) :=
  ((R.reach C).reverse.map fun a => (R.gate k' a).symm) ++ (R.reach C).map (R.gate k)

variable {R : GateRule σ q} {k' k : σ.Ops q} {C : Finset ι}

theorem gprod_ratioList (hk : ∀ c, c ∉ C → k' c = k c) :
    gprod (R.ratioList k' k C) = R.ratio k' k ∧ ginv (R.ratioList k' k C) = R.ratio k k' := by
  have h1 : gprod (R.ratioList k' k C) = R.ratio k' k := by
    rw [ratioList, gprod_append, gprod_map_symm, List.reverse_reverse, ratio_eq_reach hk]
  refine ⟨h1, ?_⟩
  calc ginv (R.ratioList k' k C) = ginv (R.ratioList k' k C) * (R.ratio k' k * R.ratio k k') := by
        rw [ratio_mul_symm, Matrix.mul_one]
    _ = _ := by rw [← h1, ← Matrix.mul_assoc, ginv_mul_gprod, Matrix.one_mul]

/-- Every gate of a ratio acts in the region of a reached anchor, with the cost of the gate at this
anchor. -/
theorem of_mem_ratioList {c c' : ι → ℝ} (hc' : ∀ a ∈ R.reach C, (R.gate k' a).CostLE (c' a))
    (hc : ∀ a ∈ R.reach C, (R.gate k a).CostLE (c a)) {g : Gate V q} (hg : g ∈ R.ratioList k' k C) :
    ∃ a ∈ R.reach C, g.supp ⊆ R.Ω a ∧ g.CostLE (max (c' a) (c a)) := by
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have ha := List.mem_reverse.mp ha
    exact ⟨a, ha, R.gate_supp k' a (Layout.mem_order_of_mem_reach ha),
      (hc' a ha).symm.mono (le_max_left _ _)⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a, ha, R.gate_supp k a (Layout.mem_order_of_mem_reach ha), (hc a ha).mono (le_max_right _ _)⟩

end GateRule

/-! ### The errors of the full amplitude over a base with restricted evolutions -/

namespace Patchwork

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  (P : Patchwork V q ι) (T : P.toSchedule.Seams) (R₀ : GateRule P.toSchedule q) (k : T.full.Ops q)

/-- The left error of the full amplitude for the operators `k`. -/
def fullZ : Op V q := (T.patch k).seamZ (P.withOps (T.base k)).Z

/-- The right error of the full amplitude for the operators `k` and the right rule `R₀` of the base. -/
def fullE : Op V q := (T.patch k).seamE ((P.withOps (T.base k)).errorOf (R₀.gate (T.base k)))

/-- The inverse of the right error. -/
def fullEinv : Op V q := (T.patch k).seamEinv ((P.withOps (T.base k)).errorOfInv (R₀.gate (T.base k)))

variable {P T R₀ k} {X₀ X₁ : Finset V}

/-- **Eq. (249) for the full amplitude.** For the amplitude after a cut or for a tensor factor take `k.cut C`
or `k.keep A` in place of `k`. -/
theorem full_regular (h : T.Fits k X₀ X₁) : (T.left (P.rule rapid_A)).amp (T.right R₀) k =
    P.fullZ T k * gibbsRoot k.K * P.fullE T R₀ k := P.seam_regular T R₀ h

theorem fullZ_mem_unitary : P.fullZ T k ∈ unitary (Op V q) :=
  seamZ_mem_unitary (P.withOps (T.base k)).Z_mem_unitary

theorem fullE_mul_fullEinv : P.fullE T R₀ k * P.fullEinv T R₀ k = 1 :=
  seamE_mul_seamEinv ((P.withOps (T.base k)).errorOf_mul_errorOfInv _)

/-- **The errors of a tensor factor** act in the set `X` that contains all nonzero atoms. -/
theorem supportedOn_full {X : Finset V} (h : ∀ c ∈ T.full.atoms, k c ≠ 0 → P.S c ⊆ X) :
    SupportedOn X (P.fullZ T k) ∧ SupportedOn X (P.fullE T R₀ k) ∧
      SupportedOn X (P.fullEinv T R₀ k) := by
  have h₀ : ∀ c ∈ P.atoms, T.base k c ≠ 0 → P.S c ⊆ X := fun c hc h0 => by
    by_cases h1 : T.Old c
    · rw [Seams.base_of_old h1] at h0
      exact h c (Seams.mem_full_atoms.mpr (Or.inl ⟨hc, h1⟩)) h0
    · exact absurd (Seams.base_of_new h1) h0
  have h₁ : ∀ c ∈ (T.patch k).atoms, (T.patch k).k c ≠ 0 → (T.patch k).S c ⊆ X := fun c hc =>
    h c (by rw [Seams.atoms_full]; exact hc)
  obtain ⟨h2, h3⟩ := supportedOn_errorOf (P := P.withOps (T.base k)) h₀ R₀
  exact supportedOn_seam h₁ (supportedOn_errors (P := P.withOps (T.base k)) h₀).1 h2 h3

/-- **Bounds for the errors of the full amplitude.** Let `e₁` bound the errors of the patchwork of the seams
after the similarity by the list `m`. Let `e₂` bound the errors of the base after the similarity by a list `s`
followed by `m`, where `s` consists of the right steps at the seams, of the adjoints of their inverses, or of
the unitary steps. Then all errors are at most `(1 + e₁) (1 + e₂) - 1`. -/
theorem norm_full_errors_le {m : List (Gate V q)} {e₁ e₂ : ℝ}
    (h₁ : ∀ Y ∈ [(T.patch k).E, (T.patch k).Einv, (T.patch k).Eᴴ, (T.patch k).Einvᴴ, (T.patch k).Z,
      (T.patch k).Zᴴ], ‖ginv m * (Y - 1) * gprod m‖ ≤ e₁)
    (h₂ : ∀ s ∈ [(T.patch k).rightGates, (T.patch k).rightGatesAdj, (T.patch k).leftGates],
      ∀ Y ∈ [(P.withOps (T.base k)).errorOf (R₀.gate (T.base k)),
        (P.withOps (T.base k)).errorOfInv (R₀.gate (T.base k)),
        ((P.withOps (T.base k)).errorOf (R₀.gate (T.base k)))ᴴ,
        ((P.withOps (T.base k)).errorOfInv (R₀.gate (T.base k)))ᴴ,
        (P.withOps (T.base k)).Z, (P.withOps (T.base k)).Zᴴ],
      ‖ginv (s ++ m) * (Y - 1) * gprod (s ++ m)‖ ≤ e₂) :
    ∀ Y ∈ [P.fullE T R₀ k, P.fullEinv T R₀ k, (P.fullE T R₀ k)ᴴ, (P.fullEinv T R₀ k)ᴴ, P.fullZ T k,
      (P.fullZ T k)ᴴ], ‖ginv m * (Y - 1) * gprod m‖ ≤ (1 + e₁) * (1 + e₂) - 1 :=
  norm_seam_errors_le h₁
    (fun Y hY => h₂ _ (by simp) Y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY ⊢; tauto))
    (fun Y hY => h₂ _ (by simp) Y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY ⊢; tauto))
    fun Y hY => h₂ _ (by simp) Y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY ⊢; tauto)

end Patchwork

/-! ### Two rules that agree in a set -/

/-- **Two rules agree in `W`.** The layouts agree in `W`, see `Layout.SameIn`, and at an anchor with region in
`W` the two rules give the same gate if they get the same operators. Away from `W` the rules and their
schedules can be different. -/
structure GateRule.SameIn {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
    {σ σ' : Schedule V ι} (R : GateRule σ q) (R' : GateRule σ' q) (W : Finset V) : Prop where
  layout : R.toLayout.SameIn R'.toLayout W
  gate : ∀ a ∈ σ.order, R.Ω a ⊆ W → ∀ (k : σ.Ops q) (m : σ'.Ops q), (∀ c ∈ R.data a, m c = k c) →
    (R'.gate m a).op = (R.gate k a).op

/-- Two layouts that agree in `W` have the same zones in `W`. -/
theorem Schedule.Layout.SameIn.zone_eq {V ι : Type*} [DecidableEq ι] [DecidableEq V] {σ σ' : Schedule V ι}
    {Λ : σ.Layout} {Λ' : σ'.Layout} {W : Finset V} {C : Finset ι} (h : Λ.SameIn Λ' W) (hz : Λ.zone C ⊆ W)
    (hz' : ∀ a ∈ σ'.order, Λ'.Affected C a → Λ'.Ω a ⊆ W) : Λ'.zone C = Λ.zone C := by
  rw [Layout.zone, h.reach_eq hz hz']
  exact suppUnion_congr fun a ha => h.region a (Layout.mem_order_of_mem_reach ha)
    (Layout.near_of_subset (Layout.mem_order_of_mem_reach ha) ((Layout.region_subset_zone ha).trans hz))

/-- The steps of two patchworks that agree in `W` are rules that agree in `W`. -/
theorem Patchwork.SameIn.rule {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
    {P Q : Patchwork V q ι} {W : Finset V} (h : P.SameIn Q W) {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    (P.rule hν).SameIn (Q.rule hν) W := ⟨h.layout, h.gate hν⟩

namespace GateRule

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ σ' : Schedule V ι}
  {L R : GateRule σ q} {L' R' : GateRule σ' q} {W : Finset V} {C : Finset ι} {k : σ.Ops q} {m : σ'.Ops q}

theorem SameIn.refl (R : GateRule σ q) (W : Finset V) : R.SameIn R W where
  layout := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  gate a ha _ k m h := R.gate_congr k m a ha h

/-- **Equal data near a cut give equal ratios.** The rules agree in `W`, which contains the zone of the cut in
the first schedule and the regions of the affected anchors in the second one, see
`Layout.SameIn.affected_subset`. The operators agree for all atoms with supports in `W`. -/
theorem SameIn.ratio_eq (h : R.SameIn R' W) (hz : R.zone C ⊆ W)
    (hz' : ∀ a ∈ σ'.order, R'.Affected C a → R'.Ω a ⊆ W)
    (hk : ∀ c ∈ σ.atoms, σ.S c ⊆ W → m c = k c) :
    R'.reach C = R.reach C ∧ R'.zone C = R.zone C ∧ R'.ratio (m.cut C) m = R.ratio (k.cut C) k := by
  have hW : ∀ a ∈ R.reach C, R.Ω a ⊆ W := fun a ha => (Layout.region_subset_zone ha).trans hz
  have hkd : ∀ a ∈ R.reach C, ∀ c ∈ R.data a, m c = k c := fun a ha c hc => by
    have h1 := Layout.mem_order_of_mem_reach ha
    exact hk c (R.data_atoms a h1 c hc) ((R.data_subset a h1 c hc).trans (hW a ha))
  obtain ⟨h1, h2⟩ := ratio_eq_of_sameIn (k := k) (m := m) h.layout hz hz'
    (fun a ha => h.gate a (Layout.mem_order_of_mem_reach ha) (hW a ha) k m (hkd a ha))
    fun a ha => h.gate a (Layout.mem_order_of_mem_reach ha) (hW a ha) _ _ fun c hc =>
      Ops.cut_apply_congr (hkd a ha c hc) C
  exact ⟨h1, h.layout.zone_eq hz hz', h2⟩

/-- The amplitude depends on the operators of the atoms only. -/
theorem amp_congr_ops {k k' : σ.Ops q} (h : ∀ a ∈ σ.atoms, k' a = k a) : L.amp R k' = L.amp R k := by
  have key : ∀ H : GateRule σ q, H.prod k' = H.prod k := fun H =>
    gprod_map_congr fun a ha => H.gate_congr k k' a ha fun c hc => h c (H.data_atoms a ha c hc)
  have hS : k'.S₀ = k.S₀ :=
    congrArg gibbsRoot (Ops.K₀_congr fun a ha => h a (mem_atoms_of_mem_root ha))
  rw [amp, amp, key, key, hS]

/-- **Equal data in a piece give equal amplitudes.** The atoms with `A a` form a piece in the first schedule,
and those with `B a` in the second. The rules agree in `W`, the regions of the anchors of the piece lie in
`W`, and the operators of the atoms in `W` agree. -/
theorem SameIn.amp_keep_eq (hL : L.SameIn L' W) (hR : R.SameIn R' W) {A B : ι → Prop} [DecidablePred A]
    [DecidablePred B] (hr : σ'.root.filter B = σ.root.filter A)
    (hk : ∀ c ∈ σ.atoms, σ.S c ⊆ W → (B c ↔ A c) ∧ m c = k c) (hA₀ : ∀ a ∈ σ.root, A a → σ.S a ⊆ W)
    (hA : ∀ a ∈ σ.order, A a → L.Ω a ⊆ W ∧ R.Ω a ⊆ W) (hB : ∀ a ∈ σ'.order, B a → σ'.S a ⊆ W) :
    L'.amp R' (m.keep B) = L.amp R (k.keep A) := by
  have key : ∀ {H : GateRule σ q} {H' : GateRule σ' q}, H.SameIn H' W →
      (∀ a ∈ σ.order, A a → H.Ω a ⊆ W) → ∀ a ∈ σ.order, A a →
        (H'.gate (m.keep B) a).op = (H.gate (k.keep A) a).op := fun {H H'} h hW a ha hAa =>
    h.gate a ha (hW a ha hAa) _ _ fun c hc => by
      obtain ⟨h1, h2⟩ := hk c (H.data_atoms a ha c hc) ((H.data_subset a ha c hc).trans (hW a ha hAa))
      by_cases h3 : A c
      · rw [Ops.keep_of_pos h3, Ops.keep_of_pos (h1.mpr h3), h2]
      · rw [Ops.keep_of_neg h3, Ops.keep_of_neg fun h => h3 (h1.mp h)]
  refine amp_keep_congr hr ?_ (fun a ha hAa => (hk a (mem_atoms_of_mem_root ha) (hA₀ a ha hAa)).2)
    (key hL fun a ha hAa => (hA a ha hAa).1) (key hR fun a ha hAa => (hA a ha hAa).2)
  -- the anchors of the piece can be selected from the common list of the anchors near `W`
  have e1 : (σ'.order.filter fun a => B a) =
      (σ'.order.filter fun a => R'.toLayout.Near W a).filter fun a => B a := by
    rw [List.filter_filter]
    refine List.filter_congr fun a ha => ?_
    by_cases h : B a
    · simp [h, show R'.toLayout.Near W a from Or.inr (hB a ha h)]
    · simp [h]
  have e2 : (σ.order.filter fun a => A a) =
      (σ.order.filter fun a => R.toLayout.Near W a).filter fun a => A a := by
    rw [List.filter_filter]
    refine List.filter_congr fun a ha => ?_
    by_cases h : A a
    · simp [h, Layout.near_of_subset (Λ := R.toLayout) ha (hA a ha h).2]
    · simp [h]
  rw [e1, e2, hR.layout.order]
  refine List.filter_congr fun a ha => ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
  have h2 : R.toLayout.Near W a := by simpa using h2
  have h3 := hR.layout.near.mpr ⟨h1, h2⟩
  rw [decide_eq_decide]
  constructor
  · intro hBa
    have h4 := ((hR.layout.data a h1 h2 a).mp ⟨R'.self_mem a h3.1, hB a h3.1 hBa⟩).2
    exact (hk a (mem_atoms_of_mem_order h1) h4).1.mp hBa
  · intro hAa
    have h4 := (R.toLayout.subset h1).trans (hA a h1 hAa).2
    exact (hk a (mem_atoms_of_mem_order h1) h4).1.mpr hAa

end GateRule

/-! ### Agreement of rules with seams -/

namespace Schedule.Seams

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι]
  {σ₀ σ₀' : Schedule V ι} {T : σ₀.Seams} {T' : σ₀'.Seams} {W : Finset V} {C : Finset ι}

variable {R₀ : GateRule σ₀ q} {R₀' : GateRule σ₀' q} {F : GateRule T.top q} {F' : GateRule T'.top q}

/-- **Two rules with seams agree in `W`** if the rules of the bases agree in `W`, the rules of the seams agree
in `W`, and the same atoms of the base near `W` are replaced by new atoms. -/
theorem sameIn_glue (h₀ : R₀.SameIn R₀' W) (h₁ : F.SameIn F' W)
    (hO : ∀ a ∈ σ₀.atoms, a ∈ σ₀.order ∧ R₀.Near W a ∨ σ₀.S a ⊆ W → (T'.Old a ↔ T.Old a)) :
    (T.glue R₀ F).SameIn (T'.glue R₀' F') W := by
  -- the position of an anchor near `W` in the second schedule
  have hs : ∀ a ∈ T.seams, F.Near W a → a ∈ T'.seams := fun a ha hN => (h₁.layout.near.mpr ⟨ha, hN⟩).1
  have hb : ∀ a ∈ T.full.order, a ∉ T.seams → R₀.Near W a → a ∈ σ₀'.order ∧ a ∉ T'.seams :=
    fun a ha h hN => by
      obtain ⟨h1, h2⟩ := mem_order_of_notMem ha h
      exact ⟨(h₀.layout.near.mpr ⟨h1, hN⟩).1,
        ((hO a (mem_atoms_of_mem_order h1) (Or.inl ⟨h1, hN⟩)).mpr h2).2⟩
  refine ⟨⟨?_, fun a ha hN => ?_, fun a ha hN c => ?_⟩, fun a ha hW k m hk => ?_⟩
  · change (T'.full.order.filter fun a => (T'.glueLayout R₀'.toLayout F'.toLayout).Near W a) =
      T.full.order.filter fun a => (T.glueLayout R₀.toLayout F.toLayout).Near W a
    rw [filter_near_glue, filter_near_glue, h₀.layout.order]
    congr 1
    · refine List.filter_congr fun a ha => ?_
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      rw [decide_eq_decide]
      exact hO a (mem_atoms_of_mem_order h1) (Or.inl ⟨h1, by simpa using h2⟩)
    · exact h₁.layout.order
  · change (T'.glueLayout R₀'.toLayout F'.toLayout).Ω a = (T.glueLayout R₀.toLayout F.toLayout).Ω a
    by_cases h : a ∈ T.seams
    · have hN := (near_glue_seam h).mp hN
      rw [region_glue_seam h, region_glue_seam (hs a h hN)]
      exact h₁.layout.region a h hN
    · have hN := (near_glue_base h).mp hN
      rw [region_glue_base h, region_glue_base (hb a ha h hN).2]
      exact h₀.layout.region a (mem_order_of_notMem ha h).1 hN
  · change c ∈ (T'.glueLayout R₀'.toLayout F'.toLayout).data a ∧ σ₀'.S c ⊆ W ↔
      c ∈ (T.glueLayout R₀.toLayout F.toLayout).data a ∧ σ₀.S c ⊆ W
    by_cases h : a ∈ T.seams
    · have hN := (near_glue_seam h).mp hN
      rw [data_glue_seam h, data_glue_seam (hs a h hN)]
      exact h₁.layout.data a h hN c
    · have hN := (near_glue_base h).mp hN
      have h1 := (mem_order_of_notMem ha h).1
      have h2 := h₀.layout.data a h1 hN c
      rw [data_glue_base h, data_glue_base (hb a ha h hN).2, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        obtain ⟨h6, h7⟩ := h2.mp ⟨h3, h5⟩
        exact ⟨⟨h6, (hO c (R₀.data_atoms a h1 c h6) (Or.inr h7)).mp h4⟩, h7⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        obtain ⟨h6, h7⟩ := h2.mpr ⟨h3, h5⟩
        exact ⟨⟨h6, (hO c (R₀.data_atoms a h1 c h3) (Or.inr h5)).mpr h4⟩, h7⟩
  · change (T.glueLayout R₀.toLayout F.toLayout).Ω a ⊆ W at hW
    change ∀ c ∈ (T.glueLayout R₀.toLayout F.toLayout).data a, _ at hk
    by_cases h : a ∈ T.seams
    · rw [region_glue_seam h] at hW
      rw [data_glue_seam h] at hk
      have hN : F.Near W a := Layout.near_of_subset (Λ := F.toLayout) h hW
      rw [glue_gate_seam h, glue_gate_seam (hs a h hN)]
      exact h₁.gate a h hW (T.upper k) (T'.upper m) hk
    · rw [region_glue_base h] at hW
      rw [data_glue_base h] at hk
      have h1 := (mem_order_of_notMem ha h).1
      have hN : R₀.Near W a := Layout.near_of_subset (Λ := R₀.toLayout) h1 hW
      rw [glue_gate_base h, glue_gate_base (hb a ha h hN).2]
      refine h₀.gate a h1 hW (T.base k) (T'.base m) fun c hc => ?_
      have h2 := hO c (R₀.data_atoms a h1 c hc) (Or.inr ((R₀.data_subset a h1 c hc).trans hW))
      by_cases h3 : T.Old c
      · rw [base_of_old h3, base_of_old (h2.mpr h3)]
        exact hk c (mem_filter.mpr ⟨hc, h3⟩)
      · rw [base_of_new h3, base_of_new fun h4 => h3 (h2.mp h4)]

/-- **A rule and a rule with seams agree in `W`** if the rules of the bases agree in `W`, no seam is near `W`,
and no atom of the base near `W` is replaced. -/
theorem sameIn_glue_right (h₀ : R₀.SameIn R₀' W) (hs : ∀ a ∈ T'.seams, ¬ F'.Near W a)
    (hO : ∀ a ∈ σ₀.atoms, a ∈ σ₀.order ∧ R₀.Near W a ∨ σ₀.S a ⊆ W → T'.Old a) :
    R₀.SameIn (T'.glue R₀' F') W := by
  have hb : ∀ a ∈ σ₀.order, R₀.Near W a → a ∉ T'.seams := fun a ha hN =>
    (hO a (mem_atoms_of_mem_order ha) (Or.inl ⟨ha, hN⟩)).2
  refine ⟨⟨?_, fun a ha hN => ?_, fun a ha hN c => ?_⟩, fun a ha hW k m hk => ?_⟩
  · change (T'.full.order.filter fun a => (T'.glueLayout R₀'.toLayout F'.toLayout).Near W a) = _
    have e : (T'.seams.filter fun a => F'.toLayout.Near W a) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by simpa using hs a ha
    rw [filter_near_glue, h₀.layout.order, e, List.append_nil]
    refine List.filter_eq_self.mpr fun a ha => ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact decide_eq_true (hO a (mem_atoms_of_mem_order h1) (Or.inl ⟨h1, by simpa using h2⟩))
  · change (T'.glueLayout R₀'.toLayout F'.toLayout).Ω a = _
    rw [region_glue_base (hb a ha hN)]
    exact h₀.layout.region a ha hN
  · change c ∈ (T'.glueLayout R₀'.toLayout F'.toLayout).data a ∧ σ₀'.S c ⊆ W ↔ _
    have h2 := h₀.layout.data a ha hN c
    rw [data_glue_base (hb a ha hN), mem_filter]
    constructor
    · rintro ⟨⟨h3, -⟩, h5⟩
      exact h2.mp ⟨h3, h5⟩
    · intro h3
      obtain ⟨h6, h7⟩ := h2.mpr h3
      exact ⟨⟨h6, hO c (R₀.data_atoms a ha c h3.1) (Or.inr h3.2)⟩, h7⟩
  · have hN : R₀.Near W a := Layout.near_of_subset (Λ := R₀.toLayout) ha hW
    rw [glue_gate_base (hb a ha hN)]
    refine h₀.gate a ha hW k (T'.base m) fun c hc => ?_
    rw [base_of_old (hO c (R₀.data_atoms a ha c hc) (Or.inr ((R₀.data_subset a ha c hc).trans hW)))]
    exact hk c hc

end Schedule.Seams

namespace Schedule.Seams

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ₀ : Schedule V ι}
  {T T' : σ₀.Seams} {W : Finset V} {C : Finset ι} {L₀ R₀ : GateRule σ₀ q} {k : T.full.Ops q}
  {k' : T'.full.Ops q}

/-- **Two choices of new atoms for the same schedule agree in `W`.** The same atoms of the base are replaced,
the further root atoms in `W` are the same, and the seams near `W` are the same, in the same order and with
the same regions. The anchors near `W` are those with a region that meets `W`, in one of the rules `L₀` and
`R₀`. -/
structure SameIn (T T' : σ₀.Seams) (L₀ R₀ : GateRule σ₀ q) (W : Finset V) : Prop where
  old : ∀ a ∈ σ₀.atoms, a ∈ σ₀.order ∧ (L₀.Near W a ∨ R₀.Near W a) ∨ σ₀.S a ⊆ W → (T'.Old a ↔ T.Old a)
  extra : ∀ a, σ₀.S a ⊆ W → (a ∈ T'.extra ↔ a ∈ T.extra)
  seams : (T'.seams.filter fun a => T'.seamLayout.Near W a) = T.seams.filter fun a => T.seamLayout.Near W a
  region : ∀ a ∈ T.seams, T.seamLayout.Near W a → T'.Ω a = T.Ω a

/-- The patchworks of the seams agree in `W` if the operators of all atoms with supports in `W` agree. -/
theorem SameIn.patch (h : T.SameIn T' L₀ R₀ W) (hk : ∀ a ∈ T.full.atoms, σ₀.S a ⊆ W → k' a = k a) :
    (T.patch k).SameIn (T'.patch k') W where
  root := by
    ext a
    change a ∈ (σ₀.atoms.filter T'.Old ∪ T'.extra).filter (fun a => σ₀.S a ⊆ W) ↔
      a ∈ (σ₀.atoms.filter T.Old ∪ T.extra).filter fun a => σ₀.S a ⊆ W
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
      · exact ⟨Or.inl ⟨h1, (h.old a h1 (Or.inr h3)).mp h2⟩, h3⟩
      · exact ⟨Or.inr ((h.extra a h3).mp h1), h3⟩
    · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
      · exact ⟨Or.inl ⟨h1, (h.old a h1 (Or.inr h3)).mpr h2⟩, h3⟩
      · exact ⟨Or.inr ((h.extra a h3).mpr h1), h3⟩
  order := h.seams
  supp_root _ _ _ := rfl
  supp_order _ _ _ := rfl
  region := h.region
  op a ha haW := hk a (by rw [atoms_full]; exact ha) haW

/-- The rules of the two full schedules agree in `W`. -/
theorem SameIn.rules (h : T.SameIn T' L₀ R₀ W) (hk : ∀ a ∈ T.full.atoms, σ₀.S a ⊆ W → k' a = k a) :
    (T.left L₀).SameIn (T'.left L₀) W ∧ (T.right R₀).SameIn (T'.right R₀) W := by
  have hP := h.patch hk
  exact ⟨sameIn_glue (GateRule.SameIn.refl L₀ W) (hP.rule rapid_A) fun a ha h2 =>
      h.old a ha (h2.imp_left fun h3 => ⟨h3.1, Or.inl h3.2⟩),
    sameIn_glue (GateRule.SameIn.refl R₀ W) (hP.rule rapid_F) fun a ha h2 =>
      h.old a ha (h2.imp_left fun h3 => ⟨h3.1, Or.inr h3.2⟩)⟩

/-- **Different interiors, equal data near the cut.** Two choices of new atoms for the same schedule and the
same rules agree in `W`, and the operators of the atoms with supports in `W` agree. The set `W` contains the
zones of the cut `C` for the first choice, and the atoms in `C` have nonempty supports in `W`. Then the two
ratios for the cut are the same. -/
theorem SameIn.ratio_eq (h : T.SameIn T' L₀ R₀ W) (hk : ∀ a ∈ T.full.atoms, σ₀.S a ⊆ W → k' a = k a)
    (hL : (T.left L₀).zone C ⊆ W) (hR : (T.right R₀).zone C ⊆ W)
    (hC : ∀ c ∈ C, c ∈ T'.full.atoms → (σ₀.S c).Nonempty ∧ σ₀.S c ⊆ W) :
    (T'.left L₀).ratio (k'.cut C) k' = (T.left L₀).ratio (k.cut C) k ∧
      (T'.right R₀).ratio (k'.cut C) k' = (T.right R₀).ratio (k.cut C) k := by
  obtain ⟨h1, h2⟩ := h.rules hk
  exact ⟨(h1.ratio_eq hL (h1.layout.affected_subset hL hC) hk).2.2,
    (h2.ratio_eq hR (h2.layout.affected_subset hR hC) hk).2.2⟩

/-- **A piece depends only on its own data.** Two choices of new atoms agree in `W`, and so do the operators.
The atoms with `A a` form a piece for the first choice, and those with `B a` for the second. They are the same
in `W`, and `W` contains the regions of their anchors. Then the two pieces have the same amplitude. In a
replaced amplitude this applies to the part in one disk, if the other disks are changed. -/
theorem SameIn.amp_keep_eq (h : T.SameIn T' L₀ R₀ W) {A B : ι → Prop} [DecidablePred A] [DecidablePred B]
    (hk : ∀ a ∈ T.full.atoms, σ₀.S a ⊆ W → k' a = k a)
    (hAB : ∀ a ∈ T.full.atoms, σ₀.S a ⊆ W → (B a ↔ A a))
    (hA₀ : ∀ a ∈ T.full.root, A a → σ₀.S a ⊆ W)
    (hA : ∀ a ∈ T.full.order, A a → (T.left L₀).Ω a ⊆ W ∧ (T.right R₀).Ω a ⊆ W)
    (hB : ∀ a ∈ T'.full.atoms, B a → σ₀.S a ⊆ W) :
    (T'.left L₀).amp (T'.right R₀) (k'.keep B) = (T.left L₀).amp (T.right R₀) (k.keep A) := by
  obtain ⟨h1, h2⟩ := h.rules hk
  refine h1.amp_keep_eq h2 ?_ (fun c hc hcW => ⟨hAB c hc hcW, hk c hc hcW⟩) hA₀ hA
    fun a ha => hB a (mem_atoms_of_mem_order ha)
  -- the root atoms of the piece
  ext a
  rw [mem_filter, mem_filter]
  have key : σ₀.S a ⊆ W → (a ∈ T'.full.root ↔ a ∈ T.full.root) := fun haW => by
    change a ∈ σ₀.root.filter T'.Old ∪ T'.extra ↔ a ∈ σ₀.root.filter T.Old ∪ T.extra
    rw [mem_union, mem_union, mem_filter, mem_filter, h.extra a haW]
    refine or_congr_left (and_congr_right fun h3 => ?_)
    exact h.old a (mem_atoms_of_mem_root h3) (Or.inr haW)
  constructor
  · rintro ⟨h3, h4⟩
    have haW := hB a (mem_atoms_of_mem_root h3) h4
    have h5 := (key haW).mp h3
    exact ⟨h5, (hAB a (mem_atoms_of_mem_root h5) haW).mp h4⟩
  · rintro ⟨h3, h4⟩
    have haW := hA₀ a h3 h4
    exact ⟨(key haW).mpr h3, (hAB a (mem_atoms_of_mem_root h3) haW).mpr h4⟩

end Schedule.Seams

/-! ### Eq. (251) for nonzero atoms -/

section Cuts
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ : Schedule V ι}
  {L : GateRule σ q} (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) {τ κ : Type*} [DecidableEq κ]
  {Cs : τ → Finset ι} {vs : List τ} {X : κ → Finset V} {β : ι → κ} {js : List κ}
  (hdL : vs.Pairwise fun u v => ∀ a ∈ L.reach (Cs u), a ∉ L.reach (Cs v))
  (hdR : vs.Pairwise fun u v => ∀ a ∈ R.reach (Cs u), a ∉ R.reach (Cs v))
  (hC : ∀ v ∈ vs, Disjoint (Cs v) σ.root) (hjs : js.Nodup)
  (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
  (h : ∀ c ∈ σ.atoms, (∀ v ∈ vs, c ∉ Cs v) → k c ≠ 0 → β c ∈ js ∧ σ.S c ⊆ X (β c))
include hL hdL hdR hC hjs hX h

/-- **Eq. (251) for separated cuts and disjoint pieces**, `(∏ U_v) L = (∏ L_j) ∏ G_v`. This is
`GateRule.exact_cuts` with weaker hypotheses: only the atoms with nonzero operators have to lie in the pieces,
and the cuts have to reach different anchors, see `Layout.notMem_reach_of_disjoint`. -/
theorem GateRule.exact_cuts_of_ne : (vs.map fun v => L.ratio (k.cut (Cs v)) k).prod * L.amp R k =
    (js.map fun j => L.amp R (k.keep fun c => c ∉ suppUnion Cs vs ∧ β c = j)).prod *
      (vs.map fun v => R.ratio (k.cut (Cs v)) k).prod := by
  have h1 : ∀ c ∈ σ.atoms, k.cut (suppUnion Cs vs) c ≠ 0 → β c ∈ js ∧ σ.S c ⊆ X (β c) :=
    fun c hc h0 => by
      have h2 : c ∉ suppUnion Cs vs := fun h2 => h0 (Ops.cut_of_mem h2)
      rw [Ops.cut_of_notMem h2] at h0
      exact h c hc (fun v hv h3 => h2 (mem_suppUnion.mpr ⟨v, hv, h3⟩)) h0
  have h2 := GateRule.amp_eq_prod_keep hjs hX h1 L R
  simp only [Ops.cut, Ops.keep_keep] at h2
  rw [← GateRule.ratio_cut_suppUnion hdL, ← GateRule.ratio_cut_suppUnion hdR, ← h2]
  exact GateRule.exact_cut hL R k (disjoint_suppUnion_left.mpr hC)

/-- **Eq. (251), solved for the amplitude**: `L = (∏ U_v)† (∏ L_j) ∏ G_v`. -/
theorem GateRule.amp_eq_of_cuts : L.amp R k = (vs.map fun v => L.ratio (k.cut (Cs v)) k).prodᴴ *
    (js.map fun j => L.amp R (k.keep fun c => c ∉ suppUnion Cs vs ∧ β c = j)).prod *
      (vs.map fun v => R.ratio (k.cut (Cs v)) k).prod := by
  have h3 := GateRule.exact_cuts_of_ne hL R k hdL hdR hC hjs hX h
  have h4 : (vs.map fun v => L.ratio (k.cut (Cs v)) k).prodᴴ *
      (vs.map fun v => L.ratio (k.cut (Cs v)) k).prod = 1 := by
    rw [← GateRule.ratio_cut_suppUnion hdL]
    exact (hL.ratio_mem (k.cut (suppUnion Cs vs)) k).1
  rw [Matrix.mul_assoc, ← h3, ← Matrix.mul_assoc, h4, Matrix.one_mul]

end Cuts

namespace Schedule.Seams

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*} [DecidableEq ι] {σ₀ : Schedule V ι}
  {T : σ₀.Seams} {L₀ R₀ : GateRule σ₀ q} {F : GateRule T.top q} {k₀ : σ₀.Ops q} {k : T.full.Ops q}
  {C : Finset ι}

/-! ### Comparison with the amplitude of the base -/

/-- **A cut that misses the seams has the ratio of the original amplitude**, if the operators of the two
amplitudes agree for all atoms with supports in the zone. Here `k₀` are the operators of the original
amplitude, and `k` those of the amplitude with seams. -/
theorem ratio_eq_base (h : ∀ a ∈ T.seams, ¬ F.Affected C a ∧ Disjoint (F.Ω a) (R₀.zone C))
    (hk : ∀ c ∈ σ₀.atoms, σ₀.S c ⊆ R₀.zone C → T.base k c = k₀ c) :
    (T.glue R₀ F).ratio (k.cut C) k = R₀.ratio (k₀.cut C) k₀ := by
  rw [ratio_glue_of_miss (fun _ h => Ops.cut_of_notMem h) h, base_cut]
  exact GateRule.ratio_cut_congr fun a ha c hc => by
    have h1 := Layout.mem_order_of_mem_reach ha
    exact hk c (R₀.data_atoms a h1 c hc)
      ((R₀.data_subset a h1 c hc).trans (Layout.region_subset_zone ha))

/-- **An amplitude without new atoms is an amplitude of the base**, for any operators `k₀` of the base that
agree with `k` at the atoms of the base. -/
theorem amp_eq_base_of (hn : ∀ a, a ∈ T.extra ∨ a ∈ T.seams → k a = 0)
    (hk : ∀ a ∈ σ₀.atoms, T.base k a = k₀ a) :
    (T.left L₀).amp (T.right R₀) k = L₀.amp R₀ k₀ := by
  rw [amp_eq_base hn, GateRule.amp_congr_ops hk]

/-- **A piece without new atoms is a piece of the original amplitude.** The atoms with `A a` form the piece in
the replaced amplitude, and those with `B a` in the original one. -/
theorem amp_keep_eq_base {A B : ι → Prop} [DecidablePred A] [DecidablePred B]
    (hn : ∀ a, a ∈ T.extra ∨ a ∈ T.seams → A a → k a = 0)
    (hk : ∀ a ∈ σ₀.atoms, (T.base k).keep A a = k₀.keep B a) :
    (T.left L₀).amp (T.right R₀) (k.keep A) = L₀.amp R₀ (k₀.keep B) := by
  refine amp_eq_base_of (fun a ha => ?_) fun a ha => by rw [base_keep]; exact hk a ha
  by_cases h : A a
  · rw [Ops.keep_of_pos h, hn a ha h]
  · exact Ops.keep_of_neg h

/-- **One replaced region**, Eq. (251). The set `C` consists of the anchors of `σ₀` across the boundary of the
region `X`. All new atoms lie in `X`, the seams are away from the zones of the cut, and the operators of the
replaced amplitude agree with those of the original one in the zones and outside `X`. Then
`U_∂ L' = (L'_X L_Y) G_∂` with the unitary `U_∂`, the matrix `G_∂` and the outer factor `L_Y` of the original
amplitude. The latter satisfies `U_∂ L = (L_X L_Y) G_∂` by `GateRule.exact_cut_two_sides`, so the replacement
changes the inner factor only. -/
theorem exact_cut_replaced (hL : L₀.IsUnitary) (R₀ : GateRule σ₀ q) (k₀ : σ₀.Ops q) (k : T.full.Ops q)
    {X Y : Finset V} (hC : Disjoint C T.full.root) (hXY : Disjoint X Y)
    (h : ∀ c ∈ T.full.atoms, c ∉ C → k c ≠ 0 → σ₀.S c ⊆ X ∨ σ₀.S c ⊆ Y)
    (hnew : ∀ a, a ∈ T.extra ∨ a ∈ T.seams → σ₀.S a ⊆ X)
    (hmiss : ∀ a ∈ T.seams, ¬ T.seamLayout.Affected C a ∧ Disjoint (T.Ω a) (L₀.zone C) ∧
      Disjoint (T.Ω a) (R₀.zone C))
    (hk : ∀ c ∈ σ₀.atoms, σ₀.S c ⊆ L₀.zone C ∨ σ₀.S c ⊆ R₀.zone C → T.base k c = k₀ c)
    (hout : ∀ c ∈ σ₀.atoms, c ∉ C → ¬ σ₀.S c ⊆ X → T.base k c = k₀ c) :
    L₀.ratio (k₀.cut C) k₀ * (T.left L₀).amp (T.right R₀) k =
        (T.left L₀).amp (T.right R₀) (k.inside C X) * L₀.amp R₀ (k₀.outside C X) *
          R₀.ratio (k₀.cut C) k₀ ∧
      SupportedOn X ((T.left L₀).amp (T.right R₀) (k.inside C X)) ∧
      SupportedOn Y (L₀.amp R₀ (k₀.outside C X)) := by
  -- the two pieces of the replaced amplitude, with the labels `true` for `X` and `false` for `Y`
  have hβ : ∀ c ∈ T.full.atoms, k.cut C c ≠ 0 → decide (σ₀.S c ⊆ X) ∈ [true, false] ∧
      σ₀.S c ⊆ (fun b : Bool => cond b X Y) (decide (σ₀.S c ⊆ X)) := fun c hc h0 => by
    have hcC : c ∉ C := fun h1 => h0 (Ops.cut_of_mem h1)
    rw [Ops.cut_of_notMem hcC] at h0
    by_cases h1 : σ₀.S c ⊆ X
    · rw [decide_eq_true h1]; exact ⟨by decide, h1⟩
    · rw [decide_eq_false h1]; exact ⟨by decide, (h c hc hcC h0).resolve_left h1⟩
  have hX : [true, false].Pairwise fun i j => Disjoint ((fun b : Bool => cond b X Y) i)
      ((fun b : Bool => cond b X Y) j) :=
    List.pairwise_cons.mpr ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact hXY,
      List.pairwise_singleton _ _⟩
  have h1 := GateRule.amp_eq_prod_keep (k := k.cut C) (by decide) hX hβ (T.left L₀) (T.right R₀)
  have e1 : ((k.cut C).keep fun c => decide (σ₀.S c ⊆ X) = true) = k.inside C X := by
    rw [Ops.cut, Ops.keep_keep]; exact Ops.keep_congr fun c => by rw [decide_eq_true_eq]; rfl
  have e2 : ((k.cut C).keep fun c => decide (σ₀.S c ⊆ X) = false) = k.outside C X := by
    rw [Ops.cut, Ops.keep_keep]; exact Ops.keep_congr fun c => by rw [decide_eq_false_iff_not]; rfl
  rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton, e1, e2] at h1
  -- the outer piece is the original one
  have h2 : (T.left L₀).amp (T.right R₀) (k.outside C X) = L₀.amp R₀ (k₀.outside C X) :=
    amp_keep_eq_base (fun a ha hA => absurd (hnew a ha) hA.2) fun a ha => by
      change (if a ∉ C ∧ ¬ σ₀.S a ⊆ X then T.base k a else 0) =
        if a ∉ C ∧ ¬ σ₀.S a ⊆ X then k₀ a else 0
      split_ifs with hA
      · exact hout a ha hA.1 hA.2
      · rfl
  have h3 := exact_cut hL R₀ k hC
  rw [left, right, ratio_eq_base (fun a ha => ⟨(hmiss a ha).1, (hmiss a ha).2.1⟩)
      fun c hc h4 => hk c hc (Or.inl h4), ← left, ← right] at h3
  rw [show (T.right R₀).ratio (k.cut C) k = _ from
      ratio_eq_base (fun a ha => ⟨(hmiss a ha).1, (hmiss a ha).2.2⟩)
        fun c hc h4 => hk c hc (Or.inr h4), h1, h2] at h3
  refine ⟨h3, GateRule.supportedOn_amp fun c _ h0 => ?_, GateRule.supportedOn_amp fun c hc h0 => ?_⟩
  · by_contra h4
    exact h0 (if_neg fun h5 => h4 h5.2)
  · have hA : c ∉ C ∧ ¬ σ₀.S c ⊆ X := by
      by_contra h4
      exact h0 (if_neg h4)
    have h4 : T.base k c ≠ 0 := by
      rw [hout c hc hA.1 hA.2]
      exact fun h5 => h0 ((if_pos hA).trans h5)
    have h5 : T.Old c := by
      by_contra h5
      exact h4 (base_of_new h5)
    rw [base_of_old h5] at h4
    exact (h c (mem_full_atoms.mpr (Or.inl ⟨hc, h5⟩)) hA.1 h4).resolve_left hA.2

/-- **The replaced amplitude.** The original amplitude has the operators `k₀`, and the replaced amplitude has
the operators `k` and the seams `T`. The cuts `C v` consist of anchors of `σ₀`. Their zones in the original
amplitude are disjoint, they miss the seams, and the operators agree there. Then
`L' = (∏ U_v)† (∏ L'_j) (∏ G_v)` with the unitaries `U_v` and the matrices `G_v` of the original amplitude. By
`amp_keep_eq_base` a piece `L'_j` without new atoms is a piece of the original amplitude. -/
theorem replaced_amp_eq (hL : L₀.IsUnitary) (R₀ : GateRule σ₀ q) (k₀ : σ₀.Ops q) (k : T.full.Ops q)
    {τ κ : Type*} [DecidableEq κ] {Cs : τ → Finset ι} {vs : List τ} {X : κ → Finset V} {β : ι → κ}
    {js : List κ} (hneL : ∀ a ∈ σ₀.order, (L₀.Ω a).Nonempty) (hneR : ∀ a ∈ σ₀.order, (R₀.Ω a).Nonempty)
    (hdL : vs.Pairwise fun u v => Disjoint (L₀.zone (Cs u)) (L₀.zone (Cs v)))
    (hdR : vs.Pairwise fun u v => Disjoint (R₀.zone (Cs u)) (R₀.zone (Cs v)))
    (hroot : ∀ v ∈ vs, Disjoint (Cs v) T.full.root)
    (hmiss : ∀ v ∈ vs, ∀ a ∈ T.seams, ¬ T.seamLayout.Affected (Cs v) a ∧
      Disjoint (T.Ω a) (L₀.zone (Cs v)) ∧ Disjoint (T.Ω a) (R₀.zone (Cs v)))
    (hk : ∀ v ∈ vs, ∀ c ∈ σ₀.atoms, σ₀.S c ⊆ L₀.zone (Cs v) ∨ σ₀.S c ⊆ R₀.zone (Cs v) →
      T.base k c = k₀ c)
    (hjs : js.Nodup) (hX : js.Pairwise fun i j => Disjoint (X i) (X j))
    (h : ∀ c ∈ T.full.atoms, (∀ v ∈ vs, c ∉ Cs v) → k c ≠ 0 → β c ∈ js ∧ σ₀.S c ⊆ X (β c)) :
    (T.left L₀).amp (T.right R₀) k = (vs.map fun v => L₀.ratio (k₀.cut (Cs v)) k₀).prodᴴ *
      (js.map fun j => (T.left L₀).amp (T.right R₀)
        (k.keep fun c => c ∉ suppUnion Cs vs ∧ β c = j)).prod *
      (vs.map fun v => R₀.ratio (k₀.cut (Cs v)) k₀).prod := by
  -- cuts with disjoint zones reach different anchors
  have key : ∀ {H : GateRule σ₀ q} {F : GateRule T.top q}, (∀ a ∈ σ₀.order, (H.Ω a).Nonempty) →
      (vs.Pairwise fun u v => Disjoint (H.zone (Cs u)) (H.zone (Cs v))) →
      (∀ v ∈ vs, ∀ a ∈ T.seams, ¬ F.Affected (Cs v) a ∧ Disjoint (F.Ω a) (H.zone (Cs v))) →
      vs.Pairwise fun u v => ∀ a ∈ (T.glue H F).reach (Cs u), a ∉ (T.glue H F).reach (Cs v) :=
    fun {H F} hne hd hm => by
      have h1 : ∀ v ∈ vs, ∀ a ∈ (T.glue H F).reach (Cs v), a ∈ σ₀.order ∧ H.Ω a ⊆ H.zone (Cs v) :=
        fun v hv a ha => by
          obtain ⟨e1, -, e3⟩ := glue_of_miss (hm v hv)
          have h2 : a ∈ (H.toLayout.sub T.Old).reach (Cs v) := by rw [← e1]; exact ha
          obtain ⟨h3, h4⟩ := mem_sub_order.mp (Layout.mem_order_of_mem_reach h2)
          have h5 : (T.glueLayout H.toLayout F.toLayout).Ω a ⊆ H.zone (Cs v) :=
            (Layout.region_subset_zone ha).trans e3
          rw [region_glue_base h4.2] at h5
          exact ⟨h3, h5⟩
      refine List.Pairwise.imp_of_mem (fun {u v} hu hv hd a ha ha' => ?_) hd
      obtain ⟨h2, h3⟩ := h1 u hu a ha
      obtain ⟨x, hx⟩ := hne a h2
      exact Finset.disjoint_left.mp hd (h3 hx) ((h1 v hv a ha').2 hx)
  have e1 : (vs.map fun v => (T.left L₀).ratio (k.cut (Cs v)) k) =
      vs.map fun v => L₀.ratio (k₀.cut (Cs v)) k₀ := List.map_congr_left fun v hv =>
    ratio_eq_base (fun a ha => ⟨(hmiss v hv a ha).1, (hmiss v hv a ha).2.1⟩)
      fun c hc h1 => hk v hv c hc (Or.inl h1)
  have e2 : (vs.map fun v => (T.right R₀).ratio (k.cut (Cs v)) k) =
      vs.map fun v => R₀.ratio (k₀.cut (Cs v)) k₀ := List.map_congr_left fun v hv =>
    ratio_eq_base (fun a ha => ⟨(hmiss v hv a ha).1, (hmiss v hv a ha).2.2⟩)
      fun c hc h1 => hk v hv c hc (Or.inr h1)
  rw [← e1, ← e2]
  exact GateRule.amp_eq_of_cuts (left_isUnitary hL) (T.right R₀) k
    (key hneL hdL fun v hv a ha => ⟨(hmiss v hv a ha).1, (hmiss v hv a ha).2.1⟩)
    (key hneR hdR fun v hv a ha => ⟨(hmiss v hv a ha).1, (hmiss v hv a ha).2.2⟩)
    hroot hjs hX h

end Schedule.Seams

/-! ### Tensor factors -/

/-- **The tensor factors of a replaced amplitude are regular.** Keep the atoms with `A c`, and let all of them
with nonzero operators lie in `X`. Then the amplitude and its errors in Eq. (249) act in `X`. The bounds are
`Patchwork.norm_full_errors_le` for `k.keep A` in place of `k`. -/
theorem Patchwork.full_regular_piece {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*}
    [DecidableEq ι] {P : Patchwork V q ι} {T : P.toSchedule.Seams} {R₀ : GateRule P.toSchedule q}
    {k : T.full.Ops q} {X₀ X₁ X : Finset V} (h : T.Fits k X₀ X₁) {A : ι → Prop} [DecidablePred A]
    (hA : ∀ c ∈ T.full.atoms, A c → k c ≠ 0 → P.S c ⊆ X) :
    (T.left (P.rule rapid_A)).amp (T.right R₀) (k.keep A) =
        P.fullZ T (k.keep A) * gibbsRoot (k.keep A).K * P.fullE T R₀ (k.keep A) ∧
      SupportedOn X ((T.left (P.rule rapid_A)).amp (T.right R₀) (k.keep A)) ∧
      SupportedOn X (P.fullZ T (k.keep A)) ∧ SupportedOn X (P.fullE T R₀ (k.keep A)) ∧
      SupportedOn X (P.fullEinv T R₀ (k.keep A)) := by
  have h1 : ∀ c ∈ T.full.atoms, k.keep A c ≠ 0 → P.S c ⊆ X := fun c hc h0 => by
    by_cases h2 : A c
    · rw [Ops.keep_of_pos h2] at h0; exact hA c hc h2 h0
    · exact absurd (Ops.keep_of_neg h2) h0
  exact ⟨full_regular (h.keep A), GateRule.supportedOn_amp h1, supportedOn_full h1⟩

end GibbsDepth
