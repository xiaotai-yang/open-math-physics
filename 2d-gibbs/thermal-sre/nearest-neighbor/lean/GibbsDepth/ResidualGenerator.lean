import GibbsDepth.ProductFormula
import GibbsDepth.GateBlocks

/-!
# The residual generator of a product formula for local terms

Let `K = ∑_i h_i` be a sum of Hermitian local terms on a finite set of spins. The labels `i` have a
colouring such that terms of one colour have disjoint supports, and `K_γ` is the sum of the terms of the
colour `γ`. For Suzuki's formula `S(s) = ∏_f exp (i s c_f K_{γ_f})` of order `2 k + 2` this file gives the
exact factorization `exp (i s K) = S(s) W(s)` with `W' = i R(s) W`, and it expands the residual generator
`R(s)` into local terms.

**Objects.**
* `TermLabels V ι Λ`: labels with supports and with a colouring. They do not depend on a Hamiltonian.
  `TermLabels.Terms h b`: Hermitian terms on these supports with strength at most `b` at every site.
* `TermLabels.reach l Z`: the cone of `Z` for the stages `l`.
* `TermLabels.frame h l s` is `S(s)`, and `TermLabels.drift h l K s` is `W(s) = S(s)† exp (i s K)`.
* `TermLabels.resid h k i m` is the coefficient `R_i^[m]`, and `TermLabels.residual h k s` is `R(s)`.
  `TermLabels.frameCoeff h l Z A m` is the Taylor coefficient of `S(s)† A S(s)` of order `m`.
* `torusLabels L r₀`: the labels on the torus. The number of colours `numColors r₀` depends only on `r₀`.

**Results**, for a family `h` of terms.
* `Terms.exp_eq_frame_mul_drift`, `Terms.drift_zero`, `Terms.hasDerivAt_drift`: the factorization. With
  one more term `w P` the generator is `R(s) + w S(s)† P S(s)`, and `S(s)` does not change:
  `Terms.hasDerivAt_drift_add`.
* `Terms.hasSum_residual`: `R(s) = ∑_{i, m} s^m R_i^[m]`. The orders below `2 k + 2` cancel only in the
  sum over the labels (`Terms.sum_residCoeff_eq_zero`), and they are deleted in every `R_i^[m]`.
* `Terms.supportedOn_resid`, `Terms.isHermitian_resid`, `Terms.norm_resid_le`: `R_i^[m]` is a Hermitian
  operator on the cone of the support of `i`, with norm at most `C b (C b)^m / m!`.
* `resid_congr`, `frameCoeff_congr`: the coefficients depend only on the terms in the cone.
* `Terms.gprod_frameGates`, `Terms.cone_frameGates`: `S(s)` as a list of local unitary gates.
* `torusLabels.terms`: the terms of an interaction, or a part of them. `torusLabels.reach_subset`: the
  cones.

The coefficients are defined by power series that contain only the terms in the cone, so locality holds by
definition. The bounds are those of products of exponential series.
-/

noncomputable section
open Matrix Finset GibbsDepth.ProductFormula
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

universe u v

/-- Labels of local terms with a colouring. The supports of different labels of one colour are disjoint. -/
structure TermLabels (V ι : Type*) (Λ : ℕ) where
  supp : ι → Finset V
  color : ι → Fin Λ
  disjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (supp i) (supp j)

namespace TermLabels

/-! ### Cones -/

section Cones
variable {V ι : Type*} [DecidableEq V] [Fintype ι] {Λ : ℕ} (G : TermLabels V ι Λ)

/-- The set `Z` and all supports of the colour `γ` that meet it. -/
def grow (γ : Fin Λ) (Z : Finset V) : Finset V :=
  Z ∪ ({i | G.color i = γ ∧ ¬ Disjoint (G.supp i) Z} : Finset ι).biUnion G.supp

/-- The cone of `Z` for the stages `l`, which are read from the first one. -/
def reach : Stages Λ → Finset V → Finset V
  | [], Z => Z
  | f :: l, Z => reach l (G.grow f.1 Z)

variable {G} {γ : Fin Λ} {Z Z' : Finset V} {i : ι}

theorem mem_grow {x : V} : x ∈ G.grow γ Z ↔
    x ∈ Z ∨ ∃ i, G.color i = γ ∧ ¬ Disjoint (G.supp i) Z ∧ x ∈ G.supp i := by
  simp only [grow, mem_union, mem_biUnion, mem_filter_univ, and_assoc]

theorem subset_grow (γ : Fin Λ) (Z : Finset V) : Z ⊆ G.grow γ Z := subset_union_left

theorem supp_subset_grow (hi : ¬ Disjoint (G.supp i) Z) : G.supp i ⊆ G.grow (G.color i) Z := fun _ hx =>
  mem_grow.mpr (Or.inr ⟨i, rfl, hi, hx⟩)

theorem grow_mono (γ : Fin Λ) (h : Z ⊆ Z') : G.grow γ Z ⊆ G.grow γ Z' := fun x hx => by
  rcases mem_grow.mp hx with hx | ⟨i, h1, h2, h3⟩
  · exact mem_grow.mpr (Or.inl (h hx))
  · exact mem_grow.mpr (Or.inr ⟨i, h1, fun hd => h2 (hd.mono_right h), h3⟩)

theorem grow_empty (γ : Fin Λ) : G.grow γ ∅ = ∅ := by
  ext x
  simp [mem_grow]

@[simp] theorem reach_nil : G.reach [] Z = Z := rfl

@[simp] theorem reach_cons (f : Fin Λ × ℝ) (l : Stages Λ) :
    G.reach (f :: l) Z = G.reach l (G.grow f.1 Z) := rfl

theorem reach_append (l₁ l₂ : Stages Λ) (Z : Finset V) :
    G.reach (l₁ ++ l₂) Z = G.reach l₂ (G.reach l₁ Z) := by
  induction l₁ generalizing Z with
  | nil => rfl
  | cons f l₁ ih => exact ih _

theorem reach_mono (l : Stages Λ) (h : Z ⊆ Z') : G.reach l Z ⊆ G.reach l Z' := by
  induction l generalizing Z Z' with
  | nil => exact h
  | cons f l ih => exact ih (grow_mono f.1 h)

theorem subset_reach (l : Stages Λ) (Z : Finset V) : Z ⊆ G.reach l Z := by
  induction l generalizing Z with
  | nil => exact Subset.rfl
  | cons f l ih => exact (subset_grow f.1 Z).trans (ih _)

theorem reach_subset_reach_cons (f : Fin Λ × ℝ) (l : Stages Λ) (Z : Finset V) :
    G.reach l Z ⊆ G.reach (f :: l) Z := reach_mono l (subset_grow f.1 Z)

theorem reach_empty (l : Stages Λ) : G.reach l ∅ = ∅ := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [reach_cons, grow_empty, ih]

/-- The cone depends only on the colours of the stages. -/
theorem reach_scale (c : ℝ) (l : Stages Λ) (Z : Finset V) : G.reach (l.scale c) Z = G.reach l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons f l ih => exact ih _

/-- If all supports have at most `n` sites, then one stage increases a set at most by the factor `n + 1`. -/
theorem card_grow_le {n : ℕ} (hn : ∀ i, #(G.supp i) ≤ n) (γ : Fin Λ) (Z : Finset V) :
    #(G.grow γ Z) ≤ (n + 1) * #Z := by
  classical
  have h1 : #({i | G.color i = γ ∧ ¬ Disjoint (G.supp i) Z} : Finset ι) ≤ #Z := by
    have h : ({i | G.color i = γ ∧ ¬ Disjoint (G.supp i) Z} : Finset ι) ⊆
        Z.biUnion fun x => {i | G.color i = γ ∧ x ∈ G.supp i} := fun i hi => by
      obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h2
      exact mem_biUnion.mpr ⟨x, hx', mem_filter.mpr ⟨mem_univ i, h1, hx⟩⟩
    refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ 1 fun x _ => ?_).trans_eq (mul_one _))
    refine card_le_one.mpr fun i hi j hj => by_contra fun hne => ?_
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    exact disjoint_left.mp (G.disjoint i j hne (hi.1.trans hj.1.symm)) hi.2 hj.2
  have h2 : #(({i | G.color i = γ ∧ ¬ Disjoint (G.supp i) Z} : Finset ι).biUnion G.supp) ≤ #Z * n :=
    (card_biUnion_le_card_mul _ _ _ fun i _ => hn i).trans (Nat.mul_le_mul_right n h1)
  calc #(G.grow γ Z) ≤ #Z + #Z * n := (card_union_le _ _).trans (Nat.add_le_add_left h2 _)
    _ = _ := by ring

theorem card_reach_le {n : ℕ} (hn : ∀ i, #(G.supp i) ≤ n) (l : Stages Λ) (Z : Finset V) :
    #(G.reach l Z) ≤ (n + 1) ^ l.length * #Z := by
  induction l generalizing Z with
  | nil => simp
  | cons f l ih =>
    refine (ih _).trans ((Nat.mul_le_mul_left _ (card_grow_le hn f.1 Z)).trans_eq ?_)
    rw [List.length_cons, pow_succ]
    ring

end Cones

/-! ### Families of terms -/

section Terms
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} (G : TermLabels V ι Λ)

/-- Hermitian local terms with these supports and with strength at most `b` at every site. -/
structure Terms (h : ι → Op V q) (b : ℝ) : Prop where
  hermitian : ∀ i, (h i).IsHermitian
  support : ∀ i, SupportedOn (G.supp i) (h i)
  strength : ∀ x, ∑ i with x ∈ G.supp i, ‖h i‖ ≤ b

omit [Fintype V] [DecidableEq V] in
/-- The terms of one colour. -/
def layer (h : ι → Op V q) (γ : Fin Λ) : Op V q := ∑ i with G.color i = γ, h i

omit [Fintype V] in
/-- The terms of the colour `γ` that meet `Z`. -/
def layerAt (h : ι → Op V q) (γ : Fin Λ) (Z : Finset V) : Op V q :=
  ∑ i with G.color i = γ ∧ ¬ Disjoint (G.supp i) Z, h i

/-- The product formula `S(s) = ∏_f exp (i s c_f K_f)`. The stages `f` have the colour `f.1` and the
coefficient `f.2`. -/
def frame (h : ι → Op V q) (l : Stages Λ) (s : ℝ) : Op V q :=
  (l.map fun f => NormedSpace.exp ((Complex.I * ((f.2 * s : ℝ) : ℂ)) • G.layer h f.1)).prod

/-- The rest `W(s) = S(s)† exp (i s K)`. -/
def drift (h : ι → Op V q) (l : Stages Λ) (K : Op V q) (s : ℝ) : Op V q :=
  (G.frame h l s)ᴴ * NormedSpace.exp ((Complex.I * s) • K)

/-- The power series of `s ↦ S(s)† A(s) S(s)` for coefficients on `Z`. The stages are read from the first one,
and only the terms that meet the cone of `Z` are used. -/
def conjS (h : ι → Op V q) : Stages Λ → Finset V → PowerSeries (Op V q) → PowerSeries (Op V q)
  | [], _, F => F
  | f :: l, Z, F => conjS h l (G.grow f.1 Z)
      (expS (-((Complex.I * f.2) • G.layerAt h f.1 Z)) * F * expS ((Complex.I * f.2) • G.layerAt h f.1 Z))

/-- The series of `∑_f c_f Q_f(s)† h_i Q_f(s)`, over the stages `f` with the colour of `i`. Here `Q_f` is the
product of the stages after `f`. -/
def stageS (h : ι → Op V q) : Stages Λ → ι → PowerSeries (Op V q)
  | [], _ => 0
  | f :: l, i => (if G.color i = f.1 then (f.2 : ℂ) • G.conjS h l (G.supp i) (PowerSeries.C (h i)) else 0) +
      stageS h l i

/-- The Taylor coefficient of `s ↦ S(s)† A S(s)`, for `A` on `Z`. Only the terms in the cone of `Z` are
used. -/
def frameCoeff (h : ι → Op V q) (l : Stages Λ) (Z : Finset V) (A : Op V q) (m : ℕ) : Op V q :=
  PowerSeries.coeff m (G.conjS h l Z (PowerSeries.C A))

/-- The Taylor coefficient of the contribution of the label `i` to the residual generator,
`S(s)† h_i S(s) - ∑_f c_f Q_f(s)† h_i Q_f(s)`. -/
def residCoeff (h : ι → Op V q) (l : Stages Λ) (i : ι) (m : ℕ) : Op V q :=
  G.frameCoeff h l (G.supp i) (h i) m - PowerSeries.coeff m (G.stageS h l i)

/-- The coefficients of the residual generator without the orders that cancel in the sum over the labels. -/
def resid (h : ι → Op V q) (k : ℕ) (i : ι) (m : ℕ) : Op V q :=
  if m < 2 * k + 2 then 0 else G.residCoeff h (suzuki Λ k) i m

/-- The residual generator `R(s) = ∑_{i, m} s^m R_i^[m]`. -/
def residual (h : ι → Op V q) (k : ℕ) (s : ℝ) : Op V q :=
  ∑' e : ι × ℕ, (s : ℂ) ^ e.2 • G.resid h k e.1 e.2

variable {G} {h h' : ι → Op V q} {b : ℝ} {l : Stages Λ} {Z S : Finset V} {A P : Op V q} {i : ι} {k m N : ℕ}
  {γ : Fin Λ} {F : PowerSeries (Op V q)}

/-! #### Layers -/

theorem Terms.norm_le (hh : G.Terms h b) (hi : (G.supp i).Nonempty) : ‖h i‖ ≤ b := by
  obtain ⟨x, hx⟩ := hi
  exact (single_le_sum (f := fun j => ‖h j‖) (fun j _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ i, hx⟩)).trans (hh.strength x)

theorem Terms.sum_norm_le (hh : G.Terms h b) (Z : Finset V) :
    ∑ i with ¬ Disjoint (G.supp i) Z, ‖h i‖ ≤ #Z * b := by
  have h1 : ∑ i with ¬ Disjoint (G.supp i) Z, ‖h i‖ ≤ ∑ i, ∑ x ∈ Z, if x ∈ G.supp i then ‖h i‖ else 0 := by
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    have h0 : ∀ x ∈ Z, 0 ≤ if x ∈ G.supp i then ‖h i‖ else 0 := fun x _ => by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    by_cases hi : Disjoint (G.supp i) Z
    · rw [if_neg (not_not.mpr hi)]
      exact sum_nonneg h0
    · rw [if_pos hi]
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hi
      refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ G.supp i then ‖h i‖ else 0) h0 hx')
      simp only [if_pos hx, le_refl]
  refine h1.trans ?_
  rw [sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [← sum_filter]
  exact hh.strength x

theorem Terms.norm_layerAt_le (hh : G.Terms h b) (γ : Fin Λ) (Z : Finset V) : ‖G.layerAt h γ Z‖ ≤ #Z * b := by
  refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
    norm_nonneg _).trans (hh.sum_norm_le Z))
  exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.2⟩

theorem Terms.supportedOn_layerAt (hh : G.Terms h b) (γ : Fin Λ) (Z : Finset V) :
    SupportedOn (G.grow γ Z) (G.layerAt h γ Z) :=
  SupportedOn.sum fun i hi => by
    obtain ⟨-, rfl, hi'⟩ := mem_filter.mp hi
    exact (hh.support i).mono (supp_subset_grow hi')

theorem Terms.isHermitian_layer (hh : G.Terms h b) (γ : Fin Λ) : (G.layer h γ).IsHermitian := by
  rw [IsHermitian, layer, conjTranspose_sum]
  exact sum_congr rfl fun i _ => (hh.hermitian i).eq

theorem Terms.isHermitian_layerAt (hh : G.Terms h b) (γ : Fin Λ) (Z : Finset V) :
    (G.layerAt h γ Z).IsHermitian := by
  rw [IsHermitian, layerAt, conjTranspose_sum]
  exact sum_congr rfl fun i _ => (hh.hermitian i).eq

omit [Fintype V] in
theorem layer_eq_add (h : ι → Op V q) (γ : Fin Λ) (Z : Finset V) : G.layer h γ =
    ∑ i with G.color i = γ ∧ Disjoint (G.supp i) Z, h i + G.layerAt h γ Z := by
  rw [layer, layerAt, ← sum_filter_add_sum_filter_not ({i | G.color i = γ} : Finset ι)
    fun i => Disjoint (G.supp i) Z, filter_filter, filter_filter]

theorem Terms.commute_rest (hh : G.Terms h b) (hA : SupportedOn Z A) (γ : Fin Λ) :
    Commute (∑ i with G.color i = γ ∧ Disjoint (G.supp i) Z, h i) A :=
  Commute.sum_left _ _ _ fun i hi => (hh.support i).commute hA (mem_filter.mp hi).2.2

theorem Terms.commute_rest_layerAt (hh : G.Terms h b) (γ : Fin Λ) (Z : Finset V) :
    Commute (∑ i with G.color i = γ ∧ Disjoint (G.supp i) Z, h i) (G.layerAt h γ Z) :=
  Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => by
    have hi := (mem_filter.mp hi).2
    have hj := (mem_filter.mp hj).2
    refine (hh.support i).commute (hh.support j) (G.disjoint i j (fun e => hj.2 (e ▸ hi.2)) ?_)
    rw [hi.1, hj.1]

/-! #### Series with coefficients on a region -/

/-- All coefficients of the series are supported on `Z`. -/
def SuppS (Z : Finset V) (F : PowerSeries (Op V q)) : Prop := ∀ m, SupportedOn Z (PowerSeries.coeff m F)

namespace SuppS
variable {F' : PowerSeries (Op V q)}

theorem mono (hF : SuppS Z F) (hZ : Z ⊆ S) : SuppS S F := fun m => (hF m).mono hZ

theorem mul (hF : SuppS Z F) (hF' : SuppS Z F') : SuppS Z (F * F') := fun m => by
  rw [PowerSeries.coeff_mul]
  exact SupportedOn.sum fun x _ => (hF x.1).mul (hF' x.2)

theorem add (hF : SuppS Z F) (hF' : SuppS Z F') : SuppS Z (F + F') := fun m => by
  rw [map_add]
  exact (hF m).add (hF' m)

theorem smul (hF : SuppS Z F) (z : ℂ) : SuppS Z (z • F) := fun m => by
  rw [PowerSeries.coeff_smul]
  exact (hF m).smul z

theorem zero (Z : Finset V) : SuppS Z (0 : PowerSeries (Op V q)) := fun m => by
  rw [map_zero]
  exact supportedOn_zero Z

theorem const (hA : SupportedOn Z A) : SuppS Z (PowerSeries.C A) := fun m => by
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hA
  · exact supportedOn_zero Z

theorem expS (hA : SupportedOn Z A) : SuppS Z (expS A) := fun m => by
  rw [coeff_expS]
  exact (hA.pow m).smul _

end SuppS

/-- The coefficientwise adjoint of a power series. -/
def starS (F : PowerSeries (Op V q)) : PowerSeries (Op V q) :=
  PowerSeries.mk fun m => (PowerSeries.coeff m F)ᴴ

theorem coeff_starS (F : PowerSeries (Op V q)) (m : ℕ) :
    PowerSeries.coeff m (starS F) = (PowerSeries.coeff m F)ᴴ := PowerSeries.coeff_mk _ _

theorem starS_mul (F F' : PowerSeries (Op V q)) : starS (F * F') = starS F' * starS F := by
  ext1 m
  rw [coeff_starS, PowerSeries.coeff_mul, PowerSeries.coeff_mul, conjTranspose_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_mul, coeff_starS, coeff_starS, Prod.fst_swap, Prod.snd_swap]

theorem starS_expS (A : Op V q) : starS (expS A) = expS Aᴴ := by
  ext1 m
  rw [coeff_starS, coeff_expS, coeff_expS, conjTranspose_smul, conjTranspose_pow]
  simp

theorem isHermitian_coeff_iff : (∀ m, (PowerSeries.coeff m F).IsHermitian) ↔ starS F = F := by
  constructor
  · intro h
    ext1 m
    rw [coeff_starS, (h m).eq]
  · intro h m
    rw [IsHermitian, ← coeff_starS, h]

/-- Conjugation with the series of a unitary path preserves the Hermitian symmetry. -/
theorem starS_conj (hA : Aᴴ = -A) (hF : starS F = F) :
    starS (expS (-A) * F * expS A) = expS (-A) * F * expS A := by
  have h1 : (-A)ᴴ = A := by
    rw [conjTranspose_neg, hA]
    exact neg_neg A
  rw [starS_mul, starS_mul, starS_expS, starS_expS, hF, h1, hA, ← mul_assoc]

/-! #### The conjugation by the product formula -/

/-- The generators `i K_γ` of the colours. -/
def gen (G : TermLabels V ι Λ) (h : ι → Op V q) (γ : Fin Λ) : Op V q := Complex.I • G.layer h γ

omit [Fintype V] [DecidableEq V] in
theorem smul_gen (h : ι → Op V q) (c : ℝ) (γ : Fin Λ) :
    (c : ℂ) • G.gen h γ = (Complex.I * c) • G.layer h γ := by
  rw [gen, smul_smul, mul_comm]

theorem Terms.suppS_step (hh : G.Terms h b) (hF : SuppS Z F) (γ : Fin Λ) (z : ℂ) :
    SuppS (G.grow γ Z) (expS (-(z • G.layerAt h γ Z)) * F * expS (z • G.layerAt h γ Z)) :=
  have h1 := (hh.supportedOn_layerAt γ Z).smul z
  ((SuppS.expS h1.neg).mul (hF.mono (subset_grow γ Z))).mul (SuppS.expS h1)

/-- **Cones.** For coefficients on `Z` the terms off the cone of `Z` cancel. -/
theorem Terms.conjS_eq (hh : G.Terms h b) (l : Stages Λ) (hF : SuppS Z F) :
    G.conjS h l Z F = invS (l.gens (G.gen h)) * F * prodS (l.gens (G.gen h)) := by
  induction l generalizing Z F with
  | nil => rw [conjS, Stages.gens_nil, invS_nil, prodS_nil, one_mul, mul_one]
  | cons f l ih =>
    set R := ∑ i with G.color i = f.1 ∧ Disjoint (G.supp i) Z, h i with hR
    have h1 : (Complex.I * f.2) • G.layer h f.1 =
        (Complex.I * f.2) • R + (Complex.I * f.2) • G.layerAt h f.1 Z := by
      rw [← smul_add, hR, ← layer_eq_add]
    have h2 := expS_conj_add (R := (Complex.I * f.2) • R) (L := (Complex.I * f.2) • G.layerAt h f.1 Z)
      (F := F) (((hh.commute_rest_layerAt f.1 Z).smul_left _).smul_right _)
      fun m => (hh.commute_rest (hF m) f.1).smul_left _
    rw [conjS, ih (hh.suppS_step hF f.1 _), ← h2, ← h1, Stages.gens_cons, smul_gen, invS_cons, prodS_cons]
    simp only [mul_assoc]

theorem Terms.suppS_conjS (hh : G.Terms h b) (l : Stages Λ) (hF : SuppS Z F) :
    SuppS (G.reach l Z) (G.conjS h l Z F) := by
  induction l generalizing Z F with
  | nil => exact hF
  | cons f l ih => exact ih (hh.suppS_step hF f.1 _)

theorem Terms.starS_conjS (hh : G.Terms h b) (l : Stages Λ) (Z : Finset V) (hF : starS F = F) :
    starS (G.conjS h l Z F) = G.conjS h l Z F := by
  induction l generalizing Z F with
  | nil => exact hF
  | cons f l ih =>
    refine ih _ (starS_conj ?_ hF)
    rw [conjTranspose_smul, (hh.isHermitian_layerAt f.1 Z).eq, ← neg_smul]
    congr 1
    simp

/-- **Locality.** The series depends only on the terms in the cone. -/
theorem conjS_congr (hh : ∀ j, G.supp j ⊆ G.reach l Z → h j = h' j) (F : PowerSeries (Op V q)) :
    G.conjS h l Z F = G.conjS h' l Z F := by
  induction l generalizing Z F with
  | nil => rfl
  | cons f l ih =>
    have h1 : G.layerAt h f.1 Z = G.layerAt h' f.1 Z := sum_congr rfl fun j hj => by
      obtain ⟨-, h2, h3⟩ := mem_filter.mp hj
      exact hh j ((h2 ▸ supp_subset_grow h3 : G.supp j ⊆ G.grow f.1 Z).trans (subset_reach l _))
    rw [conjS, conjS, h1]
    exact ih hh _

theorem Terms.maj_conjS (hh : G.Terms h b) (hb : 0 ≤ b) {c M : ℝ} (hF : Maj c M F)
    (hN : #(G.reach l Z) ≤ N) : Maj c (M + 2 * l.total * N * b) (G.conjS h l Z F) := by
  induction l generalizing Z F M with
  | nil => simpa [conjS] using hF
  | cons f l ih =>
    have h1 : ‖(Complex.I * f.2) • G.layerAt h f.1 Z‖ ≤ |f.2| * (N * b) := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hh.norm_layerAt_le f.1 Z).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (subset_reach _ Z)).trans hN) hb
    have h2 := ((Maj.expS norm_one_matrix_le le_rfl ((norm_neg _).trans_le h1)).mul hF).mul
      (Maj.expS norm_one_matrix_le le_rfl h1)
    rw [one_mul, mul_one] at h2
    have h3 := ih h2 hN
    rw [conjS]
    convert h3 using 1
    rw [Stages.total_cons]
    ring

/-! #### The contributions of the stages -/

theorem Terms.suppS_stageS (hh : G.Terms h b) (l : Stages Λ) (i : ι) :
    SuppS (G.reach l (G.supp i)) (G.stageS h l i) := by
  induction l with
  | nil => exact SuppS.zero _
  | cons f l ih =>
    refine SuppS.add (SuppS.mono ?_ (reach_subset_reach_cons f l _)) (ih.mono (reach_subset_reach_cons f l _))
    split_ifs
    · exact (hh.suppS_conjS l (SuppS.const (hh.support i))).smul _
    · exact SuppS.zero _

theorem Terms.isHermitian_stageS (hh : G.Terms h b) (l : Stages Λ) (i : ι) (m : ℕ) :
    (PowerSeries.coeff m (G.stageS h l i)).IsHermitian := by
  have h0 : starS (PowerSeries.C (h i)) = PowerSeries.C (h i) := isHermitian_coeff_iff.mp fun m => by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact hh.hermitian i
    · exact isHermitian_zero
  induction l with
  | nil => rw [stageS, map_zero]; exact isHermitian_zero
  | cons f l ih =>
    rw [stageS, map_add]
    refine IsHermitian.add ?_ ih
    split_ifs
    · rw [PowerSeries.coeff_smul, IsHermitian, conjTranspose_smul,
        (isHermitian_coeff_iff.mpr (hh.starS_conjS l (G.supp i) h0) m).eq]
      simp
    · rw [map_zero]; exact isHermitian_zero

theorem stageS_congr (hh : ∀ j, G.supp j ⊆ G.reach l (G.supp i) → h j = h' j) :
    G.stageS h l i = G.stageS h' l i := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have h1 : ∀ j, G.supp j ⊆ G.reach l (G.supp i) → h j = h' j := fun j hj =>
      hh j (hj.trans (reach_subset_reach_cons f l _))
    rw [stageS, stageS, ih h1, hh i (subset_reach _ _), conjS_congr h1]

theorem Terms.maj_stageS (hh : G.Terms h b) (hb : 0 ≤ b) (hN : #(G.reach l (G.supp i)) ≤ N) {ρ : ℝ}
    (hρ : 2 * l.total * N * b ≤ ρ) : Maj (l.total * ‖h i‖) ρ (G.stageS h l i) := by
  have h0 (l' : Stages Λ) : 0 ≤ 2 * l'.total * N * b := by
    have := l'.total_nonneg
    positivity
  induction l with
  | nil => simpa [stageS] using Maj.zero (𝔸 := Op V q) ρ
  | cons f l ih =>
    have h1 : #(G.reach l (G.supp i)) ≤ N := (card_le_card (reach_subset_reach_cons f l _)).trans hN
    have h2 : 2 * Stages.total l * N * b ≤ ρ := by
      refine le_trans ?_ hρ
      rw [Stages.total_cons]
      have := abs_nonneg f.2
      gcongr
      linarith
    rw [stageS, Stages.total_cons, add_mul]
    refine Maj.add ?_ (ih h1 h2)
    split_ifs
    · have h3 := (hh.maj_conjS hb (Maj.const (h i) le_rfl) h1).smul (f.2 : ℂ)
      rw [zero_add, Complex.norm_real, Real.norm_eq_abs] at h3
      exact h3.mono (h0 l) le_rfl h2
    · exact (Maj.zero ρ).mono ((h0 l).trans h2) (by positivity) le_rfl

/-- The contributions of the stages add up to the logarithmic derivative of the product formula. -/
theorem Terms.sum_stageS (hh : G.Terms h b) (l : Stages Λ) :
    ∑ i, Complex.I • G.stageS h l i = genS (l.gens (G.gen h)) := by
  induction l with
  | nil => simp [stageS, genS]
  | cons f l ih =>
    simp only [stageS, smul_add]
    rw [sum_add_distrib, ih, Stages.gens_cons, genS]
    congr 1
    have h1 (i : ι) : Complex.I • (if G.color i = f.1 then
        (f.2 : ℂ) • G.conjS h l (G.supp i) (PowerSeries.C (h i)) else 0) =
        if G.color i = f.1 then invS (Stages.gens (G.gen h) l) * PowerSeries.C ((Complex.I * f.2) • h i) *
          prodS (Stages.gens (G.gen h) l) else 0 := by
      split_ifs
      · rw [hh.conjS_eq l (SuppS.const (hh.support i)), C_smul', smul_smul, mul_smul_comm, smul_mul_assoc]
      · exact smul_zero _
    rw [sum_congr rfl fun i _ => h1 i, ← sum_filter, ← sum_mul, ← mul_sum, ← map_sum, ← smul_sum, smul_gen,
      layer]

/-! #### Properties of the coefficients -/

theorem Terms.supportedOn_frameCoeff (hh : G.Terms h b) (l : Stages Λ) (hA : SupportedOn Z A) (m : ℕ) :
    SupportedOn (G.reach l Z) (G.frameCoeff h l Z A m) := hh.suppS_conjS l (SuppS.const hA) m

theorem Terms.isHermitian_frameCoeff (hh : G.Terms h b) (l : Stages Λ) (Z : Finset V) (hA : A.IsHermitian)
    (m : ℕ) : (G.frameCoeff h l Z A m).IsHermitian := by
  refine isHermitian_coeff_iff.mpr (hh.starS_conjS l Z (isHermitian_coeff_iff.mp fun m => ?_)) m
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hA
  · exact isHermitian_zero

/-- **Locality** of the Taylor coefficients of `S(s)† A S(s)`. -/
theorem frameCoeff_congr (hh : ∀ j, G.supp j ⊆ G.reach l Z → h j = h' j) (A : Op V q) (m : ℕ) :
    G.frameCoeff h l Z A m = G.frameCoeff h' l Z A m := by
  rw [frameCoeff, frameCoeff, conjS_congr hh]

theorem Terms.norm_frameCoeff_le (hh : G.Terms h b) (hb : 0 ≤ b) (hN : #(G.reach l Z) ≤ N) (A : Op V q)
    (m : ℕ) : ‖G.frameCoeff h l Z A m‖ ≤ ‖A‖ * ((2 * l.total * N * b) ^ m / m.factorial) := by
  have h1 := hh.maj_conjS hb (Maj.const A le_rfl) hN m
  rwa [zero_add] at h1

theorem Terms.supportedOn_residCoeff (hh : G.Terms h b) (l : Stages Λ) (i : ι) (m : ℕ) :
    SupportedOn (G.reach l (G.supp i)) (G.residCoeff h l i m) :=
  (hh.supportedOn_frameCoeff l (hh.support i) m).sub (hh.suppS_stageS l i m)

theorem Terms.isHermitian_residCoeff (hh : G.Terms h b) (l : Stages Λ) (i : ι) (m : ℕ) :
    (G.residCoeff h l i m).IsHermitian :=
  (hh.isHermitian_frameCoeff l _ (hh.hermitian i) m).sub (hh.isHermitian_stageS l i m)

/-- **Locality** of the contributions to the residual generator. -/
theorem residCoeff_congr (hh : ∀ j, G.supp j ⊆ G.reach l (G.supp i) → h j = h' j) (m : ℕ) :
    G.residCoeff h l i m = G.residCoeff h' l i m := by
  rw [residCoeff, residCoeff, frameCoeff_congr hh, stageS_congr hh, hh i (subset_reach l _)]

theorem Terms.norm_residCoeff_le (hh : G.Terms h b) (hb : 0 ≤ b) (hN : #(G.reach l (G.supp i)) ≤ N) (m : ℕ) :
    ‖G.residCoeff h l i m‖ ≤ ‖h i‖ * (1 + l.total) * ((2 * l.total * N * b) ^ m / m.factorial) := by
  refine (norm_sub_le _ _).trans ((add_le_add (hh.norm_frameCoeff_le hb hN (h i) m)
    (hh.maj_stageS hb hN le_rfl m)).trans_eq ?_)
  ring

theorem resid_of_lt (hm : m < 2 * k + 2) : G.resid h k i m = 0 := if_pos hm

theorem resid_of_le (hm : 2 * k + 2 ≤ m) : G.resid h k i m = G.residCoeff h (suzuki Λ k) i m :=
  if_neg (not_lt.mpr hm)

theorem Terms.supportedOn_resid (hh : G.Terms h b) (k : ℕ) (i : ι) (m : ℕ) :
    SupportedOn (G.reach (suzuki Λ k) (G.supp i)) (G.resid h k i m) := by
  rw [resid]
  split_ifs
  · exact supportedOn_zero _
  · exact hh.supportedOn_residCoeff _ i m

theorem Terms.isHermitian_resid (hh : G.Terms h b) (k : ℕ) (i : ι) (m : ℕ) :
    (G.resid h k i m).IsHermitian := by
  rw [resid]
  split_ifs
  · exact isHermitian_zero
  · exact hh.isHermitian_residCoeff _ i m

theorem resid_congr (hh : ∀ j, G.supp j ⊆ G.reach (suzuki Λ k) (G.supp i) → h j = h' j) (m : ℕ) :
    G.resid h k i m = G.resid h' k i m := by
  rw [resid, resid, residCoeff_congr hh]

theorem Terms.norm_resid_le (hh : G.Terms h b) (hb : 0 ≤ b) (hN : #(G.reach (suzuki Λ k) (G.supp i)) ≤ N)
    (m : ℕ) : ‖G.resid h k i m‖ ≤ ‖h i‖ * (1 + (suzuki Λ k).total) *
      ((2 * (suzuki Λ k).total * N * b) ^ m / m.factorial) := by
  rw [resid]
  split_ifs
  · rw [norm_zero]
    have := (suzuki Λ k).total_nonneg
    positivity
  · exact hh.norm_residCoeff_le hb hN m

/-! #### The orders that cancel -/

omit [Fintype V] [DecidableEq V] in
theorem sum_gen (h : ι → Op V q) : ∑ γ, G.gen h γ = Complex.I • ∑ i, h i := by
  simp only [gen, layer]
  rw [← smul_sum, sum_fiberwise]

/-- The sum of the series of all labels is the generator of the rest. -/
theorem Terms.sum_series (hh : G.Terms h b) (l : Stages Λ) :
    ∑ i, Complex.I • (G.conjS h l (G.supp i) (PowerSeries.C (h i)) - G.stageS h l i) =
      invS (l.gens (G.gen h)) * PowerSeries.C (∑ γ, G.gen h γ) * prodS (l.gens (G.gen h)) -
        genS (l.gens (G.gen h)) := by
  simp only [smul_sub]
  rw [sum_sub_distrib, hh.sum_stageS, sum_gen, C_smul', map_sum, mul_smul_comm, smul_mul_assoc, mul_sum,
    sum_mul, smul_sum]
  exact congrArg (· - _) (sum_congr rfl fun i _ => by rw [hh.conjS_eq l (SuppS.const (hh.support i))])

/-- **The low orders cancel in the sum over the labels.** -/
theorem Terms.sum_residCoeff_eq_zero (hh : G.Terms h b) (hm : m < 2 * k + 2) :
    ∑ i, G.residCoeff h (suzuki Λ k) i m = 0 := by
  have h1 := congrArg (PowerSeries.coeff m) (hh.sum_series (suzuki Λ k))
  rw [coeff_gen_eq_zero (agreeBelow_suzuki (G.gen h) k) m hm, map_sum] at h1
  simp only [PowerSeries.coeff_smul, map_sub] at h1
  rw [← smul_sum] at h1
  exact (smul_eq_zero.mp h1).resolve_left Complex.I_ne_zero

/-- The series of the coefficients `R_i^[m]`. -/
def residS (G : TermLabels V ι Λ) (h : ι → Op V q) (k : ℕ) (i : ι) : PowerSeries (Op V q) :=
  PowerSeries.mk (G.resid h k i)

theorem Terms.entire_residS (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (i : ι) : Entire (G.residS h k i) := by
  have h0 := (suzuki Λ k).total_nonneg
  refine ⟨‖h i‖ * (1 + (suzuki Λ k).total), 2 * (suzuki Λ k).total * #(G.reach (suzuki Λ k) (G.supp i)) * b,
    by positivity, fun m => ?_⟩
  rw [residS, PowerSeries.coeff_mk]
  exact hh.norm_resid_le hb le_rfl m

theorem Terms.sum_residS (hh : G.Terms h b) (k : ℕ) : ∑ i, Complex.I • G.residS h k i =
    invS ((suzuki Λ k).gens (G.gen h)) * PowerSeries.C (∑ γ, G.gen h γ) *
      prodS ((suzuki Λ k).gens (G.gen h)) - genS ((suzuki Λ k).gens (G.gen h)) := by
  ext1 m
  by_cases hm : m < 2 * k + 2
  · rw [coeff_gen_eq_zero (agreeBelow_suzuki (G.gen h) k) m hm, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [PowerSeries.coeff_smul, residS, PowerSeries.coeff_mk, resid_of_lt hm, smul_zero]
  · rw [← hh.sum_series, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, residS, PowerSeries.coeff_mk,
      resid_of_le (not_lt.mp hm), map_sub]
    rfl

/-! #### The product formula and the rest -/

theorem frame_eq_evalS (h : ι → Op V q) (l : Stages Λ) (s : ℝ) :
    G.frame h l s = evalS (prodS (l.gens (G.gen h))) s := by
  rw [evalS_prodS, frame, Stages.gens, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f _ => ?_)
  simp only [Function.comp_def]
  rw [smul_gen, smul_smul]
  congr 2
  push_cast
  ring

/-- The product formula is unitary. -/
theorem Terms.frame_mem_unitary (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) :
    G.frame h l s ∈ unitary (Op V q) :=
  Submonoid.list_prod_mem _ fun U hU => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hU
    exact exp_I_smul_mem_unitary (hh.isHermitian_layer f.1) _

theorem Terms.conjTranspose_frame (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) :
    (G.frame h l s)ᴴ = evalS (invS (l.gens (G.gen h))) s := by
  refine left_inv_eq_right_inv (a := G.frame h l s) (Unitary.mem_iff.mp (hh.frame_mem_unitary l s)).1 ?_
  rw [frame_eq_evalS, evalS_prodS_mul_invS]

/-- **The frame.** `exp (i s K) = S(s) W(s)`. -/
theorem Terms.exp_eq_frame_mul_drift (hh : G.Terms h b) (l : Stages Λ) (K : Op V q) (s : ℝ) :
    NormedSpace.exp ((Complex.I * s) • K) = G.frame h l s * G.drift h l K s := by
  have h1 : G.frame h l s * (G.frame h l s)ᴴ = 1 := (Unitary.mem_iff.mp (hh.frame_mem_unitary l s)).2
  rw [drift, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem Terms.drift_mem_unitary (hh : G.Terms h b) (l : Stages Λ) {K : Op V q} (hK : K.IsHermitian) (s : ℝ) :
    G.drift h l K s ∈ unitary (Op V q) :=
  mul_mem (Unitary.star_mem (hh.frame_mem_unitary l s)) (exp_I_smul_mem_unitary hK s)

theorem Terms.drift_eq (hh : G.Terms h b) (l : Stages Λ) (K : Op V q) (s : ℝ) :
    G.drift h l K s = evalS (invS (l.gens (G.gen h))) s * NormedSpace.exp ((s : ℂ) • Complex.I • K) := by
  rw [drift, hh.conjTranspose_frame, smul_smul, mul_comm]

theorem Terms.drift_zero (hh : G.Terms h b) (l : Stages Λ) (K : Op V q) : G.drift h l K 0 = 1 := by
  have h1 := hh.exp_eq_frame_mul_drift l K 0
  have h2 : G.frame h l 0 = 1 := by
    rw [frame]
    refine List.prod_eq_one fun U hU => ?_
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hU
    simp
  rw [h2, Matrix.one_mul] at h1
  rw [← h1]
  simp

/-- **The conjugation by the product formula as a convergent series**, with local coefficients. -/
theorem Terms.hasSum_frameCoeff (hh : G.Terms h b) (l : Stages Λ) (hA : SupportedOn Z A) (s : ℝ) :
    HasSum (fun m => (s : ℂ) ^ m • G.frameCoeff h l Z A m) ((G.frame h l s)ᴴ * A * G.frame h l s) := by
  have h1 : Entire (G.conjS h l Z (PowerSeries.C A)) := by
    rw [hh.conjS_eq l (SuppS.const hA)]
    exact ((Entire.invS _).mul (.const A)).mul (.prodS _)
  have h2 : (G.frame h l s)ᴴ * A * G.frame h l s = evalS (G.conjS h l Z (PowerSeries.C A)) s := by
    rw [hh.conjS_eq l (SuppS.const hA), evalS_mul _ ((Entire.invS _).mul (.const A)) (.prodS _),
      evalS_mul _ (.invS _) (.const A), evalS_C, hh.conjTranspose_frame, frame_eq_evalS]
  rw [h2]
  exact (h1.summable s).of_norm.hasSum

theorem Terms.summable_resid (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (s : ℝ) :
    Summable fun e : ι × ℕ => ‖(s : ℂ) ^ e.2 • G.resid h k e.1 e.2‖ := by
  refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun i => ?_, Summable.of_finite⟩
  have h1 := (hh.entire_residS hb k i).summable s
  simpa only [residS, PowerSeries.coeff_mk] using h1

theorem Terms.hasSum_residual (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (s : ℝ) :
    HasSum (fun e : ι × ℕ => (s : ℂ) ^ e.2 • G.resid h k e.1 e.2) (G.residual h k s) :=
  (hh.summable_resid hb k s).of_norm.hasSum

theorem Terms.smul_residual (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (s : ℝ) : Complex.I • G.residual h k s =
    evalS (invS ((suzuki Λ k).gens (G.gen h)) * PowerSeries.C (∑ γ, G.gen h γ) *
      prodS ((suzuki Λ k).gens (G.gen h)) - genS ((suzuki Λ k).gens (G.gen h))) s := by
  rw [← hh.sum_residS, evalS_sum _ _ fun i _ => (hh.entire_residS hb k i).smul _, residual,
    (hh.summable_resid hb k s).of_norm.tsum_prod, tsum_fintype, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [evalS_smul, evalS]
  simp only [residS, PowerSeries.coeff_mk]

theorem Terms.isHermitian_residual (hh : G.Terms h b) (k : ℕ) (s : ℝ) : (G.residual h k s).IsHermitian := by
  rw [IsHermitian, residual, Matrix.conjTranspose_tsum]
  refine tsum_congr fun e => ?_
  rw [conjTranspose_smul, (hh.isHermitian_resid k e.1 e.2).eq]
  simp

theorem Terms.continuous_residual (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) : Continuous (G.residual h k) := by
  have h1 : G.residual h k = fun s : ℝ => (-Complex.I) • evalS (∑ i, Complex.I • G.residS h k i) s :=
    funext fun s => by
      rw [hh.sum_residS, ← hh.smul_residual hb, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [h1]
  exact ((continuous_evalS (.sum _ fun i _ => (hh.entire_residS hb k i).smul _)).comp
    Complex.continuous_ofReal).const_smul _

/-- **The generator of the rest with one more term** `w P`: it is `R(s) + w S(s)† P S(s)`. The product formula
does not contain the additional term. -/
theorem Terms.hasDerivAt_drift_add (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (P : Op V q) (w s : ℝ) :
    HasDerivAt (G.drift h (suzuki Λ k) (∑ i, h i + (w : ℂ) • P))
      (Complex.I • ((G.residual h k s +
          (w : ℂ) • ((G.frame h (suzuki Λ k) s)ᴴ * P * G.frame h (suzuki Λ k) s)) *
        G.drift h (suzuki Λ k) (∑ i, h i + (w : ℂ) • P) s)) s := by
  set l := suzuki Λ k with hl
  have h1 := hasDerivAt_rest (l.gens (G.gen h)) (Complex.I • (∑ i, h i + (w : ℂ) • P)) s
  have h2 : G.drift h l (∑ i, h i + (w : ℂ) • P) = fun t : ℝ =>
      evalS (invS (l.gens (G.gen h))) t * NormedSpace.exp ((t : ℂ) • Complex.I • (∑ i, h i + (w : ℂ) • P)) :=
    funext fun t => hh.drift_eq l _ t
  have h3 : invS (l.gens (G.gen h)) * PowerSeries.C (Complex.I • (∑ i, h i + (w : ℂ) • P)) *
      prodS (l.gens (G.gen h)) - genS (l.gens (G.gen h)) =
      (invS (l.gens (G.gen h)) * PowerSeries.C (∑ γ, G.gen h γ) * prodS (l.gens (G.gen h)) -
        genS (l.gens (G.gen h))) +
      (Complex.I * w) • (invS (l.gens (G.gen h)) * PowerSeries.C P * prodS (l.gens (G.gen h))) := by
    rw [smul_add, ← sum_gen, smul_smul, map_add, C_smul', mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  rw [h2]
  refine h1.congr_deriv ?_
  rw [h3, evalS_add _ ((((Entire.invS _).mul (.const _)).mul (.prodS _)).sub (.genS _))
      ((((Entire.invS _).mul (.const _)).mul (.prodS _)).smul _), hl, ← hh.smul_residual hb, ← hl, evalS_smul,
    evalS_mul _ ((Entire.invS _).mul (.const P)) (.prodS _), evalS_mul _ (.invS _) (.const P), evalS_C,
    ← hh.conjTranspose_frame, ← frame_eq_evalS, ← smul_smul, ← smul_add, smul_mul_assoc,
    hh.conjTranspose_frame]

/-- **The residual generator.** The rest `W(s) = S(s)† exp (i s K)` solves `W' = i R(s) W`. -/
theorem Terms.hasDerivAt_drift (hh : G.Terms h b) (hb : 0 ≤ b) (k : ℕ) (s : ℝ) :
    HasDerivAt (G.drift h (suzuki Λ k) (∑ i, h i))
      (Complex.I • (G.residual h k s * G.drift h (suzuki Λ k) (∑ i, h i) s)) s := by
  simpa using hh.hasDerivAt_drift_add hb k 0 0 s

/-! #### Labels with empty support -/

omit [Fintype V] in
theorem layerAt_empty (h : ι → Op V q) (γ : Fin Λ) : G.layerAt h γ ∅ = 0 := by
  rw [layerAt, filter_false_of_mem fun i _ hi => hi.2 (disjoint_empty_right _), sum_empty]

theorem conjS_empty (h : ι → Op V q) (l : Stages Λ) (F : PowerSeries (Op V q)) : G.conjS h l ∅ F = F := by
  induction l generalizing F with
  | nil => rfl
  | cons f l ih => rw [conjS, layerAt_empty, smul_zero, neg_zero, expS_zero, one_mul, mul_one, grow_empty, ih]

theorem stageS_of_supp_empty (hi : G.supp i = ∅) (l : Stages Λ) :
    G.stageS h l i = (l.weight (G.color i) : ℂ) • PowerSeries.C (h i) := by
  induction l with
  | nil => simp [stageS]
  | cons f l ih =>
    rw [stageS, ih, hi, conjS_empty, Stages.weight_cons, Complex.ofReal_add, add_smul]
    congr 1
    by_cases hf : G.color i = f.1
    · rw [if_pos hf, if_pos hf.symm]
    · rw [if_neg hf, if_neg (Ne.symm hf), Complex.ofReal_zero, zero_smul]

/-- A label with empty support does not contribute to the residual generator. -/
theorem residCoeff_of_supp_empty (hi : G.supp i = ∅) (k m : ℕ) : G.residCoeff h (suzuki Λ k) i m = 0 := by
  rw [residCoeff, frameCoeff, stageS_of_supp_empty hi, hi, conjS_empty, weight_suzuki, Complex.ofReal_one,
    one_smul, sub_self]

theorem resid_of_supp_empty (hi : G.supp i = ∅) (k m : ℕ) : G.resid h k i m = 0 := by
  rw [resid, residCoeff_of_supp_empty hi, ite_self]

/-- The bound of `Terms.norm_resid_le` in terms of the strength alone, for all labels. -/
theorem Terms.norm_resid_le_strength (hh : G.Terms h b) (hb : 0 ≤ b)
    (hN : #(G.reach (suzuki Λ k) (G.supp i)) ≤ N) (m : ℕ) : ‖G.resid h k i m‖ ≤
      b * (1 + (suzuki Λ k).total) * ((2 * (suzuki Λ k).total * N * b) ^ m / m.factorial) := by
  have h0 := (suzuki Λ k).total_nonneg
  rcases (G.supp i).eq_empty_or_nonempty with hi | hi
  · rw [resid_of_supp_empty hi, norm_zero]
    positivity
  · refine (hh.norm_resid_le hb hN m).trans ?_
    gcongr
    exact hh.norm_le hi

/-! #### The product formula as a list of gates -/

/-- The gate `exp (i t h_i)`. -/
def Terms.gate (hh : G.Terms h b) (t : ℝ) (i : ι) : Gate V q where
  supp := G.supp i
  op := NormedSpace.exp ((Complex.I * t) • h i)
  inv := NormedSpace.exp (-(Complex.I * t) • h i)
  supp_op := ((hh.support i).smul _).exp
  supp_inv := ((hh.support i).smul _).exp
  op_inv := EvoAux.exp_mul_exp_neg _ _
  inv_op := EvoAux.exp_neg_mul_exp _ _

/-- The gates of one stage. Their supports are disjoint. -/
def Terms.stageGates (hh : G.Terms h b) (s : ℝ) (f : Fin Λ × ℝ) : List (Gate V q) :=
  ({i | G.color i = f.1} : Finset ι).toList.map (hh.gate (f.2 * s))

/-- The gates of the product formula `S(s)`. -/
def Terms.frameGates (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) : List (Gate V q) :=
  (l.map (hh.stageGates s)).flatten

theorem Terms.disjointLayer_stageGates (hh : G.Terms h b) (s : ℝ) (f : Fin Λ × ℝ) :
    DisjointLayer (hh.stageGates s f) := by
  refine disjointLayer_map_iff.mpr ?_
  refine (nodup_toList _).pairwise_of_forall_ne fun i hi j hj hij => ?_
  have hi := (mem_filter.mp (mem_toList.mp hi)).2
  have hj := (mem_filter.mp (mem_toList.mp hj)).2
  exact G.disjoint i j hij (hi.trans hj.symm)

theorem Terms.isUnitary_of_mem_frameGates (hh : G.Terms h b) {l : Stages Λ} {s : ℝ} {g : Gate V q}
    (hg : g ∈ hh.frameGates l s) : g.IsUnitary := by
  obtain ⟨gs, hgs, hg⟩ := List.mem_flatten.mp hg
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hgs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
  exact exp_I_smul_mem_unitary (hh.hermitian i) _

theorem Terms.gprod_stageGates (hh : G.Terms h b) (s : ℝ) (f : Fin Λ × ℝ) :
    gprod (hh.stageGates s f) = NormedSpace.exp ((Complex.I * ((f.2 * s : ℝ) : ℂ)) • G.layer h f.1) := by
  have h1 : ∀ m : List ι, (m.Pairwise fun i j => Commute (h i) (h j)) →
      gprod (m.map (hh.gate (f.2 * s))) =
        NormedSpace.exp ((Complex.I * ((f.2 * s : ℝ) : ℂ)) • (m.map h).sum) := fun m hm => by
    induction m with
    | nil => simp [gprod]
    | cons i m ih =>
      rw [List.pairwise_cons] at hm
      have h2 : Commute (h i) (m.map h).sum := Commute.list_sum_right _ _ fun A hA => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
        exact hm.1 j hj
      rw [List.map_cons, List.map_cons, List.sum_cons, smul_add,
        Matrix.exp_add_of_commute _ _ ((h2.smul_left _).smul_right _), ← ih hm.2]
      rfl
  rw [Terms.stageGates, h1, sum_map_toList, layer]
  refine (nodup_toList _).pairwise_of_forall_ne fun i hi j hj hij => ?_
  have hi := (mem_filter.mp (mem_toList.mp hi)).2
  have hj := (mem_filter.mp (mem_toList.mp hj)).2
  exact (hh.support i).commute (hh.support j) (G.disjoint i j hij (hi.trans hj.symm))

/-- **The product formula is a product of local unitary gates**, in layers with disjoint supports. -/
theorem Terms.gprod_frameGates (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) :
    gprod (hh.frameGates l s) = G.frame h l s := by
  rw [Terms.frameGates, gprod_flatten, List.map_map, frame]
  exact congrArg List.prod (List.map_congr_left fun f _ => hh.gprod_stageGates s f)

theorem Terms.cone_stageGates (hh : G.Terms h b) (s : ℝ) (f : Fin Λ × ℝ) (Z : Finset V) :
    cone (hh.stageGates s f) Z ⊆ G.grow f.1 Z ∧ cone (hh.stageGates s f).reverse Z ⊆ G.grow f.1 Z := by
  have h1 (m : List ι) (hm : m.Pairwise fun i j => Disjoint (G.supp i) (G.supp j))
      (hf : ∀ i ∈ m, G.color i = f.1) : cone (m.map (hh.gate (f.2 * s))) Z ⊆ G.grow f.1 Z := by
    rw [cone_map, show (fun i => (hh.gate (f.2 * s) i).supp) = G.supp from rfl, reached_eq_filter hm]
    refine union_subset (subset_grow _ _) (suppUnion_subset_iff.mpr fun i hi => ?_)
    obtain ⟨h2, h3⟩ := List.mem_filter.mp hi
    rw [← hf i h2]
    exact supp_subset_grow (by simpa using h3)
  have h2 := (disjointLayer_map_iff.mp (hh.disjointLayer_stageGates s f))
  have h3 : ∀ i ∈ ({i | G.color i = f.1} : Finset ι).toList, G.color i = f.1 := fun i hi =>
    (mem_filter.mp (mem_toList.mp hi)).2
  refine ⟨h1 _ h2 h3, ?_⟩
  rw [Terms.stageGates, ← List.map_reverse]
  exact h1 _ (List.pairwise_reverse.mpr (h2.imp fun h => h.symm)) fun i hi => h3 i (List.mem_reverse.mp hi)

/-- The cone of the gates of the product formula lies in the cone of the stages, for both directions. -/
theorem Terms.cone_frameGates (hh : G.Terms h b) (l : Stages Λ) (s : ℝ) (Z : Finset V) :
    cone (hh.frameGates l s) Z ⊆ G.reach l Z ∧ cone (hh.frameGates l s).reverse Z ⊆ G.reach l.reverse Z := by
  constructor
  · induction l generalizing Z with
    | nil => exact Subset.rfl
    | cons f l ih =>
      rw [Terms.frameGates, List.map_cons, List.flatten_cons, cone_append]
      exact (ih _).trans (reach_mono l (hh.cone_stageGates s f Z).1)
  · induction l with
    | nil => exact Subset.rfl
    | cons f l ih =>
      rw [Terms.frameGates, List.map_cons, List.flatten_cons, List.reverse_append, cone_append,
        List.reverse_cons, reach_append]
      exact (hh.cone_stageGates s f _).2.trans (grow_mono f.1 ih)

end Terms

end TermLabels

/-! ### The torus -/

open GateBlocks

/-- The number of colours of the sets of diameter `r₀`. -/
def numColors (r₀ : ℕ) : ℕ := (6 * r₀ + 1) ^ 2 * setsAt r₀ + 1

section Torus
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

theorem exists_set_coloring (L r₀ : ℕ) [NeZero L] : ∃ c : Finset (Site L) → Fin (numColors r₀),
    ∀ Z Z', Z ≠ Z' → DiamLE Z r₀ → DiamLE Z' r₀ → c Z = c Z' → Disjoint Z Z' := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring
    (fun Z Z' : Finset (Site L) => DiamLE Z r₀ ∧ DiamLE Z' r₀ ∧ ¬ Disjoint Z Z')
    (fun Z Z' h => ⟨h.2.1, h.1, fun hd => h.2.2 hd.symm⟩) (D := (6 * r₀ + 1) ^ 2 * setsAt r₀) fun Z => by
    by_cases hZ : DiamLE Z r₀
    · refine (card_terms_le (r₀ := r₀) (W := thicken Z r₀) fun Z' hZ' => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨-, -, -, h2, h3⟩ := (mem_filter.mp hZ')
        have h4 : Z'.Nonempty := by
          rw [nonempty_iff_ne_empty]
          rintro rfl
          exact h3 (disjoint_empty_right _)
        exact ⟨h4, h2, h2.subset_thicken (fun hd => h3 hd.symm) (Scales.anchor_mem h4)⟩
      · refine (card_le_of_diamLE (hZ.thicken r₀)).trans_eq ?_
        ring
    · rw [filter_false_of_mem fun Z' _ h => hZ h.2.1, card_empty]
      exact Nat.zero_le _
  exact ⟨c, fun Z Z' hne h h' he => by_contra fun hd => hc Z Z' hne ⟨h, h', hd⟩ he⟩

open Classical in
/-- **The labels of local terms on the torus** are the sets of sites, with a colouring that depends only on
`L` and `r₀`. The support of a set of diameter above `r₀` is declared to be empty. -/
def torusLabels (L r₀ : ℕ) [NeZero L] : TermLabels (Site L) (Finset (Site L)) (numColors r₀) where
  supp Z := if DiamLE Z r₀ then Z else ∅
  color := (exists_set_coloring L r₀).choose
  disjoint Z Z' hne hc := by
    split_ifs with h h'
    · exact (exists_set_coloring L r₀).choose_spec Z Z' hne h h' hc
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _

namespace torusLabels
variable {Z : Finset (Site L)}

theorem supp_eq (hZ : DiamLE Z r₀) : (torusLabels L r₀).supp Z = Z := if_pos hZ

theorem supp_of_not (hZ : ¬ DiamLE Z r₀) : (torusLabels L r₀).supp Z = ∅ := if_neg hZ

theorem supp_subset (Z : Finset (Site L)) : (torusLabels L r₀).supp Z ⊆ Z := by
  by_cases hZ : DiamLE Z r₀
  · rw [supp_eq hZ]
  · rw [supp_of_not hZ]; exact empty_subset Z

theorem diamLE_supp (Z : Finset (Site L)) : DiamLE ((torusLabels L r₀).supp Z) r₀ := by
  by_cases hZ : DiamLE Z r₀
  · rwa [supp_eq hZ]
  · rw [supp_of_not hZ]; exact diamLE_empty r₀

/-- Hermitian terms of range `r₀` with strength at most `b` at every site. -/
theorem terms_of {h : Finset (Site L) → Op (Site L) q} (h1 : ∀ Z, (h Z).IsHermitian)
    (h2 : ∀ Z, SupportedOn Z (h Z)) (h3 : ∀ Z, h Z ≠ 0 → DiamLE Z r₀)
    (h4 : ∀ x, ∑ Z with x ∈ Z, ‖h Z‖ ≤ b) : (torusLabels L r₀).Terms h b where
  hermitian := h1
  support Z := by
    by_cases hZ : DiamLE Z r₀
    · rw [supp_eq hZ]; exact h2 Z
    · rw [by_contra fun h => hZ (h3 Z h)]; exact supportedOn_zero _
  strength x := by
    refine (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _).trans (h4 x)
    exact mem_filter.mpr ⟨mem_univ Z, supp_subset Z (mem_filter.mp hZ).2⟩

/-- **Every part of an interaction is a family of terms.** -/
theorem terms (H : Interaction L q r₀ b) (p : Finset (Site L) → Prop) [DecidablePred p] :
    (torusLabels L r₀).Terms (fun Z => if p Z then H.term Z else 0) b := by
  refine terms_of (fun Z => ?_) (fun Z => ?_) (fun Z hZ => ?_) fun x => ?_
  · split_ifs
    · exact H.hermitian Z
    · exact isHermitian_zero
  · split_ifs
    · exact H.support Z
    · exact supportedOn_zero Z
  · by_cases h : p Z
    · rw [if_pos h] at hZ; exact H.range Z hZ
    · rw [if_neg h] at hZ; exact absurd rfl hZ
  · refine (sum_le_sum fun Z _ => ?_).trans (H.strength x)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

theorem grow_subset (γ : Fin (numColors r₀)) (Z : Finset (Site L)) :
    (torusLabels L r₀).grow γ Z ⊆ thicken Z r₀ := fun x hx => by
  rcases TermLabels.mem_grow.mp hx with hx | ⟨Y, -, h2, h3⟩
  · exact subset_thicken Z r₀ hx
  · exact (diamLE_supp Y).subset_thicken h2 h3

/-- **The cones of the stages on the torus.** -/
theorem reach_subset (l : Stages (numColors r₀)) (Z : Finset (Site L)) :
    (torusLabels L r₀).reach l Z ⊆ thicken Z (l.length * r₀) := by
  induction l generalizing Z with
  | nil => exact subset_thicken Z _
  | cons f l ih =>
    refine (ih _).trans ((thicken_mono (grow_subset f.1 Z) le_rfl).trans
      ((thicken_thicken_subset Z r₀ _).trans (thicken_mono Subset.rfl (le_of_eq ?_))))
    rw [List.length_cons]
    ring

/-- The number of sites of a cone depends only on the number of stages, on `r₀` and on the diameter. -/
theorem card_reach_le (l : Stages (numColors r₀)) {d : ℕ} (hZ : DiamLE Z d) :
    #((torusLabels L r₀).reach l Z) ≤ (2 * (d + 2 * (l.length * r₀)) + 1) ^ 2 :=
  (card_le_card (reach_subset l Z)).trans (card_le_of_diamLE (hZ.thicken _))

theorem card_reach_supp_le (l : Stages (numColors r₀)) (Z : Finset (Site L)) :
    #((torusLabels L r₀).reach l ((torusLabels L r₀).supp Z)) ≤ (2 * (r₀ + 2 * (l.length * r₀)) + 1) ^ 2 :=
  card_reach_le l (diamLE_supp Z)

/-- The coefficients of the residual generator on the torus lie near the set that labels them. -/
theorem supportedOn_resid {h : Finset (Site L) → Op (Site L) q} (hh : (torusLabels L r₀).Terms h b) (k : ℕ)
    (Z : Finset (Site L)) (m : ℕ) : SupportedOn (thicken Z ((suzuki (numColors r₀) k).length * r₀))
      ((torusLabels L r₀).resid h k Z m) :=
  (hh.supportedOn_resid k Z m).mono ((reach_subset _ _).trans (thicken_mono (supp_subset Z) le_rfl))

/-- **Locality on the torus.** The coefficients depend only on the terms on the sets near the label. The
terms on sets of diameter above `r₀` vanish for all interactions of range `r₀`. -/
theorem resid_congr {h h' : Finset (Site L) → Op (Site L) q} {k : ℕ} {Z : Finset (Site L)}
    (h0 : ∀ Y, ¬ DiamLE Y r₀ → h Y = h' Y)
    (h1 : ∀ Y ⊆ thicken Z ((suzuki (numColors r₀) k).length * r₀), h Y = h' Y) (m : ℕ) :
    (torusLabels L r₀).resid h k Z m = (torusLabels L r₀).resid h' k Z m := by
  refine TermLabels.resid_congr (fun Y hY => ?_) m
  by_cases hd : DiamLE Y r₀
  · rw [supp_eq hd] at hY
    exact h1 Y (hY.trans ((reach_subset _ _).trans (thicken_mono (supp_subset Z) le_rfl)))
  · exact h0 Y hd

end torusLabels
end Torus

end GibbsDepth
