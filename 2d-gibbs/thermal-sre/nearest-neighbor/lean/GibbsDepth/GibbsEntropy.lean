import GibbsDepth.Twirl
import GibbsDepth.Spectral
import Gibbs.Quantum.Additivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Lemma 5: an entropy bound for a Gibbs state

If the terms of `K` at every site have total norm at most `b`, then the largest eigenvalue of the
Gibbs state `e^{-K} / Tr e^{-K}` of `n` spins is at most `exp (-3 n e^{-8 (1 + b)})`
(`gibbs_norm_le`). There is no assumption on the geometry or on the size of the supports.

The proof follows Section 6.3. Start in a pure ground state and visit the spins in order. At each
visit a unitary on the new spin is applied with probability `p`.

* The energy grows by at most `2 p b` per visit (`GibbsEntropy.energy_visit`).
* The spins have the same entropy as the coins, whose state is the Gram matrix of the weighted pure
  states. Measuring the visited spins in the eigenbases of their unitaries writes this Gram matrix as
  a sum, over the outcomes, of product states of the new coin and the earlier coins. The conditional
  entropy of the new coin is concave (`GibbsEntropy.sum_condEntropy_le`), so the entropy grows by
  at least the average of the binary entropies in Eq. (83) (`GibbsEntropy.entropy_visit`).
* The unitary is the best of the `q²` Weyl operators, on average over the outcomes
  (`GibbsEntropy.exists_weyl`). We keep the identity in the average (82), which is then `1 / q`.
* The Gibbs variational principle turns the final state into the bound
  (`GibbsEntropy.norm_gibbs_le_of_state`).
-/

noncomputable section
open Matrix Finset CkgGap Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GibbsEntropy

/-! ### Superadditivity of the conditional entropy -/

section Entropy
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem xlogx_of_nonneg {x : ℝ} (hx : 0 ≤ x) : xlogx x = x * Real.log x := by
  unfold xlogx
  split_ifs with h
  · rw [le_antisymm h hx, zero_mul]
  · rfl

theorem xlogx_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xlogx (x * y) = y * xlogx x + x * xlogx y := by
  rw [xlogx_of_nonneg hx, xlogx_of_nonneg hy, xlogx_of_nonneg (mul_nonneg hx hy)]
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  rw [Real.log_mul hx'.ne' hy'.ne']
  ring

theorem vnEntropy_zero (h : (0 : Matrix n n ℂ).PosSemidef) : vnEntropy h = 0 := by
  have : h.1.eigenvalues = 0 := h.1.eigenvalues_eq_zero_iff.mpr rfl
  simp [vnEntropy, this, xlogx]

theorem condEntropy_congr {A B : Matrix (n × m) (n × m) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (h : A = B) : condEntropy hA = condEntropy hB := by
  subst h; rfl

theorem posDef_add_smul_one {A : Matrix n n ℂ} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
  PosDef.posSemidef_add hA (posDef_smul_real PosDef.one hε)

theorem vnEntropy_add_smul_one {A : Matrix n n ℂ} (hA : A.PosSemidef) {ε : ℝ}
    (h : (A + (ε : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) :
    vnEntropy h = -∑ i, xlogx (hA.1.eigenvalues i + ε) := by
  refine vnEntropy_eq_of_unitary_diag h hA.1.eigenvectorUnitary.2 _ ?_
  have h1 : A = (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    hA.1.spectral_theorem
  have h2 : (1 : Matrix n n ℂ) = (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    (Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2).symm
  have h3 : diagonal (fun i => ((hA.1.eigenvalues i + ε : ℝ) : ℂ)) =
      diagonal (fun i => (hA.1.eigenvalues i : ℂ)) + (ε : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    simp only [diagonal_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [h3, Matrix.mul_add, Matrix.add_mul, ← h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← h2]

theorem condEntropy_add_smul_one {A : Matrix (n × m) (n × m) ℂ} (hA : A.PosSemidef) {ε : ℝ}
    (h : (A + (ε : ℂ) • (1 : Matrix (n × m) (n × m) ℂ)).PosSemidef) :
    condEntropy h = -∑ i, xlogx (hA.1.eigenvalues i + ε) -
      -∑ i, xlogx ((posSemidef_matPtrace1 hA).1.eigenvalues i + Fintype.card n * ε) := by
  have e : matPtrace1 (A + (ε : ℂ) • (1 : Matrix (n × m) (n × m) ℂ)) =
      matPtrace1 A + ((Fintype.card n * ε : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
    rw [matPtrace1_add, matPtrace1_smul, matPtrace1_one, smul_smul]
    push_cast
    rw [mul_comm]
  rw [condEntropy, vnEntropy_add_smul_one hA h, vnEntropy_congr _ (e ▸ posSemidef_matPtrace1 h) e,
    vnEntropy_add_smul_one (posSemidef_matPtrace1 hA)]

theorem tendsto_vnEntropy {A : Matrix n n ℂ} (hA : A.PosSemidef) {l : Filter ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun ε => -∑ i, xlogx (hA.1.eigenvalues i + f ε)) l (𝓝 (vnEntropy hA)) := by
  refine (tendsto_finset_sum _ fun i _ => ?_).neg
  have h := (continuous_xlogx.tendsto _).comp (hf.const_add (hA.1.eigenvalues i))
  rwa [add_zero] at h

variable [Nonempty n]

theorem condEntropy_posDef {A : Matrix (n × m) (n × m) ℂ} (hA : A.PosDef) :
    condEntropy hA.posSemidef =
      -relEntropyPD hA (matKron_posDef (PosDef.one (n := n)) (posDef_matPtrace1 hA)) := by
  have h1 : hermFn (PosDef.one (n := n) (R := ℂ)).1 Real.log = 0 := by
    rw [hermFn_eq_of_unitary_diag (PosDef.one (n := n) (R := ℂ)).1 (one_mem _) (fun _ => 1)
      (by simp) Real.log]
    simp
  have h2 : (matPtrace1 A * hermFn (posDef_matPtrace1 hA).1 Real.log).trace.re =
      -vnEntropy (posSemidef_matPtrace1 hA.posSemidef) := by
    have h := relEntropy_eq_relEntropyPD (posDef_matPtrace1 hA) (posDef_matPtrace1 hA)
    rw [relEntropy, relEntropyPD, sub_self, Matrix.mul_zero, trace_zero, Complex.zero_re,
      sub_eq_zero] at h
    exact h.symm
  have h3 : matKron (0 : Matrix n n ℂ) (1 : Matrix m m ℂ) = 0 := by ext; simp [matKron]
  rw [← relEntropy_eq_relEntropyPD, relEntropy,
    matKron_hermFn_log PosDef.one (posDef_matPtrace1 hA), h1, h3, zero_add, trace_mul_matKron_right,
    h2, condEntropy]
  ring

/-- Superadditivity of the conditional entropy of the first factor, without normalization. For
normalized states it is concavity. -/
theorem condEntropy_add_le {A B : Matrix (n × m) (n × m) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : condEntropy hA + condEntropy hB ≤ condEntropy (hA.add hB) := by
  -- for positive definite matrices this is joint convexity of the relative entropy
  have posDef : ∀ {A B : Matrix (n × m) (n × m) ℂ} (hA : A.PosDef) (hB : B.PosDef),
      condEntropy hA.posSemidef + condEntropy hB.posSemidef ≤
        condEntropy (hA.add hB).posSemidef := by
    intro A B hA hB
    have h := relEntropyPD_add_le hA hB
      (matKron_posDef (PosDef.one (n := n)) (posDef_matPtrace1 hA))
      (matKron_posDef (PosDef.one (n := n)) (posDef_matPtrace1 hB))
    rw [relEntropyPD_congr _ _ (hA.add hB)
      (matKron_posDef (PosDef.one (n := n)) (posDef_matPtrace1 (hA.add hB))) rfl
      (by rw [matPtrace1_add, matKron_add_right])] at h
    rw [condEntropy_posDef hA, condEntropy_posDef hB, condEntropy_posDef (hA.add hB)]
    linarith
  -- the general case follows by continuity
  have lim : ∀ c : ℝ, Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := fun c => by
    have h := (continuous_const_mul c).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have l0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := by simpa using lim 1
  refine le_of_tendsto_of_tendsto
    (((tendsto_vnEntropy hA l0).sub (tendsto_vnEntropy (posSemidef_matPtrace1 hA)
      (lim (Fintype.card n)))).add
      ((tendsto_vnEntropy hB l0).sub (tendsto_vnEntropy (posSemidef_matPtrace1 hB)
        (lim (Fintype.card n)))))
    ((tendsto_vnEntropy (hA.add hB) (lim 2)).sub
      (tendsto_vnEntropy (posSemidef_matPtrace1 (hA.add hB)) (lim (Fintype.card n * 2)))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hAε := posDef_add_smul_one hA hε
  have hBε := posDef_add_smul_one hB hε
  have e : A + (ε : ℂ) • (1 : Matrix (n × m) (n × m) ℂ) + (B + (ε : ℂ) • 1) =
      A + B + ((2 * ε : ℝ) : ℂ) • (1 : Matrix (n × m) (n × m) ℂ) := by
    push_cast
    rw [two_mul, add_smul]
    abel
  have h := posDef hAε hBε
  rw [condEntropy_congr _ (e ▸ (hAε.add hBε).posSemidef) e, condEntropy_add_smul_one hA,
    condEntropy_add_smul_one hB, condEntropy_add_smul_one (hA.add hB), ← mul_assoc] at h
  exact h

theorem sum_condEntropy_le {X : Type*} (s : Finset X) {A : X → Matrix (n × m) (n × m) ℂ}
    (hA : ∀ x, (A x).PosSemidef) (h : (∑ x ∈ s, A x).PosSemidef) :
    ∑ x ∈ s, condEntropy (hA x) ≤ condEntropy h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : matPtrace1 (∑ x ∈ (∅ : Finset X), A x) = 0 := by ext; simp [matPtrace1]
    rw [sum_empty, condEntropy, vnEntropy_congr h PosSemidef.zero sum_empty,
      vnEntropy_congr (posSemidef_matPtrace1 h) PosSemidef.zero e, vnEntropy_zero, vnEntropy_zero,
      sub_zero]
  | insert a s ha ih =>
    have hs : (∑ x ∈ s, A x).PosSemidef := posSemidef_sum s fun x _ => hA x
    rw [sum_insert ha, condEntropy_congr h ((hA a).add hs) (sum_insert ha)]
    exact (add_le_add_right (ih hs) _).trans (condEntropy_add_le (hA a) hs)

omit [Nonempty n] in
/-- The conditional entropy of a product `W ⊗ N`, without normalization. -/
theorem condEntropy_matKron {W : Matrix n n ℂ} {N : Matrix m m ℂ} (hW : W.PosSemidef)
    (hN : N.PosSemidef) (h : (matKron W N).PosSemidef) :
    condEntropy h = N.trace.re * (xlogx W.trace.re - ∑ i, xlogx (hW.1.eigenvalues i)) := by
  set U : Matrix n n ℂ := (hW.1.eigenvectorUnitary : Matrix n n ℂ)
  set V : Matrix m m ℂ := (hN.1.eigenvectorUnitary : Matrix m m ℂ)
  set w := hW.1.eigenvalues
  set v := hN.1.eigenvalues
  have hw0 : ∀ i, 0 ≤ w i := hW.eigenvalues_nonneg
  have hv0 : ∀ j, 0 ≤ v j := hN.eigenvalues_nonneg
  have hU : U ∈ unitaryGroup n ℂ := hW.1.eigenvectorUnitary.2
  have hV : V ∈ unitaryGroup m ℂ := hN.1.eigenvectorUnitary.2
  have eW : W = U * diagonal (fun i => (w i : ℂ)) * Uᴴ := hW.1.spectral_theorem
  have eN : N = V * diagonal (fun j => (v j : ℂ)) * Vᴴ := hN.1.spectral_theorem
  have tW : W.trace = ((∑ i, w i : ℝ) : ℂ) := by
    rw [hW.1.trace_eq_sum_eigenvalues, Complex.ofReal_sum]; rfl
  have tN : N.trace = ((∑ i, v i : ℝ) : ℂ) := by
    rw [hN.1.trace_eq_sum_eigenvalues, Complex.ofReal_sum]; rfl
  have h1 : vnEntropy h = -∑ p : n × m, xlogx (w p.1 * v p.2) := by
    refine vnEntropy_eq_of_unitary_diag h (matKron_unitary hU hV) _ ?_
    conv_lhs => rw [eW, eN]
    rw [matKron_conjTranspose, ← matKron_mul, ← matKron_mul, matKron_diagonal]
    simp only [Complex.ofReal_mul]
  have h2 : vnEntropy (posSemidef_matPtrace1 h) = -∑ j, xlogx ((∑ i, w i) * v j) := by
    refine vnEntropy_eq_of_unitary_diag _ hV _ ?_
    rw [matPtrace1_matKron, tW]
    conv_lhs => rw [eN]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    ext j
    simp
  rw [condEntropy, h1, h2, tW, tN, Complex.ofReal_re, Complex.ofReal_re,
    Fintype.sum_prod_type_right, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [xlogx_mul (hw0 _) (hv0 j), xlogx_mul (sum_nonneg fun i _ => hw0 i) (hv0 j),
    sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The scalar inequality behind Eq. (83), without normalization: `w₀` and `w₁` are the eigenvalues
of a mixture of two pure states with the weights `1 - p` and `p`. -/
theorem binary_gain {p w₀ w₁ : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁)
    (hd : w₀ * w₁ ≤ p * (1 - p) * (w₀ + w₁) ^ 2) :
    Real.log (1 / p) * (w₀ * w₁) ≤
      (w₀ + w₁) * (xlogx (w₀ + w₁) - (xlogx w₀ + xlogx w₁)) := by
  wlog h : w₀ ≤ w₁ generalizing w₀ w₁
  · have := this h₁ h₀ (by linarith) (le_of_not_ge h)
    rwa [mul_comm w₁, add_comm w₁, add_comm (xlogx w₁)] at this
  rcases h₀.eq_or_lt with rfl | hw0
  · simp [xlogx_of_nonneg]
  have hw1 : 0 < w₁ := hw0.trans_le h
  have ht : 0 < w₀ + w₁ := by linarith
  -- the smaller eigenvalue is at most the smaller weight
  have hle : w₀ ≤ p * (w₀ + w₁) := by
    by_contra hc
    rw [not_le] at hc
    have h1 : 0 ≤ w₁ - p * (w₀ + w₁) := by nlinarith
    have h2 : (w₀ - p * (w₀ + w₁)) * (w₁ - p * (w₀ + w₁)) ≤ 0 := by nlinarith
    have h3 : w₁ - p * (w₀ + w₁) ≤ 0 := by
      by_contra h4
      rw [not_le] at h4
      nlinarith [mul_pos (sub_pos.mpr hc) h4]
    nlinarith
  have l1 : Real.log (1 / p) ≤ Real.log (w₀ + w₁) - Real.log w₀ := by
    rw [← Real.log_div ht.ne' hw0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hp hw0]
    linarith
  have l2 : 0 ≤ Real.log (w₀ + w₁) - Real.log w₁ :=
    sub_nonneg.mpr (Real.log_le_log hw1 (by linarith))
  have l3 : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have l4 : w₀ * Real.log (1 / p) ≤ xlogx (w₀ + w₁) - (xlogx w₀ + xlogx w₁) := by
    rw [xlogx_of_nonneg ht.le, xlogx_of_nonneg h₀, xlogx_of_nonneg h₁]
    linarith [mul_le_mul_of_nonneg_left l1 h₀, mul_nonneg h₁ l2]
  calc Real.log (1 / p) * (w₀ * w₁) = w₁ * (w₀ * Real.log (1 / p)) := by ring
    _ ≤ (w₀ + w₁) * (w₀ * Real.log (1 / p)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h₀ l3)
    _ ≤ _ := mul_le_mul_of_nonneg_left l4 ht.le

end Entropy

/-! ### One visit -/

section Visit
variable {ι C : Type*} {p : ℝ}

theorem sqrt_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) * √x = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The two pure states of a mixture as the columns of a matrix, with the weights `1 - p`
and `p`. -/
def branches (p : ℝ) (φ φ' : ι → ℂ) : Matrix ι (Fin 2) ℂ :=
  of fun i b => if b = 0 then (√(1 - p) : ℂ) * φ i else (√p : ℂ) * φ' i

/-- Two copies of an ensemble, with the weights `1 - p` and `p`. Each column is a weighted pure
state, and the first component of the column index is the value of a new coin. -/
def stack (p : ℝ) (A B : Matrix ι C ℂ) : Matrix ι (Fin 2 × C) ℂ :=
  of fun i b => if b.1 = 0 then (√(1 - p) : ℂ) * A i b.2 else (√p : ℂ) * B i b.2

/-- Eqs. (80) and (83) without normalization: the information about a coin that decides between the
pure states `φ` and `φ'`, in a product with a state `N` of the earlier coins. -/
theorem condEntropy_branches [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    (hp : 0 < p) (hp2 : p ≤ 1 / 2) {φ φ' : ι → ℂ} (hφ : vnorm φ' = vnorm φ) {N : Matrix C C ℂ}
    (hN : N.PosSemidef) (h : (matKron ((branches p φ φ')ᴴ * branches p φ φ') N).PosSemidef) :
    p * (1 - p) * Real.log (1 / p) *
      (N.trace.re * (vnorm φ ^ 2 - ‖star φ ⬝ᵥ φ'‖ ^ 2 / vnorm φ ^ 2)) ≤ condEntropy h := by
  set W := (branches p φ φ')ᴴ * branches p φ φ' with hWdef
  have hW : W.PosSemidef := posSemidef_conjTranspose_mul_self _
  have hs0 := sqrt_mul_sqrt (x := 1 - p) (by linarith)
  have hs1 := sqrt_mul_sqrt hp.le
  -- the entries, the determinant and the trace of the Gram matrix
  have entry : ∀ (a b : ℝ) (u v : ι → ℂ), ∑ i, star ((a : ℂ) * u i) * ((b : ℂ) * v i) =
      (a : ℂ) * b * (star u ⬝ᵥ v) := fun a b u v => by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [star_mul', Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    ring
  have w00 : W 0 0 = (((1 - p) * vnorm φ ^ 2 : ℝ) : ℂ) := by
    rw [hWdef, mul_apply]
    simp only [conjTranspose_apply, branches, of_apply, if_true]
    rw [entry, star_dotProduct_self, hs0, Complex.ofReal_mul]
  have w11 : W 1 1 = ((p * vnorm φ ^ 2 : ℝ) : ℂ) := by
    rw [hWdef, mul_apply]
    simp only [conjTranspose_apply, branches, of_apply, one_ne_zero, if_false]
    rw [entry, star_dotProduct_self, hφ, hs1, Complex.ofReal_mul]
  have w01 : W 0 1 = (√(1 - p) : ℂ) * √p * (star φ ⬝ᵥ φ') := by
    rw [hWdef, mul_apply]
    simp only [conjTranspose_apply, branches, of_apply, one_ne_zero, if_true, if_false]
    rw [entry]
  have w10 : W 1 0 = star (W 0 1) := (hW.1.apply 1 0).symm
  have hdet : W.det = ((p * (1 - p) * ((vnorm φ ^ 2) ^ 2 - ‖star φ ⬝ᵥ φ'‖ ^ 2) : ℝ) : ℂ) := by
    have e : W 0 1 * W 1 0 = ((p * (1 - p) * ‖star φ ⬝ᵥ φ'‖ ^ 2 : ℝ) : ℂ) := by
      rw [w10, w01, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
      calc _ = ((√(1 - p) : ℂ) * √(1 - p)) * ((√p : ℂ) * √p) *
            ((star φ ⬝ᵥ φ') * (starRingEnd ℂ) (star φ ⬝ᵥ φ')) := by ring
        _ = _ := by rw [hs0, hs1, Complex.mul_conj']; push_cast; ring
    rw [det_fin_two, e, w00, w11]
    push_cast
    ring
  have htr : W.trace = ((vnorm φ ^ 2 : ℝ) : ℂ) := by
    rw [trace_fin_two, w00, w11]
    push_cast
    ring
  -- the two eigenvalues
  have esum : hW.1.eigenvalues 0 + hW.1.eigenvalues 1 = vnorm φ ^ 2 := by
    have h1 := hW.1.trace_eq_sum_eigenvalues
    rw [htr, Fin.sum_univ_two] at h1
    exact Complex.ofReal_injective ((Complex.ofReal_add _ _).trans h1.symm)
  have eprod : hW.1.eigenvalues 0 * hW.1.eigenvalues 1 =
      p * (1 - p) * ((vnorm φ ^ 2) ^ 2 - ‖star φ ⬝ᵥ φ'‖ ^ 2) := by
    have h1 := hW.1.det_eq_prod_eigenvalues
    rw [hdet, Fin.prod_univ_two] at h1
    exact Complex.ofReal_injective ((Complex.ofReal_mul _ _).trans h1.symm)
  have e0 := hW.eigenvalues_nonneg 0
  have e1 := hW.eigenvalues_nonneg 1
  have gain := binary_gain hp hp2 e0 e1 (by
    rw [eprod, esum]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖star φ ⬝ᵥ φ'‖])
      (mul_nonneg hp.le (by linarith)))
  rw [esum, eprod] at gain
  rw [condEntropy_matKron hW hN h, htr, Complex.ofReal_re, Fin.sum_univ_two, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Complex.nonneg_iff.mp hN.trace_nonneg).1
  have ht := sq_nonneg (vnorm φ)
  generalize vnorm φ ^ 2 = t at gain esum ht ⊢
  rcases ht.eq_or_lt with rfl | h0
  · -- an outcome of probability zero
    have z0 : hW.1.eigenvalues 0 = 0 := by linarith
    have z1 : hW.1.eigenvalues 1 = 0 := by linarith
    simp [z0, z1, xlogx]
  · refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ gain) h0
    field_simp

theorem mul_stack [Fintype ι] (p : ℝ) (Q : Matrix ι ι ℂ) (A B : Matrix ι C ℂ) :
    Q * stack p A B = stack p (Q * A) (Q * B) := by
  ext i b
  simp only [mul_apply, stack, of_apply]
  split_ifs <;> rw [mul_sum] <;> exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem stack_mul_conjTranspose [Fintype C] (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B : Matrix ι C ℂ) :
    stack p A B * (stack p A B)ᴴ = ((1 - p : ℝ) : ℂ) • (A * Aᴴ) + (p : ℂ) • (B * Bᴴ) := by
  rw [← sqrt_mul_sqrt hp, ← sqrt_mul_sqrt (sub_nonneg.mpr hp1)]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, mul_apply, mul_apply, mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [stack, of_apply, conjTranspose_apply, if_true, one_ne_zero, if_false, smul_eq_mul,
    mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1 <;> exact sum_congr rfl fun c _ => by ring

theorem matPtrace1_stack [Fintype ι] (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B : Matrix ι C ℂ) :
    matPtrace1 ((stack p A B)ᴴ * stack p A B) =
      ((1 - p : ℝ) : ℂ) • (Aᴴ * A) + (p : ℂ) • (Bᴴ * B) := by
  rw [← sqrt_mul_sqrt hp, ← sqrt_mul_sqrt (sub_nonneg.mpr hp1)]
  ext c d
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, matPtrace1, Fin.sum_univ_two,
    mul_apply, mul_apply, mul_apply, mul_apply]
  simp only [stack, of_apply, conjTranspose_apply, if_true, one_ne_zero, if_false, smul_eq_mul,
    mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1 <;> exact sum_congr rfl fun i _ => by ring

/-- If the spins are in the pure state `φ` or `φ'`, with the same amplitudes `c` for the earlier
coins, then the state of all coins is a product. -/
theorem gram_stack_vecMulVec [Fintype ι] (p : ℝ) (φ φ' : ι → ℂ) (c : C → ℂ) :
    (stack p (vecMulVec φ c) (vecMulVec φ' c))ᴴ * stack p (vecMulVec φ c) (vecMulVec φ' c) =
      matKron ((branches p φ φ')ᴴ * branches p φ φ') (vecMulVec (star c) c) := by
  have h1 : stack p (vecMulVec φ c) (vecMulVec φ' c) =
      of fun i b => branches p φ φ' i b.1 * c b.2 := by
    ext i b
    simp only [stack, branches, of_apply, vecMulVec_apply]
    split_ifs <;> ring
  rw [h1]
  ext a b
  simp only [mul_apply, conjTranspose_apply, of_apply, matKron, vecMulVec_apply, Pi.star_apply,
    star_mul', sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem trace_vecMulVec_star [Fintype C] [DecidableEq C] (c : C → ℂ) :
    (vecMulVec (star c) c).trace = ((vnorm c ^ 2 : ℝ) : ℂ) := by
  rw [trace_vecMulVec, star_dotProduct_self]

theorem gram_unitary_mul [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (M : Matrix ι C ℂ) : (U * M)ᴴ * (U * M) = Mᴴ * M := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← star_eq_conjTranspose U,
    Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

/-- A complete measurement decomposes a Gram matrix. -/
theorem sum_gram_mul {X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] {Q : X → Matrix ι ι ℂ}
    (hQ : ∑ x, (Q x)ᴴ * Q x = 1) (M : Matrix ι C ℂ) : ∑ x, (Q x * M)ᴴ * (Q x * M) = Mᴴ * M := by
  have h : ∀ x, (Q x * M)ᴴ * (Q x * M) = Mᴴ * ((Q x)ᴴ * Q x) * M := fun x => by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [sum_congr rfl fun x _ => h x, ← Matrix.sum_mul, ← Matrix.mul_sum, hQ, Matrix.mul_one]

/-- Eqs. (79), (81) and (83). The columns of `M` are the weighted pure states of the ensemble before
the visit. After the outcome `x` of the measurement `Q` of the visited spins, the spins are in the
pure state `φ x`, and the earlier coins contribute only the amplitudes `c x`. A new coin applies `U`
with probability `p`. The entropy grows by at least the average over `x` of the information about
the new coin in the state `φ x`. -/
theorem entropy_visit {X : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
    [Fintype X] (hp : 0 < p) (hp2 : p ≤ 1 / 2) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) {M : Matrix ι C ℂ} {Q : X → Matrix ι ι ℂ}
    (hQ : ∑ x, (Q x)ᴴ * Q x = 1) (hQU : ∀ x, Q x * U = U * Q x) {φ : X → ι → ℂ} {c : X → C → ℂ}
    (hM : ∀ x, Q x * M = vecMulVec (φ x) (c x)) :
    vnEntropy (posSemidef_conjTranspose_mul_self M) + p * (1 - p) * Real.log (1 / p) *
        ∑ x, vnorm (c x) ^ 2 *
          (vnorm (φ x) ^ 2 - ‖star (φ x) ⬝ᵥ (U *ᵥ φ x)‖ ^ 2 / vnorm (φ x) ^ 2) ≤
      vnEntropy (posSemidef_conjTranspose_mul_self (stack p M (U * M))) := by
  set G := (stack p M (U * M))ᴴ * stack p M (U * M) with hG
  have hGp : G.PosSemidef := posSemidef_conjTranspose_mul_self _
  -- without the new coin, the coins are in their old state
  have h1 : matPtrace1 G = Mᴴ * M := by
    rw [hG, matPtrace1_stack hp.le (by linarith), gram_unitary_mul hU, ← add_smul,
      ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  -- the measurement decomposes the state of the coins into products
  let W : X → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    (branches p (φ x) (U *ᵥ φ x))ᴴ * branches p (φ x) (U *ᵥ φ x)
  let N : X → Matrix C C ℂ := fun x => vecMulVec (star (c x)) (c x)
  have h2 : ∀ x, (Q x * stack p M (U * M))ᴴ * (Q x * stack p M (U * M)) =
      matKron (W x) (N x) := fun x => by
    have e : Q x * (U * M) = vecMulVec (U *ᵥ φ x) (c x) := by
      rw [← Matrix.mul_assoc, hQU, Matrix.mul_assoc, hM, mul_vecMulVec]
    rw [mul_stack, hM, e, gram_stack_vecMulVec]
  have h3 : G = ∑ x, matKron (W x) (N x) := by
    rw [← sum_congr rfl fun x _ => h2 x, sum_gram_mul hQ]
  have h4 : ∀ x, (matKron (W x) (N x)).PosSemidef := fun x =>
    h2 x ▸ posSemidef_conjTranspose_mul_self _
  have hN : ∀ x, (N x).PosSemidef := fun x => by
    simpa only [N, star_star] using posSemidef_vecMulVec_self_star (star (c x))
  have h5 := sum_condEntropy_le univ h4 (h3 ▸ hGp)
  rw [condEntropy_congr (h3 ▸ hGp) hGp h3.symm, condEntropy,
    vnEntropy_congr _ (posSemidef_conjTranspose_mul_self M) h1] at h5
  have h6 : p * (1 - p) * Real.log (1 / p) * ∑ x, vnorm (c x) ^ 2 *
      (vnorm (φ x) ^ 2 - ‖star (φ x) ⬝ᵥ (U *ᵥ φ x)‖ ^ 2 / vnorm (φ x) ^ 2) ≤
      ∑ x, condEntropy (h4 x) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := condEntropy_branches hp hp2 (vnorm_unitary_mulVec hU (φ x)) (hN x) (h4 x)
    rwa [trace_vecMulVec_star, Complex.ofReal_re] at h
  linarith

end Visit

/-! ### The choice of the unitary -/

/-- A unitary matrix `u` has a complete measurement after which `u` acts as a phase: its spectral
projections. -/
theorem exists_eigenmeasurement {m : Type} [Fintype m] [DecidableEq m] {u : Matrix m m ℂ}
    (hu : u ∈ unitary (Matrix m m ℂ)) :
    ∃ (T : Type) (_ : Fintype T) (r : T → Matrix m m ℂ) (z : T → ℂ),
      ∑ t, (r t)ᴴ * r t = 1 ∧ ∀ t, r t * u = z t • r t := by
  letI : CStarAlgebra (Matrix m m ℂ) := {}
  have hn : IsStarNormal u := ⟨by
    rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu]⟩
  -- every function is continuous on the finite spectrum
  have hfin : (spectrum ℂ u).Finite := Matrix.finite_spectrum u
  have hc : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ u) := fun f => hfin.continuousOn f
  haveI : Fintype (spectrum ℂ u) := hfin.fintype
  let g : spectrum ℂ u → ℂ → ℂ := fun t z => if z = t then 1 else 0
  refine ⟨spectrum ℂ u, inferInstance, fun t => cfc (g t) u, fun t => t, ?_, fun t => ?_⟩
  · have h1 : ∀ t : spectrum ℂ u, (cfc (g t) u)ᴴ * cfc (g t) u = cfc (g t) u := fun t => by
      rw [← star_eq_conjTranspose, ← cfc_star, ← cfc_mul _ _ u (hc _) (hc _)]
      congr 1
      funext z
      simp only [g]
      split_ifs <;> simp
    rw [sum_congr rfl fun t _ => h1 t, ← cfc_sum_univ g u fun t => hc _, ← cfc_one ℂ u]
    refine cfc_congr fun z hz => ?_
    simp only [g, Finset.sum_apply, Pi.one_apply]
    rw [sum_eq_single (⟨z, hz⟩ : spectrum ℂ u)
      (fun t _ ht => if_neg fun h => ht (Subtype.ext h.symm)) (by simp), if_pos rfl]
  · have h2 : cfc (g t) u * u = cfc (g t) u * cfc (id : ℂ → ℂ) u := by rw [cfc_id ℂ u]
    refine h2.trans ?_
    rw [← cfc_mul _ _ u (hc _) (hc _), ← cfc_smul _ _ u (hc _)]
    congr 1
    funext z
    simp only [g, id]
    split_ifs with h
    · simp [h]
    · simp

theorem norm_le_trace {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  have h : A.trace.re = ∑ i, hA.1.eigenvalues i := by
    rw [hA.1.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl
  rw [h]
  conv_lhs => rw [← hermFn_eq_spectral hA.1]
  refine norm_hermFn_le hA.1 (sum_nonneg fun i _ => hA.eigenvalues_nonneg i) fun i => ?_
  rw [id, abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (mem_univ i)

/-- Eq. (82) without normalization, and with the identity among the `q²` Weyl operators of the spin
at `x`: the average of `|⟨φ, U φ⟩|²` is at most `‖φ‖⁴ / q`. -/
theorem sum_weyl_sq_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (x : V)
    (φ : Word V q → ℂ) :
    ∑ w : ({x} : Finset V) → Fin q × Fin q, ‖star φ ⬝ᵥ (weyl w *ᵥ φ)‖ ^ 2 ≤
      q * (vnorm φ ^ 2) ^ 2 := by
  rcases isEmpty_or_nonempty (Word V q) with hV | ⟨⟨i⟩⟩
  · have : φ = 0 := Subsingleton.elim _ _
    simp [this, vnorm_zero]
  have hq : (q : ℂ) ≠ 0 := by simpa using pow_card_ne_zero ({x} : Finset V) i
  have hq' : (0 : ℝ) < q := by
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    positivity
  -- the average is the quadratic form of a partial trace of `|φ⟩⟨φ|`
  have h1 : ∀ w : ({x} : Finset V) → Fin q × Fin q, ‖star φ ⬝ᵥ (weyl w *ᵥ φ)‖ ^ 2 =
      quad (weyl w * ket φ * (weyl w)ᴴ) φ := fun w => by
    have h2 : star (weyl w *ᵥ φ) ⬝ᵥ φ = star (star φ ⬝ᵥ (weyl w *ᵥ φ)) := by
      rw [star_dotProduct]
    rw [mul_ket_mul, quad, ket, vecMulVec_mulVec, dotProduct_smul, h2, op_smul_eq_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : ∑ w : ({x} : Finset V) → Fin q × Fin q, quad (weyl w * ket φ * (weyl w)ᴴ) φ =
      (q : ℝ) ^ 2 * quad (expect {x} (ket φ)) φ := by
    have e : ∑ w : ({x} : Finset V) → Fin q × Fin q, weyl w * ket φ * (weyl w)ᴴ =
        (((q : ℝ) ^ 2 : ℝ) : ℂ) • expect {x} (ket φ) := by
      rw [← average_weyl, smul_smul]
      push_cast
      rw [card_singleton, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
    rw [← quad_real_smul, ← e]
    simp only [quad, sum_mulVec, dotProduct_sum, Complex.re_sum]
  have h4 : ‖expect {x} (ket φ)‖ ≤ (q : ℝ)⁻¹ * vnorm φ ^ 2 := by
    rw [expect_eq_embed]
    refine (norm_embed_le _).trans
      ((norm_le_trace (restrict_posSemidef _ (ket_posSemidef φ))).trans_eq ?_)
    rw [trace_restrict, trace_ket, compl_compl, card_singleton, pow_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [sum_congr rfl fun w _ => h1 w, h3]
  calc (q : ℝ) ^ 2 * quad (expect {x} (ket φ)) φ
      ≤ (q : ℝ) ^ 2 * ((q : ℝ)⁻¹ * vnorm φ ^ 2 * vnorm φ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (le_abs_self _).trans ((abs_quad_le _ _).trans
          (mul_le_mul_of_nonneg_right h4 (by positivity)))
    _ = q * (vnorm φ ^ 2) ^ 2 := by field_simp

/-- One choice for all outcomes `y`: some Weyl operator of the spin at `x` attains at most the mean
over the Weyl operators. The outcome `y` has the state `φ y` and the weight `a y`. -/
theorem exists_weyl {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) (x : V)
    {X : Type*} [Fintype X] (φ : X → Word V q → ℂ) {a : X → ℝ} (ha : ∀ y, 0 ≤ a y) :
    ∃ w : ({x} : Finset V) → Fin q × Fin q, (1 - 1 / q) * ∑ y, a y * vnorm (φ y) ^ 2 ≤
      ∑ y, a y * (vnorm (φ y) ^ 2 -
        ‖star (φ y) ⬝ᵥ (weyl w *ᵥ φ y)‖ ^ 2 / vnorm (φ y) ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  haveI : NeZero q := ⟨by omega⟩
  have hcard : Fintype.card (({x} : Finset V) → Fin q × Fin q) = q ^ 2 := by simp [sq]
  refine (exists_le_of_sum_le (univ_nonempty (α := ({x} : Finset V) → Fin q × Fin q)) ?_).imp
    fun w h => h.2
  rw [sum_const, card_univ, hcard, nsmul_eq_mul, mul_sum, mul_sum, sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, ← sum_div]
  have h : (∑ w : ({x} : Finset V) → Fin q × Fin q, ‖star (φ y) ⬝ᵥ (weyl w *ᵥ φ y)‖ ^ 2) /
      vnorm (φ y) ^ 2 ≤ q * vnorm (φ y) ^ 2 :=
    div_le_of_le_mul₀ (sq_nonneg _) (by positivity)
      ((sum_weyl_sq_le x (φ y)).trans_eq (by ring))
  calc _ = a y * (((q ^ 2 : ℕ) : ℝ) * vnorm (φ y) ^ 2 - q * vnorm (φ y) ^ 2) := by
        push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (ha y)

/-! ### The ensemble after several visits -/

/-- An ensemble of pure states after a visit of each site of `S`, together with a measurement of
these spins. The columns of `M` are the weighted pure states, one for each value of the coins. After
the outcome `x` of the measurement `Q`, the spins are in the pure state `φ x`, and the coins
contribute only the amplitudes `c x`. -/
structure Stage (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) (S : Finset V) where
  C : Type
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  X : Type
  [fintypeX : Fintype X]
  M : Matrix (Word V q) C ℂ
  Q : X → Op V q
  φ : X → Word V q → ℂ
  c : X → C → ℂ
  trace_eq : (M * Mᴴ).trace = 1
  support : ∀ x, SupportedOn S (Q x)
  complete : ∑ x, (Q x)ᴴ * Q x = 1
  pure : ∀ x, Q x * M = vecMulVec (φ x) (c x)

namespace Stage
attribute [instance] fintypeC decidableEqC fintypeX

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {S : Finset V}

/-- The state of the spins. -/
def state (s : Stage V q S) : Op V q := s.M * s.Mᴴ

theorem state_posSemidef (s : Stage V q S) : s.state.PosSemidef :=
  posSemidef_mul_conjTranspose_self s.M

/-- The entropy of the spins. -/
def entropy (s : Stage V q S) : ℝ := vnEntropy s.state_posSemidef

/-- The coins have the same entropy as the spins. -/
theorem entropy_eq (s : Stage V q S) :
    s.entropy = vnEntropy (posSemidef_conjTranspose_mul_self s.M) :=
  vnEntropy_mul_conjTranspose_eq_conjTranspose_mul s.M

theorem entropy_nonneg (s : Stage V q S) : 0 ≤ s.entropy := by
  have hp := s.state_posSemidef
  have h1 : ∑ i, hp.1.eigenvalues i = 1 := by
    have h := hp.1.trace_eq_sum_eigenvalues
    rw [show s.state.trace = 1 from s.trace_eq] at h
    exact Complex.ofReal_injective ((Complex.ofReal_sum _ _).trans
      (h.symm.trans Complex.ofReal_one.symm))
  rw [entropy, vnEntropy, Left.nonneg_neg_iff]
  refine sum_nonpos fun i _ => xlogx_nonpos_of_mem_Icc (hp.eigenvalues_nonneg i) ?_
  rw [← h1]
  exact single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (mem_univ i)

/-- The outcomes of the measurement have total probability one. -/
theorem sum_weights (s : Stage V q S) :
    ∑ x, vnorm (s.c x) ^ 2 * vnorm (s.φ x) ^ 2 = 1 := by
  have h1 : ∀ x, ((s.Q x * s.M)ᴴ * (s.Q x * s.M)).trace =
      ((vnorm (s.c x) ^ 2 * vnorm (s.φ x) ^ 2 : ℝ) : ℂ) := fun x => by
    rw [s.pure, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul,
      smul_eq_mul, trace_vecMulVec_star, star_dotProduct_self]
    push_cast
    ring
  have h2 := congrArg trace (sum_gram_mul s.complete s.M)
  rw [trace_sum, sum_congr rfl fun x _ => h1 x, trace_mul_comm, s.trace_eq] at h2
  exact_mod_cast h2

/-- Before the first visit there is one pure state. -/
def start (ψ : Word V q → ℂ) (hψ : vnorm ψ = 1) : Stage V q ∅ where
  C := Unit
  X := Unit
  M := vecMulVec ψ 1
  Q := fun _ => 1
  φ := fun _ => ψ
  c := fun _ => 1
  trace_eq := by
    have h := trace_ket ψ
    rw [ket, hψ] at h
    rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, star_one, vecMulVec_smul, trace_smul, h]
    simp
  support := fun _ => SupportedOn.one _
  complete := by simp
  pure := fun _ => by simp

theorem start_state (ψ : Word V q → ℂ) (hψ : vnorm ψ = 1) : (start ψ hψ).state = ket ψ := by
  change vecMulVec ψ (1 : Unit → ℂ) * (vecMulVec ψ (1 : Unit → ℂ))ᴴ = _
  rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, star_one, vecMulVec_smul, ket]
  simp

/-- The next visit, Eq. (78): some unitary `U` on the spin at `x`, applied with probability `p`,
increases the entropy by at least `(1 - 1 / q) (1 - p) p log (1 / p)`. -/
theorem exists_visit (s : Stage V q S) {x : V} (hx : x ∉ S) (hq : 2 ≤ q) {p : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) :
    ∃ (s' : Stage V q (insert x S)) (U : Op V q), U ∈ unitary (Op V q) ∧ SupportedOn {x} U ∧
      s'.state = ((1 - p : ℝ) : ℂ) • s.state + (p : ℂ) • (U * s.state * Uᴴ) ∧
      s.entropy + p * (1 - p) * Real.log (1 / p) * (1 - 1 / q) ≤ s'.entropy := by
  obtain ⟨w, hw⟩ := exists_weyl hq x s.φ (a := fun y => vnorm (s.c y) ^ 2) fun y => sq_nonneg _
  rw [s.sum_weights, mul_one] at hw
  have hU := weyl_mem_unitary w
  have hQU : ∀ y, s.Q y * weyl w = weyl w * s.Q y := fun y =>
    (s.support y).mul_comm (supportedOn_weyl w) (disjoint_singleton_right.mpr hx)
  -- also measure the new spin in the eigenbasis of its unitary
  obtain ⟨T, hT, r, z, hr1, hr2⟩ := exists_eigenmeasurement (weylAll_mem_unitary w)
  let R : T → Op V q := fun t => embed {x} (r t)
  have hR1 : ∑ t, (R t)ᴴ * R t = 1 := by
    simp only [R, ← embed_conjTranspose, ← map_mul, ← map_sum, hr1, map_one]
  have hR2 : ∀ t, R t * weyl w = z t • R t := fun t => by
    rw [weyl, ← map_mul, hr2, map_smul]
  refine ⟨{
    C := Fin 2 × s.C
    X := s.X × T
    M := stack p s.M (weyl w * s.M)
    Q := fun y => R y.2 * s.Q y.1
    φ := fun y => R y.2 *ᵥ s.φ y.1
    c := fun y b => (if b.1 = 0 then (√(1 - p) : ℂ) else √p * z y.2) * s.c y.1 b.2
    trace_eq := ?_
    support := fun y => ?_
    complete := ?_
    pure := fun y => ?_ }, weyl w, hU, supportedOn_weyl w, ?_, ?_⟩
  · rw [stack_mul_conjTranspose hp.le (by linarith), trace_add, trace_smul, trace_smul,
      trace_mul_comm (weyl w * s.M), gram_unitary_mul hU, trace_mul_comm _ s.M, s.trace_eq]
    simp
  · exact ((supportedOn_embed _ _).mono (by simp)).mul ((s.support y.1).mono (subset_insert _ _))
  · rw [Fintype.sum_prod_type, ← s.complete]
    exact sum_congr rfl fun y _ => sum_gram_mul hR1 (s.Q y)
  · have h1 : R y.2 * s.Q y.1 * s.M = vecMulVec (R y.2 *ᵥ s.φ y.1) (s.c y.1) := by
      rw [Matrix.mul_assoc, s.pure, mul_vecMulVec]
    have h2 : R y.2 * s.Q y.1 * (weyl w * s.M) =
        z y.2 • vecMulVec (R y.2 *ᵥ s.φ y.1) (s.c y.1) := by
      rw [← h1, ← Matrix.mul_assoc, Matrix.mul_assoc (R y.2), hQU, ← Matrix.mul_assoc (R y.2),
        hR2, Matrix.smul_mul, Matrix.smul_mul]
    rw [mul_stack, h1, h2]
    ext i b
    simp only [stack, of_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · change stack p s.M (weyl w * s.M) * (stack p s.M (weyl w * s.M))ᴴ = _
    rw [stack_mul_conjTranspose hp.le (by linarith), conjTranspose_mul, state]
    simp only [Matrix.mul_assoc]
  · rw [entropy_eq, entropy_eq]
    refine le_trans ?_ (entropy_visit hp hp2 hU s.complete hQU s.pure)
    refine add_le_add_right (mul_le_mul_of_nonneg_left hw ?_) _
    refine mul_nonneg (mul_nonneg hp.le (by linarith)) (Real.log_nonneg ?_)
    rw [le_div_iff₀ hp]
    linarith

end Stage

/-! ### The energy of a visit, and the variational principle -/

/-- Only the terms that meet `x` contribute to the energy change of a unitary on the spin at `x`. -/
theorem norm_conj_sub_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I]
    (k : I → Op V q) (S : I → Finset V) (hS : ∀ a, SupportedOn (S a) (k a)) {x : V} {U : Op V q}
    (hU : U ∈ unitary (Op V q)) (hx : SupportedOn {x} U) :
    ‖Uᴴ * (∑ a, k a) * U - ∑ a, k a‖ ≤ 2 * ∑ a with x ∈ S a, ‖k a‖ := by
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have e : Uᴴ * (∑ a, k a) * U - ∑ a, k a = ∑ a with x ∈ S a, (Uᴴ * k a * U - k a) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · rw [Matrix.mul_assoc, (hS a).mul_comm hx (disjoint_singleton_right.mpr h),
        ← Matrix.mul_assoc, hU', Matrix.one_mul, sub_self]
  rw [e, mul_sum]
  refine norm_sum_le_of_le _ fun a _ => (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hU, ← star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU), two_mul]

section Energy
variable {n : Type*} [Fintype n] [DecidableEq n] {ρ K U : Matrix n n ℂ}

theorem norm_trace_mul_le (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (A : Matrix n n ℂ) :
    ‖(ρ * A).trace‖ ≤ ‖A‖ := by
  simpa [Gibbs.State.mean] using (Gibbs.State.ofMatrix ρ hρ htr).mean_bound A

/-- The energy increase of a visit, Eq. (78). -/
theorem energy_visit (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {p e : ℝ} (hp : 0 ≤ p)
    (h : ‖Uᴴ * K * U - K‖ ≤ e) :
    ((((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (U * ρ * Uᴴ)) * K).trace.re ≤
      (ρ * K).trace.re + p * e := by
  have h1 : (U * ρ * Uᴴ * K).trace = (ρ * (Uᴴ * K * U - K)).trace + (ρ * K).trace := by
    rw [Matrix.mul_sub, trace_sub, sub_add_cancel, Matrix.mul_assoc, Matrix.mul_assoc,
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 := (Complex.re_le_norm _).trans ((norm_trace_mul_le hρ htr (Uᴴ * K * U - K)).trans h)
  rw [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, h1,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.add_re]
  linarith [mul_le_mul_of_nonneg_left h2 hp]

/-- Eq. (84) for any trial state `ρ`, by the Gibbs variational principle. Here `E₀` is a lower bound
on the ground state energy of `K`. -/
theorem norm_gibbs_le_of_state [Nonempty n] (hK : K.IsHermitian) {E₀ : ℝ}
    (hE : ∀ i, E₀ ≤ hK.eigenvalues i) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ‖(trace (NormedSpace.exp (-K)))⁻¹ • NormedSpace.exp (-K)‖ ≤
      Real.exp (-(vnEntropy hρ - (ρ * K).trace.re + E₀)) := by
  let E := Gibbs.Energy.ofHermitian K hK
  have hE' : E.mat = K := Gibbs.Energy.ofHermitian_mat K hK
  have h1 := (Gibbs.State.ofMatrix ρ hρ htr).entropy_nonneg E.gibbs E.faithful
  have h2 : (Gibbs.State.ofMatrix ρ hρ htr).negEntropy = -vnEntropy hρ := by
    rw [vnEntropy, neg_neg]
    exact sum_congr rfl fun i _ => (xlogx_of_nonneg (hρ.eigenvalues_nonneg i)).symm
  rw [E.entropy_formula, hE', Gibbs.State.mean, Gibbs.State.ofMatrix_mat, h2] at h1
  have h3 : trace (NormedSpace.exp (-K)) = (E.Z : ℂ) := by
    rw [← hE']; exact E.partition_mat
  have h4 : ‖NormedSpace.exp (-K)‖ ≤ Real.exp (-E₀) := by
    rw [← hE', E.exp_diagonalization,
      CStarRing.norm_mul_mem_unitary _ (show E.Uᴴ ∈ unitary _ from Unitary.star_mem E.unit),
      CStarRing.norm_mem_unitary_mul _ E.unit, l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
      neg_le_neg_iff]
    exact hE i
  rw [h3, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg E.Z_pos.le]
  calc E.Z⁻¹ * ‖NormedSpace.exp (-K)‖ ≤ E.Z⁻¹ * Real.exp (-E₀) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr E.Z_pos.le)
    _ = Real.exp (-(Real.log E.Z + E₀)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log E.Z), Real.exp_log E.Z_pos]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Energy

end GibbsEntropy

/-! ### Lemma 5 -/

open GibbsEntropy

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Lemma 5 before the choice of the probability `p` of a change. Each spin contributes the entropy
`(1 - 1 / q) (1 - p) p log (1 / p)`, at the cost of the energy `2 p b`. -/
theorem gibbs_norm_le_of_prob (hq : 2 ≤ q) {I : Type} [Fintype I] (k : I → Op V q)
    (S : I → Finset V) (hS : ∀ a, SupportedOn (S a) (k a)) (hk : ∀ a, (k a).IsHermitian) {b : ℝ}
    (hb : ∀ x : V, ∑ a with x ∈ S a, ‖k a‖ ≤ b) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    ‖(trace (NormedSpace.exp (-(∑ a, k a))))⁻¹ • NormedSpace.exp (-(∑ a, k a))‖ ≤
      Real.exp (-(Fintype.card V *
        (p * (1 - p) * Real.log (1 / p) * (1 - 1 / q) - p * (2 * b)))) := by
  set K := ∑ a, k a
  have hK : K.IsHermitian := isSelfAdjoint_sum _ fun a _ => hk a
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hK.eigenvalues
  -- visit the sites one after the other, starting from a ground state
  have key : ∀ Z : Finset V, ∃ s : Stage V q Z,
      #Z * (p * (1 - p) * Real.log (1 / p) * (1 - 1 / q)) ≤ s.entropy ∧
      (s.state * K).trace.re ≤ hK.eigenvalues i₀ + #Z * (p * (2 * b)) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      refine ⟨.start (eigvec hK i₀) (vnorm_eigvec hK i₀), ?_, ?_⟩
      · simpa using Stage.entropy_nonneg _
      · rw [Stage.start_state, ket, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
          ← dotProduct_mulVec, card_empty, Nat.cast_zero, zero_mul, add_zero]
        exact (quad_eigvec hK i₀).le
    | insert x Z hx ih =>
      obtain ⟨s, h1, h2⟩ := ih
      obtain ⟨s', U, hU, hUx, h3, h4⟩ := s.exists_visit hx hq hp hp2
      have h5 : ‖Uᴴ * K * U - K‖ ≤ 2 * b :=
        (norm_conj_sub_le k S hS hU hUx).trans (by linarith [hb x])
      have h6 := energy_visit s.state_posSemidef s.trace_eq hp.le h5
      refine ⟨s', ?_, ?_⟩
      · rw [card_insert_of_notMem hx]; push_cast; linarith
      · rw [h3]
        refine h6.trans ?_
        rw [card_insert_of_notMem hx]; push_cast; linarith
  obtain ⟨s, h1, h2⟩ := key univ
  refine (norm_gibbs_le_of_state hK hi₀ s.state_posSemidef s.trace_eq).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Stage.entropy] at h1
  rw [card_univ] at h1 h2
  linarith

/-- **Lemma 5** (an entropy bound for a Gibbs state), Eq. (77): if the terms of a Hamiltonian at every
site have total norm at most `b`, then the largest eigenvalue of its Gibbs state is at most
`exp (-3 n exp (-8 (1 + b)))`, where `n` is the number of spins. -/
theorem gibbs_norm_le (hq : 2 ≤ q) {I : Type} [Fintype I] (k : I → Op V q) (S : I → Finset V)
    (hS : ∀ a, SupportedOn (S a) (k a)) (hk : ∀ a, (k a).IsHermitian) {b : ℝ}
    (hb : ∀ x : V, ∑ a with x ∈ S a, ‖k a‖ ≤ b) (hb0 : 0 ≤ b) :
    ‖(trace (NormedSpace.exp (-(∑ a, k a))))⁻¹ • NormedSpace.exp (-(∑ a, k a))‖ ≤
      Real.exp (-(3 * Fintype.card V * Real.exp (-8 * (1 + b)))) := by
  set p := Real.exp (-8 * (1 + b)) with hpdef
  have hp : 0 < p := Real.exp_pos _
  have hp9 : p ≤ 1 / 9 := by
    have h1 := Real.add_one_le_exp (8 * (1 + b))
    have h2 : p = (Real.exp (8 * (1 + b)))⁻¹ := by rw [hpdef, ← Real.exp_neg]; ring_nf
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hlog : Real.log (1 / p) = 8 * (1 + b) := by
    rw [one_div, Real.log_inv, hpdef, Real.log_exp]; ring
  have hq2 : (1 : ℝ) / 2 ≤ 1 - 1 / q := by
    have : (1 : ℝ) / q ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
    linarith
  -- the entropy gain exceeds the energy cost at every visit
  have h1 : 3 * p ≤ p * (1 - p) * Real.log (1 / p) * (1 - 1 / q) - p * (2 * b) := by
    have h2 : 4 / 9 ≤ (1 - p) * (1 - 1 / q) := by
      have := mul_le_mul (by linarith : (8 : ℝ) / 9 ≤ 1 - p) hq2 (by norm_num) (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 8 * (1 + b))
    rw [hlog]
    calc 3 * p ≤ ((1 - p) * (1 - 1 / q) * (8 * (1 + b)) - 2 * b) * p :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = _ := by ring
  refine (gibbs_norm_le_of_prob hq k S hS hk hb hp (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

/-- **Lemma 5** for the Hamiltonians of Section 1, at inverse temperature `β` on `L²` spins. -/
theorem Interaction.gibbs_norm_le {L r₀ : ℕ} [NeZero L] {J : ℝ} (hq : 2 ≤ q)
    (H : Interaction L q r₀ J) {β : ℝ} (hβ : 0 ≤ β) :
    ‖H.gibbs β‖ ≤ Real.exp (-(3 * (L : ℝ) ^ 2 * Real.exp (-8 * (1 + β * J)))) := by
  have hJ : 0 ≤ J := (sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength 0)
  have h := GibbsDepth.gibbs_norm_le hq (fun Z => (β : ℂ) • H.term Z) id
    (fun Z => (H.support Z).smul _) (fun Z => ?_) (b := β * J) (fun x => ?_) (mul_nonneg hβ hJ)
  · rw [← smul_sum] at h
    simpa [Interaction.gibbs, Interaction.energy, sq] using h
  · rw [IsHermitian, conjTranspose_smul, (H.hermitian Z).eq, Complex.star_def, Complex.conj_ofReal]
  · simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ, ← mul_sum, id]
    exact mul_le_mul_of_nonneg_left (H.strength x) hβ

end GibbsDepth
