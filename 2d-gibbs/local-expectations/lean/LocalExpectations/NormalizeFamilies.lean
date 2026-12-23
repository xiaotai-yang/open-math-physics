import LocalExpectations.GateFamilies
import LocalExpectations.GridAmplitude
import LocalExpectations.LocalMean
import LocalExpectations.Normalize

/-!
# Section 7.3 for gates that depend on the input

`Normalize.lean` proves Lemma 9 for a fixed list of short gates: the vector that the gates prepare from the
blank word is a number times `U ∏ (1 + R_j) |0⟩`. Here `U` is a product of unitary matrices on small balls,
and the corrections `R_j` are small. In a computation the gates are functions of the input bits (`GateFam`).
Then the explicit matrices of Lemma 9 are functions of the input bits, too. This file proves that these
functions are local and that they depend very little on the low digits. The result has the form that
`exists_unnormalized` in `LocalMean.lean` needs.

**The setting.** `ShortGates cs ℓ r ξ κ`: the gates come in a list `cs` of classes, and the first class acts
last. For every input the hypotheses of Lemma 9 hold: the correlations in the vectors of all parts of the list
decay with the length `ξ`, every gate is unitary or close to one, the cones have the radius `r`, and the
boundary of a ball of radius `ℓ` costs at most `e^{κ ℓ}`. The patch of a gate is the ball of radius `2 ℓ + d`
about one of its sites, where `d` bounds the diameters of the gates. In every class the patches are disjoint.

**Main results.**
* `exists_normal_family`: Lemma 9 for all inputs at once. The product `U` is unitary, and the conjugation with
  `U` maps letters to letters with larger patches (`ConjLetters`). Every correction is a small multiple of one
  letter. The logarithm of the digit norms is at most a power of the number of classes, of `ℓ` and of `d`,
  times `log A`.
* `ShortLayers.exists_classes`: a list of layers can be sorted into classes. In a layer only the supports of
  the gates are disjoint, while their sets of sites may overlap.

**The digits.** `DigitsLE R a ε m f` means that the digit norm of `f` is at most `a ^ m`, and that the digits
change `f` by at most `a ^ m ε` in this norm. The orders `m` add up in products and sums. An inverse and the
root in `|L|` exist in the digit norm if `a ^ m ε` is small, because the matrices at the digits zero have
explicit bounds. If at most `k` gates are near, then the orders for `a = A ^ (3 k + 1)` are 1 for `T`, 13 for
`P`, 17 for `L`, 18 for the unitary matrix `V`, and 15 for the correction `R`. So one hypothesis is enough:
`a ^ 36 ε` is small. The number `c` in Eq. (58) is computed with all low digits zero. Then `1 / c` does not
depend on the digits, and the error of `c ^ 2` is at most `a ^ 10 ε`.

**Locality.** All matrices of a gate contain only the gates near its ball of radius `2 ℓ`, and every class has
at most one such gate (`length_nearPart_le`). A conjugation with `U` enlarges the patch of a letter by at most
one diameter of a patch for every class, and it involves only few of the unitary matrices (`hitSet_subset`).
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-! ### Definitions -/

section Defs
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ} {A ε : ℝ}

/-- The spins at the sites of the gate. -/
def GateFam.reg (g : GateFam 𝒳 pos q d A ε) : Finset W := spinsAt pos g.sites

/-- A centre of the gate: one of its sites, or nothing if the gate has no sites. -/
def GateFam.centre (g : GateFam 𝒳 pos q d A ε) : Finset (Site L) := Normal.core g.sites

variable [NeZero L]

/-- The sites whose bits determine the unitary matrix and the correction of the gate. -/
def GateFam.patch (ℓ : ℕ) (g : GateFam 𝒳 pos q d A ε) : Finset (Site L) := nbhd g.centre (2 * ℓ + d)

variable [NeZero q]

/-- **Short gates in classes.** The gates of the first class act last. The hypotheses of Lemma 9 hold for
every input, and the patches of the gates in one class are disjoint. -/
structure ShortGates (cs : List (List (GateFam 𝒳 pos q d A ε))) (ℓ r : ℕ) (ξ κ : ℝ) : Prop where
  decay : ∀ x, PartsDecay (posDist pos) ξ 0 (gatesAt cs.flatten x)
  near_one : ∀ g ∈ cs.flatten, ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10
  cone : ∀ x w, BranchDecay.reach (gatesAt cs.flatten x) {w} ⊆ distBall (posDist pos) w r
  edge : ∀ x l, l.Sublist cs.flatten → ∀ C : Finset (Site L), #C ≤ 1 →
    ‖Normal.edgeOn GateFam.reg (fun g => g.gate x) (Normal.siteBall pos C ℓ) l‖ *
      ‖(Normal.edgeOn GateFam.reg (fun g => g.gate x) (Normal.siteBall pos C ℓ) l)⁻¹‖ ≤ Real.exp (κ * ℓ)
  classes : ∀ m ∈ cs, m.Pairwise fun g h => Disjoint (g.patch ℓ) (h.patch ℓ)

/-- **Short layers.** The gates of one layer have disjoint supports for every input, but their sets of sites
may overlap. At most `N` later gates of a layer have a patch that meets the patch of a given gate. -/
structure ShortLayers (ls : List (List (GateFam 𝒳 pos q d A ε))) (ℓ r N : ℕ) (ξ κ : ℝ) : Prop where
  disjoint : ∀ m ∈ ls, ∀ x, DisjointLayer (gatesAt m x)
  decay : ∀ x, PartsDecay (posDist pos) ξ 0 (gatesAt ls.flatten x)
  near_one : ∀ g ∈ ls.flatten, ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10
  cone : ∀ x w, BranchDecay.reach (gatesAt ls.flatten x) {w} ⊆ distBall (posDist pos) w r
  edge : ∀ x l, l.Sublist ls.flatten → ∀ C : Finset (Site L), #C ≤ 1 →
    ‖Normal.edgeOn GateFam.reg (fun g => g.gate x) (Normal.siteBall pos C ℓ) l‖ *
      ‖(Normal.edgeOn GateFam.reg (fun g => g.gate x) (Normal.siteBall pos C ℓ) l)⁻¹‖ ≤ Real.exp (κ * ℓ)
  crowd : ∀ m ∈ ls, ∀ m₁ g m₂, m = m₁ ++ g :: m₂ →
    (m₂.filter fun h => ¬ Disjoint (g.patch ℓ) (h.patch ℓ)).length ≤ N

end Defs

/-- The diameter of a patch. -/
def patchDiam (ℓ d : ℕ) : ℕ := 2 * (2 * ℓ + d)

/-- The exponent of the digit norm of a letter of diameter `ρ₀` after the conjugation with `k` classes. -/
def conjExp (k ℓ d ρ₀ : ℕ) : ℕ := 36 * k * (3 * k + 1) * (2 * (ρ₀ + k * patchDiam ℓ d) + 1) ^ 2

/-- The bound for the corrections. -/
def corrBound (N₀ d ℓ : ℕ) (ξ : ℝ) : ℝ := 2 * (2 + 3 * (N₀ * (2 * d + 1) ^ 2)) * Real.exp (-(ℓ / (3 * ξ)))

theorem corrBound_pos (N₀ d ℓ : ℕ) (ξ : ℝ) : 0 < corrBound N₀ d ℓ ξ := by unfold corrBound; positivity

namespace NormalizeFamilies
open Normal BranchDecay

/-! ### Digit norms of the explicit formulas -/

section Order
variable {J : Type*} [Fintype J] [DecidableEq J] {R : J → ℝ} {a ε : ℝ} {m k : ℕ}

/-- **Functions of the digits of order `m`**: the digit norm is at most `a ^ m`, and the digits change the
function by at most `a ^ m ε`. -/
structure DigitsLE {𝔸 : Type*} [NormedRing 𝔸] (R : J → ℝ) (a ε : ℝ) (m : ℕ) (f : (J → Bool) → 𝔸) : Prop where
  le : digitNorm R f ≤ a ^ m
  low : digitNorm R (fun y => f y - f fun _ => false) ≤ a ^ m * ε

section Ring
variable {𝔸 : Type*} [NormedRing 𝔸] {f g : (J → Bool) → 𝔸}

theorem DigitsLE.congr (h : DigitsLE R a ε m f) (e : ∀ y, g y = f y) : DigitsLE R a ε m g := by
  rw [show g = f from funext e]; exact h

theorem DigitsLE.mono (h : DigitsLE R a ε m f) (ha : 1 ≤ a) (hε : 0 ≤ ε) (hm : m ≤ k) : DigitsLE R a ε k f :=
  ⟨h.le.trans (pow_le_pow_right₀ ha hm),
    h.low.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hm) hε)⟩

theorem DigitsLE.const (hε : 0 ≤ ε) {c : 𝔸} (hc : ‖c‖ ≤ 1) : DigitsLE R a ε 0 fun _ : J → Bool => c :=
  ⟨by rw [digitNorm_const, pow_zero]; exact hc, by
    simp only [sub_self]; rw [digitNorm_const, norm_zero, pow_zero, one_mul]; exact hε⟩

theorem DigitsLE.mul (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) (hf : DigitsLE R a ε m f)
    (hg : DigitsLE R a ε k g) : DigitsLE R a ε (m + k + 1) fun y => f y * g y := by
  have ha0 : 0 ≤ a := by linarith
  have h0 := norm_le_digitNorm hR g fun _ => false
  refine ⟨?_, ?_⟩
  · refine (digitNorm_mul_le hR f g).trans
      ((mul_le_mul hf.le hg.le (digitNorm_nonneg hR) (by positivity)).trans ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  · have e : (fun y => f y * g y - f (fun _ => false) * g fun _ => false) =
        fun y => f y * (g y - g fun _ => false) + (f y - f fun _ => false) * g fun _ => false :=
      funext fun y => by noncomm_ring
    rw [e]
    refine (digitNorm_add_le hR _ _).trans ?_
    have h1 := (digitNorm_mul_le hR f fun y => g y - g fun _ => false).trans
      (mul_le_mul hf.le hg.low (digitNorm_nonneg hR) (by positivity))
    have h2 := (digitNorm_mul_le hR (fun y => f y - f fun _ => false) fun _ => g fun _ => false).trans
      (mul_le_mul hf.low ((digitNorm_const (R := R) (g fun _ => false)).le.trans (h0.trans hg.le))
        (digitNorm_nonneg hR) (by positivity))
    refine (add_le_add h1 h2).trans ?_
    have e2 : a ^ m * (a ^ k * ε) + a ^ m * ε * a ^ k = 2 * (a ^ (m + k) * ε) := by rw [pow_add]; ring
    rw [e2, pow_succ]
    have h3 : 0 ≤ a ^ (m + k) * ε := by positivity
    calc 2 * (a ^ (m + k) * ε) ≤ a * (a ^ (m + k) * ε) := mul_le_mul_of_nonneg_right ha h3
      _ = _ := by ring

/-- Multiplication with constants of norm at most one. -/
theorem DigitsLE.mul_const (hR : ∀ j, 1 ≤ R j) (hf : DigitsLE R a ε m f) {c : 𝔸} (hc : ‖c‖ ≤ 1) :
    DigitsLE R a ε m fun y => f y * c := by
  have h : ∀ g : (J → Bool) → 𝔸, digitNorm R (fun y => g y * c) ≤ digitNorm R g := fun g =>
    (digitNorm_mul_le hR g fun _ => c).trans (by
      rw [digitNorm_const]; exact mul_le_of_le_one_right (digitNorm_nonneg hR) hc)
  refine ⟨(h f).trans hf.le, ?_⟩
  simp only [← sub_mul]
  exact (h fun y => f y - f fun _ => false).trans hf.low

theorem DigitsLE.const_mul (hR : ∀ j, 1 ≤ R j) (hf : DigitsLE R a ε m f) {c : 𝔸} (hc : ‖c‖ ≤ 1) :
    DigitsLE R a ε m fun y => c * f y := by
  have h : ∀ g : (J → Bool) → 𝔸, digitNorm R (fun y => c * g y) ≤ digitNorm R g := fun g =>
    (digitNorm_mul_le hR (fun _ => c) g).trans (by
      rw [digitNorm_const]; exact mul_le_of_le_one_left (digitNorm_nonneg hR) hc)
  refine ⟨(h f).trans hf.le, ?_⟩
  simp only [← mul_sub]
  exact (h fun y => f y - f fun _ => false).trans hf.low

theorem DigitsLE.add (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) (hf : DigitsLE R a ε m f)
    (hg : DigitsLE R a ε m g) : DigitsLE R a ε (m + 1) fun y => f y + g y := by
  have ha0 : 0 ≤ a := by linarith
  have h2 : ∀ x : ℝ, 0 ≤ x → a ^ m * x + a ^ m * x ≤ a ^ (m + 1) * x := fun x hx => by
    rw [pow_succ]
    have h3 : 0 ≤ a ^ m * x := by positivity
    nlinarith
  refine ⟨(digitNorm_add_le hR f g).trans
    ((add_le_add hf.le hg.le).trans (by simpa using h2 1 zero_le_one)), ?_⟩
  have e : (fun y => f y + g y - (f (fun _ => false) + g fun _ => false)) =
      fun y => (f y - f fun _ => false) + (g y - g fun _ => false) := funext fun y => by abel
  rw [e]
  exact (digitNorm_add_le hR _ _).trans ((add_le_add hf.low hg.low).trans (h2 ε hε))

theorem DigitsLE.sub (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) (hf : DigitsLE R a ε m f)
    (hg : DigitsLE R a ε m g) : DigitsLE R a ε (m + 1) fun y => f y - g y := by
  have hg' : DigitsLE R a ε m fun y => -g y := ⟨(digitNorm_neg g).le.trans hg.le, by
    have e : (fun y => -g y - -g fun _ => false) = fun y => -(g y - g fun _ => false) :=
      funext fun y => by abel
    rw [e, digitNorm_neg]; exact hg.low⟩
  simpa only [sub_eq_add_neg] using hf.add hR ha hε hg'

end Ring

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n] {f T Ti g gi : (J → Bool) → Matrix n n ℂ} {Q : Matrix n n ℂ}

theorem digitNorm_adj (f : (J → Bool) → Matrix n n ℂ) : digitNorm R (fun y => (f y)ᴴ) = digitNorm R f := by
  refine sum_congr rfl fun T _ => ?_
  have h1 : digitCoeff (fun y => (f y)ᴴ) T = (digitCoeff f T)ᴴ := by
    rw [digitCoeff, digitCoeff, conjTranspose_sum]
    exact sum_congr rfl fun T' _ => (conjTranspose_zsmul _ _).symm
  rw [h1, l2_opNorm_conjTranspose]

theorem DigitsLE.adj (hf : DigitsLE R a ε m f) : DigitsLE R a ε m fun y => (f y)ᴴ := by
  refine ⟨(digitNorm_adj f).le.trans hf.le, ?_⟩
  simp only [← conjTranspose_sub]
  exact (digitNorm_adj fun y => f y - f fun _ => false).le.trans hf.low

variable [Nonempty n]

/-- **Inverses.** -/
theorem DigitsLE.inv (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) (hf : DigitsLE R a ε m f)
    (hu : IsUnit (f fun _ => false)) (hk : ‖(f fun _ => false)⁻¹‖ ≤ a ^ k) (hs : a ^ (k + m) * ε ≤ 1 / 2) :
    DigitsLE R a ε (2 * k + m + 1) fun y => (f y)⁻¹ := by
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  obtain ⟨h, h1, h2⟩ := digitNorm_inv_le hR (f := f) (a := (f fun _ => false)⁻¹) (B := a ^ k) (ε := a ^ m * ε)
    ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩ hk hf.low
    (by rw [← mul_assoc, ← pow_add]; exact hs)
  have e : (fun y => (f y)⁻¹) = h := funext fun y => Matrix.inv_eq_left_inv (h1 y).2
  have h3 : digitNorm R h ≤ a ^ (k + 1) := h2.trans (by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left ha (by positivity))
  have h4 : ‖h fun _ => false‖ ≤ a ^ k := by rw [← congrFun e fun _ => false]; exact hk
  rw [e]
  refine ⟨h3.trans (pow_le_pow_right₀ ha1 (by omega)), ?_⟩
  have e2 : (fun y => h y - h fun _ => false) =
      fun y => (-(h y)) * ((f y - f fun _ => false) * h fun _ => false) :=
    funext fun y => by
      rw [Matrix.sub_mul, (h1 fun _ => false).1, neg_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        (h1 y).2, Matrix.one_mul]
      abel
  rw [e2]
  refine (digitNorm_mul_le hR _ _).trans ?_
  have h5 := (digitNorm_mul_le hR (fun y => f y - f fun _ => false) fun _ => h fun _ => false).trans
    (mul_le_mul hf.low ((digitNorm_const (R := R) (h fun _ => false)).le.trans h4) (digitNorm_nonneg hR)
      (by positivity))
  rw [digitNorm_neg]
  refine (mul_le_mul h3 h5 (digitNorm_nonneg hR) (by positivity)).trans_eq ?_
  ring

/-- The digits of the projection `P`. -/
theorem digits_projOf (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) (hQ : IsProj Q) (hT : DigitsLE R a ε 1 T)
    (hTi : ∀ y, Ti y * T y = 1) (hTi1 : ∀ y, ‖Ti y‖ ≤ a) (hs : a ^ 6 * ε ≤ 1 / 2) :
    DigitsLE R a ε 13 fun y => projOf (T y) Q := by
  have ha1 : 1 ≤ a := by linarith
  have hQ1 := hQ.norm_le_one
  have h1 : DigitsLE R a ε 1 fun y => T y * Q := hT.mul_const hR hQ1
  have h2 : DigitsLE R a ε 1 fun y => Q * (T y)ᴴ := hT.adj.const_mul hR hQ1
  have h3 : DigitsLE R a ε 4 fun y => gramOf (T y) Q :=
    ((h2.mul hR ha hε h1).add hR ha hε
      ((DigitsLE.const (R := R) hε (isProj_one_sub hQ).norm_le_one).mono ha1 hε (Nat.zero_le 3))).congr
        fun y => by rw [gramOf]; simp only [Matrix.mul_assoc]
  have h5 : DigitsLE R a ε 9 fun y => (gramOf (T y) Q)⁻¹ :=
    h3.inv hR ha hε (k := 2) (gramOf_posDef hQ (hTi _)).isUnit
      (norm_gramOf_inv_le hQ (hTi _) ha1 ((norm_le_digitNorm hR T _).trans (by simpa using hT.le))
        (hTi1 _)) hs
  exact ((h1.mul hR ha hε h5).mul hR ha hε h2).congr fun y => by rw [projOf]; simp only [Matrix.mul_assoc]

/-- The digits of `L = g P + (g⁻¹)† (1 - P)`. -/
theorem digits_completedOf (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) {P : (J → Bool) → Matrix n n ℂ}
    (hP : DigitsLE R a ε 13 P) (hg : DigitsLE R a ε 1 g) (hgi : DigitsLE R a ε 1 gi) :
    DigitsLE R a ε 17 fun y => completedOf (g y) (gi y) (P y) := by
  have ha1 : 1 ≤ a := by linarith
  have h1 : DigitsLE R a ε 14 fun y => 1 - P y :=
    ((DigitsLE.const (R := R) hε (CStarRing.norm_one (E := Matrix n n ℂ)).le).mono ha1 hε
      (Nat.zero_le 13)).sub hR ha hε hP
  exact ((hg.mul hR ha hε hP).mono ha1 hε (by norm_num)).add hR ha hε (hgi.adj.mul hR ha hε h1)

omit [Nonempty n] in
/-- `L† L` has order 35. -/
theorem digits_gram (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) {L : (J → Bool) → Matrix n n ℂ}
    (hL : DigitsLE R a ε 17 L) : DigitsLE R a ε 35 fun y => (L y)ᴴ * L y := hL.adj.mul hR ha hε hL

/-- **The digits of `|L|` and `|L|⁻¹`**, if the gate and its inverse are bounded by `11/10`. -/
theorem digits_modulusOf (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) {P : (J → Bool) → Matrix n n ℂ}
    (hP : ∀ y, IsProj (P y)) (hg : ∀ y, gi y * g y = 1) (h1 : ∀ y, ‖g y‖ ≤ 11 / 10)
    (h2 : ∀ y, ‖gi y‖ ≤ 11 / 10)
    (hL : DigitsLE R a ε 17 fun y => completedOf (g y) (gi y) (P y)) (hs : a ^ 35 * ε ≤ 1 / 10) :
    digitNorm R (fun y => modulusOf (completedOf (g y) (gi y) (P y))) ≤ 11 / 5 ∧
      digitNorm R (fun y => (modulusOf (completedOf (g y) (gi y) (P y)))⁻¹) ≤ 4 / 3 := by
  set L : (J → Bool) → Matrix n n ℂ := fun y => completedOf (g y) (gi y) (P y) with hLdef
  have hM := digits_gram hR ha hε hL
  set c : ℝ := (11 / 10) ^ 2 with hc
  have hc0 : 0 < c := by rw [hc]; norm_num
  have hsq : √c = 11 / 10 := by rw [hc]; exact Real.sqrt_sq (by norm_num)
  have hH : ∀ y, ((L y)ᴴ * L y).IsHermitian := fun y => Matrix.isHermitian_conjTranspose_mul_self _
  have h0 : ‖(1 : Matrix n n ℂ) - ((c⁻¹ : ℝ) : ℂ) • ((L fun _ => false)ᴴ * L fun _ => false)‖ ≤
      1 - (10 / 11) ^ 4 := by
    refine norm_le_of_quad (Matrix.isHermitian_one.sub ?_) (by norm_num) fun v => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hH _).eq]
      congr 1
      exact Complex.conj_ofReal _
    · obtain ⟨h3, h4⟩ := completedOf_bounds (hP fun _ => false) (hg fun _ => false) (a := 11 / 10)
        (by norm_num) (h1 _) (h2 _) v
      rw [quad_sub, GibbsDepth.quad_one, quad_real_smul, abs_of_nonneg]
      · have h5 : c⁻¹ * (((11 / 10 : ℝ) ^ 2)⁻¹ * vnorm v ^ 2) ≤
            c⁻¹ * quad ((L fun _ => false)ᴴ * L fun _ => false) v :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        rw [hc] at h5 ⊢
        nlinarith [h5]
      · have h5 : c⁻¹ * quad ((L fun _ => false)ᴴ * L fun _ => false) v ≤
            c⁻¹ * ((11 / 10 : ℝ) ^ 2 * vnorm v ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        rw [← hc, inv_mul_cancel_left₀ hc0.ne'] at h5
        linarith
  have h3 : digitNorm R (fun y => 1 - ((c⁻¹ : ℝ) : ℂ) • ((L y)ᴴ * L y)) ≤ 1 - (1 - 1 / 4) ^ 2 := by
    have e : (fun y => 1 - ((c⁻¹ : ℝ) : ℂ) • ((L y)ᴴ * L y)) = fun y =>
        (1 - ((c⁻¹ : ℝ) : ℂ) • ((L fun _ => false)ᴴ * L fun _ => false)) +
          (-((c⁻¹ : ℝ) : ℂ)) • ((L y)ᴴ * L y - (L fun _ => false)ᴴ * L fun _ => false) := funext fun y => by
      rw [smul_sub, neg_smul, neg_smul]; abel
    rw [e]
    refine (digitNorm_add_le hR _ _).trans ?_
    rw [digitNorm_const, digitNorm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc0.le)]
    have h4 : c⁻¹ * digitNorm R (fun y => (L y)ᴴ * L y - (L fun _ => false)ᴴ * L fun _ => false) ≤
        c⁻¹ * (1 / 10) :=
      mul_le_mul_of_nonneg_left (hM.low.trans hs) (by positivity)
    refine (add_le_add h0 h4).trans ?_
    rw [hc]; norm_num
  obtain ⟨S, T, h5, h6, h7⟩ := exists_digitNorm_sqrt hR hH hc0 (s := 1 / 4) (by norm_num) (by norm_num) h3
  have hS : ∀ y, modulusOf (L y) = S y := fun y => by
    refine Reg.rootOf_unique ?_ (h5 y).2.1
    refine Matrix.nonneg_iff_posSemidef.mp (le_trans ?_ (h5 y).2.2.1)
    refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul ?_)
    rw [Complex.zero_le_real, hsq]; norm_num
  have hT : ∀ y, (modulusOf (L y))⁻¹ = T y := fun y => by
    rw [hS]; exact Matrix.inv_eq_right_inv (h5 y).2.2.2.1
  rw [hsq] at h6 h7
  refine ⟨?_, ?_⟩
  · rw [show (fun y => modulusOf (L y)) = S from funext hS]; exact h6.trans (by norm_num)
  · rw [show (fun y => (modulusOf (L y))⁻¹) = T from funext hT]; exact h7.trans (by norm_num)

/-- **The digits of the unitary matrix `V`.** -/
theorem digits_unitOf (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) {P : (J → Bool) → Matrix n n ℂ}
    (hP : ∀ y, IsProj (P y)) (hg : ∀ y, gi y * g y = 1) (h1 : ∀ y, ‖g y‖ ≤ 11 / 10)
    (h2 : ∀ y, ‖gi y‖ ≤ 11 / 10)
    (hL : DigitsLE R a ε 17 fun y => completedOf (g y) (gi y) (P y)) (hs : a ^ 35 * ε ≤ 1 / 10) :
    digitNorm R (fun y => unitOf (completedOf (g y) (gi y) (P y))) ≤ a ^ 18 := by
  have h3 := (digits_modulusOf hR ha hε hP hg h1 h2 hL hs).2
  have ha0 : 0 ≤ a := by linarith
  refine (digitNorm_mul_le hR _ _).trans ((mul_le_mul hL.le (h3.trans (by linarith : (4 / 3 : ℝ) ≤ a))
    (digitNorm_nonneg hR) (by positivity)).trans_eq ?_)
  rw [← pow_succ]

/-- **The digits of the correction `R`**, for a number that does not depend on the digits. -/
theorem digits_correctionOf (hR : ∀ j, 1 ≤ R j) (ha : 2 ≤ a) (hε : 0 ≤ ε) {P : (J → Bool) → Matrix n n ℂ}
    (hP : ∀ y, IsProj (P y)) (hg : ∀ y, gi y * g y = 1) (h1 : ∀ y, ‖g y‖ ≤ 11 / 10)
    (h2 : ∀ y, ‖gi y‖ ≤ 11 / 10)
    (hL : DigitsLE R a ε 17 fun y => completedOf (g y) (gi y) (P y)) (hs : a ^ 35 * ε ≤ 1 / 10)
    (hPd : digitNorm R P ≤ a ^ 13) {c : ℝ} (hc : 10 / 11 ≤ c) :
    digitNorm R (fun y => correctionOf c (completedOf (g y) (gi y) (P y)) (P y)) ≤ a ^ 15 := by
  have h3 := (digits_modulusOf hR ha hε hP hg h1 h2 hL hs).1
  have ha0 : 0 ≤ a := by linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c⁻¹ ≤ 11 / 10 := by
    rw [inv_le_comm₀ hc0 (by norm_num)]; norm_num at hc ⊢; exact hc
  have h4 : digitNorm R (fun y => ((c⁻¹ : ℝ) : ℂ) • modulusOf (completedOf (g y) (gi y) (P y)) - 1) ≤
      a ^ 2 := by
    refine (digitNorm_sub_le hR _ _).trans ?_
    rw [digitNorm_smul, digitNorm_const, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc0.le)]
    have h5 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := (CStarRing.norm_one (E := Matrix n n ℂ)).le
    have h6 := mul_le_mul hc1 h3 (digitNorm_nonneg hR) (by norm_num)
    nlinarith
  refine (digitNorm_mul_le hR _ _).trans
    ((mul_le_mul h4 hPd (digitNorm_nonneg hR) (by positivity)).trans_eq ?_)
  rw [← pow_add]

end Matrices

end Order

section Families
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ} {A ε : ℝ}

/-! ### Products of families -/

variable [NeZero q]

/-- The gates of a list as a function of the entry. -/
abbrev gateAt (x : 𝒳.Cfg) (g : GateFam 𝒳 pos q d A ε) : Gate W q := g.gate x

/-- The input with all low digits zero. -/
abbrev base (x : 𝒳.Cfg) : 𝒳.Cfg := (x.1, fun _ => false)

theorem digits_gprod (hA : 1 ≤ A) (hε : 0 ≤ ε) (u : 𝒳.I → Bool) (l : List (GateFam 𝒳 pos q d A ε)) :
    digitNorm 𝒳.R (fun y => gprod (l.map (gateAt (u, y)))) ≤ A ^ l.length ∧
      digitNorm 𝒳.R (fun y => gprod (l.map (gateAt (u, y))) - gprod (l.map (gateAt (u, fun _ => false)))) ≤
        l.length * A ^ l.length * ε := by
  have hR := 𝒳.one_le_R
  have hA0 : 0 ≤ A := by linarith
  induction l with
  | nil =>
    simp only [List.map_nil, gprod_nil, sub_self, List.length_nil, pow_zero, Nat.cast_zero, zero_mul]
    rw [digitNorm_const, digitNorm_const, norm_zero]
    exact ⟨(CStarRing.norm_one (E := Op W q)).le, le_rfl⟩
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, gprod_cons, List.length_cons]
    refine ⟨(digitNorm_mul_le hR _ _).trans
      ((mul_le_mul (g.digits_op u) h1 (digitNorm_nonneg hR) hA0).trans_eq (by rw [pow_succ]; ring)), ?_⟩
    have e : (fun y => (g.gate (u, y)).op * gprod (l.map (gateAt (u, y))) -
        (g.gate (u, fun _ => false)).op * gprod (l.map (gateAt (u, fun _ => false)))) = fun y =>
        (g.gate (u, y)).op * (gprod (l.map (gateAt (u, y))) - gprod (l.map (gateAt (u, fun _ => false)))) +
        ((g.gate (u, y)).op - (g.gate (u, fun _ => false)).op) * gprod (l.map (gateAt (u, fun _ => false))) :=
      funext fun y => by noncomm_ring
    rw [e]
    have h3 : ‖gprod (l.map (gateAt (u, fun _ => false)))‖ ≤ A ^ l.length :=
      (norm_le_digitNorm hR (fun y => gprod (l.map (gateAt (u, y)))) _).trans h1
    have h4 := (digitNorm_mul_le hR (fun y => (g.gate (u, y)).op) fun y =>
      gprod (l.map (gateAt (u, y))) - gprod (l.map (gateAt (u, fun _ => false)))).trans
        (mul_le_mul (g.digits_op u) h2 (digitNorm_nonneg hR) hA0)
    have h5 := (digitNorm_mul_le hR (fun y => (g.gate (u, y)).op - (g.gate (u, fun _ => false)).op) fun _ =>
      gprod (l.map (gateAt (u, fun _ => false)))).trans
        (mul_le_mul (g.low_op u) ((digitNorm_const _).le.trans h3) (digitNorm_nonneg hR) hε)
    refine (digitNorm_add_le hR _ _).trans ((add_le_add h4 h5).trans ?_)
    have h6 : A ^ l.length ≤ A ^ (l.length + 1) := pow_le_pow_right₀ hA (Nat.le_succ _)
    have h7 := mul_le_mul_of_nonneg_left h6 hε
    push_cast
    calc A * (l.length * A ^ l.length * ε) + ε * A ^ l.length
        ≤ A * (l.length * A ^ l.length * ε) + ε * A ^ (l.length + 1) := by linarith
      _ = _ := by rw [pow_succ]; ring

theorem digits_ginv (hA : 1 ≤ A) (hε : 0 ≤ ε) (u : 𝒳.I → Bool) (l : List (GateFam 𝒳 pos q d A ε)) :
    digitNorm 𝒳.R (fun y => ginv (l.map (gateAt (u, y)))) ≤ A ^ l.length ∧
      digitNorm 𝒳.R (fun y => ginv (l.map (gateAt (u, y))) - ginv (l.map (gateAt (u, fun _ => false)))) ≤
        l.length * A ^ l.length * ε := by
  have hR := 𝒳.one_le_R
  have hA0 : 0 ≤ A := by linarith
  induction l with
  | nil =>
    simp only [List.map_nil, ginv_nil, sub_self, List.length_nil, pow_zero, Nat.cast_zero, zero_mul]
    rw [digitNorm_const, digitNorm_const, norm_zero]
    exact ⟨(CStarRing.norm_one (E := Op W q)).le, le_rfl⟩
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, ginv_cons, List.length_cons]
    refine ⟨(digitNorm_mul_le hR _ _).trans ((mul_le_mul h1 (g.digits_inv u) (digitNorm_nonneg hR)
      (by positivity)).trans_eq (by rw [pow_succ])), ?_⟩
    have e : (fun y => ginv (l.map (gateAt (u, y))) * (g.gate (u, y)).inv -
        ginv (l.map (gateAt (u, fun _ => false))) * (g.gate (u, fun _ => false)).inv) = fun y =>
        (ginv (l.map (gateAt (u, y))) - ginv (l.map (gateAt (u, fun _ => false)))) * (g.gate (u, y)).inv +
        ginv (l.map (gateAt (u, fun _ => false))) *
          ((g.gate (u, y)).inv - (g.gate (u, fun _ => false)).inv) :=
      funext fun y => by noncomm_ring
    rw [e]
    have h3 : ‖ginv (l.map (gateAt (u, fun _ => false)))‖ ≤ A ^ l.length :=
      (norm_le_digitNorm hR (fun y => ginv (l.map (gateAt (u, y)))) _).trans h1
    have h4 := (digitNorm_mul_le hR
      (fun y => ginv (l.map (gateAt (u, y))) - ginv (l.map (gateAt (u, fun _ => false))))
      fun y => (g.gate (u, y)).inv).trans
        (mul_le_mul h2 (g.digits_inv u) (digitNorm_nonneg hR) (by positivity))
    have h5 := (digitNorm_mul_le hR (fun _ => ginv (l.map (gateAt (u, fun _ => false)))) fun y =>
      (g.gate (u, y)).inv - (g.gate (u, fun _ => false)).inv).trans
        (mul_le_mul ((digitNorm_const _).le.trans h3) (g.low_inv u) (digitNorm_nonneg hR) (by positivity))
    refine (digitNorm_add_le hR _ _).trans ((add_le_add h4 h5).trans ?_)
    have h6 : A ^ l.length ≤ A ^ (l.length + 1) := pow_le_pow_right₀ hA (Nat.le_succ _)
    have h7 := mul_le_mul_of_nonneg_left h6 hε
    push_cast
    calc l.length * A ^ l.length * ε * A + A ^ l.length * ε
        ≤ l.length * A ^ l.length * ε * A + A ^ (l.length + 1) * ε := by linarith
      _ = _ := by rw [pow_succ]; ring

/-- `2 n A ^ (2 n) ≤ A ^ (3 n + 1)` for `A ≥ 2`. -/
theorem two_mul_pow_le (hA : 2 ≤ A) {n k : ℕ} (hn : n ≤ k) : 2 * n * A ^ (2 * n) ≤ A ^ (3 * k + 1) := by
  have hA0 : 0 ≤ A := by linarith
  have h1 : (n : ℝ) ≤ A ^ n := by
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hA n)
  calc 2 * n * A ^ (2 * n) ≤ A * A ^ n * A ^ (2 * n) := by gcongr
    _ = A ^ (3 * n + 1) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    _ ≤ A ^ (3 * k + 1) := pow_le_pow_right₀ (by linarith) (by omega)

section Near
variable {I N : Finset W} {g : GateFam 𝒳 pos q d A ε} {l : List (GateFam 𝒳 pos q d A ε)} {k : ℕ}
  {w : Word W q}

/-- **The digits of `T`**, for at most `k` near gates. -/
theorem digits_collar (hA : 2 ≤ A) (hε : 0 ≤ ε) (hk : (nearPart GateFam.reg N l).length ≤ k)
    (u : 𝒳.I → Bool) :
    DigitsLE 𝒳.R (A ^ (3 * k + 1)) ε 1 fun y => collar GateFam.reg (gateAt (u, y)) I N l := by
  have hR := 𝒳.one_le_R
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  set near := nearPart GateFam.reg N l with hnear
  set outer := outerPart GateFam.reg I near with houter
  have ho : outer.length ≤ near.length := List.length_filter_le _ _
  have hn : near.length ≤ k := hk
  obtain ⟨h1, h2⟩ := digits_gprod (𝒳 := 𝒳) hA1 hε u near
  obtain ⟨h3, h4⟩ := digits_ginv (𝒳 := 𝒳) hA1 hε u outer
  have h3' := h3.trans (pow_le_pow_right₀ hA1 ho)
  have h4' : digitNorm 𝒳.R (fun y => ginv (outer.map (gateAt (u, y))) -
      ginv (outer.map (gateAt (u, fun _ => false)))) ≤ near.length * A ^ near.length * ε := by
    refine h4.trans ?_
    have h5 : (outer.length : ℝ) ≤ near.length := by exact_mod_cast ho
    have h6 := pow_le_pow_right₀ hA1 ho
    gcongr
  have hdef : ∀ y, collar GateFam.reg (gateAt (u, y)) I N l =
      gprod (near.map (gateAt (u, y))) * ginv (outer.map (gateAt (u, y))) := fun y => rfl
  refine DigitsLE.congr ⟨?_, ?_⟩ hdef
  · refine (digitNorm_mul_le hR _ _).trans
      ((mul_le_mul h1 h3' (digitNorm_nonneg hR) (by positivity)).trans ?_)
    rw [← pow_add, pow_one]
    exact pow_le_pow_right₀ hA1 (by omega)
  · have e : (fun y => gprod (near.map (gateAt (u, y))) * ginv (outer.map (gateAt (u, y))) -
        gprod (near.map (gateAt (u, fun _ => false))) * ginv (outer.map (gateAt (u, fun _ => false)))) =
      fun y => gprod (near.map (gateAt (u, y))) *
          (ginv (outer.map (gateAt (u, y))) - ginv (outer.map (gateAt (u, fun _ => false)))) +
        (gprod (near.map (gateAt (u, y))) - gprod (near.map (gateAt (u, fun _ => false)))) *
          ginv (outer.map (gateAt (u, fun _ => false))) := funext fun y => by noncomm_ring
    rw [e]
    have h5 : ‖ginv (outer.map (gateAt (u, fun _ => false)))‖ ≤ A ^ near.length :=
      (norm_le_digitNorm hR (fun y => ginv (outer.map (gateAt (u, y)))) _).trans h3'
    have h6 := (digitNorm_mul_le hR (fun y => gprod (near.map (gateAt (u, y)))) fun y =>
      ginv (outer.map (gateAt (u, y))) - ginv (outer.map (gateAt (u, fun _ => false)))).trans
        (mul_le_mul h1 h4' (digitNorm_nonneg hR) (by positivity))
    have h7 := (digitNorm_mul_le hR
      (fun y => gprod (near.map (gateAt (u, y))) - gprod (near.map (gateAt (u, fun _ => false))))
      fun _ => ginv (outer.map (gateAt (u, fun _ => false)))).trans
        (mul_le_mul h2 ((digitNorm_const _).le.trans h5) (digitNorm_nonneg hR) (by positivity))
    refine (digitNorm_add_le hR _ _).trans ((add_le_add h6 h7).trans ?_)
    have h8 := mul_le_mul_of_nonneg_right (two_mul_pow_le hA hn) hε
    rw [pow_one]
    refine le_trans (le_of_eq ?_) h8
    rw [two_mul near.length, pow_add]; ring

/-- The inverse of `T` is bounded in the same way. -/
theorem exists_collar_inv (hA : 2 ≤ A) (hε : 0 ≤ ε) (hk : (nearPart GateFam.reg N l).length ≤ k) (x : 𝒳.Cfg) :
    ∃ T : Op W q, T * collar GateFam.reg (gateAt x) I N l = 1 ∧ ‖T‖ ≤ A ^ (3 * k + 1) := by
  have hR := 𝒳.one_le_R
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  set near := nearPart GateFam.reg N l with hnear
  have ho : (outerPart GateFam.reg I near).length ≤ near.length := List.length_filter_le _ _
  refine ⟨_, inv_mul_collarOn (reg := GateFam.reg) (G := gateAt x) (I := I) (l := near), ?_⟩
  have h1 := (norm_le_digitNorm hR
    (fun y => gprod ((outerPart GateFam.reg I near).map (gateAt (x.1, y)))) x.2).trans
      (digits_gprod hA1 hε x.1 _).1
  have h2 := (norm_le_digitNorm hR (fun y => ginv (near.map (gateAt (x.1, y)))) x.2).trans
    (digits_ginv hA1 hε x.1 _).1
  refine (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ hA1 (by omega)

omit [NeZero q] in
theorem two_le_pow (hA : 2 ≤ A) (k : ℕ) : 2 ≤ A ^ (3 * k + 1) := by
  have h1 : A ^ 1 ≤ A ^ (3 * k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_one] at h1; exact hA.trans h1

variable (hA : 2 ≤ A) (hε : 0 ≤ ε) (hk : (nearPart GateFam.reg N l).length ≤ k)
include hA hε hk

/-- The digits of the projection `P`. -/
theorem digits_rangeProj (hs : (A ^ (3 * k + 1)) ^ 6 * ε ≤ 1 / 2) (u : 𝒳.I → Bool) :
    DigitsLE 𝒳.R (A ^ (3 * k + 1)) ε 13 fun y => rangeProj GateFam.reg (gateAt (u, y)) w I N l := by
  choose Ti h1 h2 using fun y : 𝒳.J → Bool => exists_collar_inv (I := I) hA hε hk (u, y)
  exact digits_projOf 𝒳.one_le_R (two_le_pow hA k) hε (Insertion.blank_isProj I w) (digits_collar hA hε hk u)
    h1 h2 hs

omit hk [NeZero q] in
theorem digits_op (k : ℕ) (u : 𝒳.I → Bool) :
    DigitsLE 𝒳.R (A ^ (3 * k + 1)) ε 1 fun y => (g.gate (u, y)).op := by
  have h1 := two_le_pow hA k
  have h2 : A ^ 1 ≤ A ^ (3 * k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_one] at h2
  refine ⟨by rw [pow_one]; exact (g.digits_op u).trans h2, (g.low_op u).trans ?_⟩
  rw [pow_one]; nlinarith

omit hk [NeZero q] in
theorem digits_inv (k : ℕ) (u : 𝒳.I → Bool) :
    DigitsLE 𝒳.R (A ^ (3 * k + 1)) ε 1 fun y => (g.gate (u, y)).inv := by
  have h1 := two_le_pow hA k
  have h2 : A ^ 1 ≤ A ^ (3 * k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_one] at h2
  refine ⟨by rw [pow_one]; exact (g.digits_inv u).trans h2, (g.low_inv u).trans ?_⟩
  rw [pow_one]; nlinarith

/-- The digits of `L`. -/
theorem digits_completed (hs : (A ^ (3 * k + 1)) ^ 6 * ε ≤ 1 / 2) (u : 𝒳.I → Bool) :
    DigitsLE 𝒳.R (A ^ (3 * k + 1)) ε 17
      fun y => completed GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l :=
  digits_completedOf 𝒳.one_le_R (two_le_pow hA k) hε (digits_rangeProj hA hε hk hs u) (digits_op hA hε k u)
    (digits_inv hA hε k u)

end Near

end Families

section Digits
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ} {A ε : ℝ}
  [NeZero q] {I N : Finset W} {g : GateFam 𝒳 pos q d A ε} {l : List (GateFam 𝒳 pos q d A ε)} {k : ℕ}
  {w : Word W q}

section Unit
variable (hA : 2 ≤ A) (hε : 0 ≤ ε) (hk : (nearPart GateFam.reg N l).length ≤ k)
  (hg : ∀ x, ‖(g.gate x).op‖ ≤ 11 / 10 ∧ ‖(g.gate x).inv‖ ≤ 11 / 10)
  (hs : (A ^ (3 * k + 1)) ^ 35 * ε ≤ 1 / 10)
include hA hε hk hg hs

omit hk hg [NeZero q] in
theorem six_le_half : (A ^ (3 * k + 1)) ^ 6 * ε ≤ 1 / 2 := by
  have h1 := two_le_pow hA k
  have h2 : (A ^ (3 * k + 1)) ^ 6 ≤ (A ^ (3 * k + 1)) ^ 35 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 hε
  linarith

/-- **The digits of the unitary matrix of one gate.** -/
theorem digits_unitPart (u : 𝒳.I → Bool) :
    digitNorm 𝒳.R (fun y => unitPart GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l) ≤
      (A ^ (3 * k + 1)) ^ 18 :=
  digits_unitOf 𝒳.one_le_R (two_le_pow hA k) hε (fun _ => rangeProj_isProj) (fun y => (g.gate (u, y)).inv_op)
    (fun y => (hg (u, y)).1) (fun y => (hg (u, y)).2) (digits_completed hA hε hk (six_le_half hA hε hs) u) hs

/-- **The digits of the correction of one gate**, for a number that does not depend on the digits. -/
theorem digits_correction {c : ℝ} (hc : 10 / 11 ≤ c) (u : 𝒳.I → Bool) :
    digitNorm 𝒳.R (fun y => correction GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l c) ≤
      (A ^ (3 * k + 1)) ^ 15 :=
  digits_correctionOf 𝒳.one_le_R (two_le_pow hA k) hε (fun _ => rangeProj_isProj)
    (fun y => (g.gate (u, y)).inv_op) (fun y => (hg (u, y)).1) (fun y => (hg (u, y)).2)
    (digits_completed hA hε hk (six_le_half hA hε hs) u) hs
    (digits_rangeProj hA hε hk (six_le_half hA hε hs) u).le hc

end Unit

/-- **The digits change the number `c` only a little.** -/
theorem abs_scale_sq_sub_le (hA : 2 ≤ A) (hε : 0 ≤ ε) (hk : (nearPart GateFam.reg N l).length ≤ k)
    (hg : ∀ x, ‖(g.gate x).op‖ ≤ 11 / 10 ∧ ‖(g.gate x).inv‖ ≤ 11 / 10) (u : 𝒳.I → Bool) (y : 𝒳.J → Bool) :
    |scale GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l ^ 2 -
      scale GateFam.reg (gateAt (u, fun _ => false)) w I N (g.gate (u, fun _ => false)) l ^ 2| ≤
        (A ^ (3 * k + 1)) ^ 10 * ε := by
  have hR := 𝒳.one_le_R
  have hA1 : 1 ≤ A := by linarith
  set a := A ^ (3 * k + 1) with ha
  have ha2 : 2 ≤ a := two_le_pow hA k
  have ha0 : 0 ≤ a := by linarith
  set inner := innerPart GateFam.reg I (nearPart GateFam.reg N l) with hinner
  have hin : inner.length ≤ k := (List.length_filter_le _ _).trans hk
  set o : 𝒳.J → Bool := fun _ => false with ho
  set K : (𝒳.J → Bool) → Op W q := fun y => gprod (inner.map (gateAt (u, y))) with hK
  obtain ⟨h1, h2⟩ := digits_gprod (𝒳 := 𝒳) hA1 hε u inner
  have hpow : A ^ inner.length ≤ a := pow_le_pow_right₀ hA1 (by omega)
  have hKd : DigitsLE 𝒳.R a ε 1 K := by
    refine ⟨by rw [pow_one]; exact h1.trans hpow, h2.trans ?_⟩
    rw [pow_one]
    refine mul_le_mul_of_nonneg_right ?_ hε
    have h3 : (inner.length : ℝ) ≤ A ^ inner.length := by
      have h4 : (inner.length : ℝ) ≤ 2 ^ inner.length := by exact_mod_cast inner.length.lt_two_pow_self.le
      exact h4.trans (pow_le_pow_left₀ (by norm_num) hA _)
    calc (inner.length : ℝ) * A ^ inner.length ≤ A ^ inner.length * A ^ inner.length := by gcongr
      _ = A ^ (inner.length + inner.length) := (pow_add _ _ _).symm
      _ ≤ a := pow_le_pow_right₀ hA1 (by omega)
  set c₀ := scale GateFam.reg (gateAt (u, o)) w I N (g.gate (u, o)) l with hc₀
  have hc₀1 : c₀ ^ 2 ≤ a := by
    have h3 := scale_bounds (reg := GateFam.reg) (G := gateAt (u, o)) (w := w) (I := I) (N := N)
      (g := g.gate (u, o)) (l := l) (a := 11 / 10) (by norm_num) (hg _).1 (hg _).2
    have h4 : c₀ ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ (by linarith [h3.1]) h3.2 2
    linarith [show (11 / 10 : ℝ) ^ 2 ≤ 2 by norm_num]
  set F : (𝒳.J → Bool) → Op W q := fun y =>
    (K y)ᴴ * ((g.gate (u, y)).opᴴ * (g.gate (u, y)).op - ((c₀ ^ 2 : ℝ) : ℂ) • (1 : Op W q)) * K y with hF
  have hone : ‖(1 : Op W q)‖ ≤ 1 := (CStarRing.norm_one (E := Op W q)).le
  have hconst : DigitsLE 𝒳.R a ε 3 fun _ => ((c₀ ^ 2 : ℝ) : ℂ) • (1 : Op W q) := by
    refine DigitsLE.mono (m := 1) ⟨?_, ?_⟩ (by linarith) hε (by norm_num)
    · rw [digitNorm_const, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_one]
      exact (mul_le_of_le_one_right (sq_nonneg _) hone).trans hc₀1
    · simp only [sub_self]; rw [digitNorm_const, norm_zero]; positivity
  have hop : DigitsLE 𝒳.R a ε 1 fun y => (g.gate (u, y)).op := digits_op hA hε k u
  have hFd : DigitsLE 𝒳.R a ε 8 F :=
    (hKd.adj.mul hR ha2 hε ((hop.adj.mul hR ha2 hε hop).sub hR ha2 hε hconst)).mul hR ha2 hε hKd
  -- the values of the quadratic form
  have hφ : ∀ y, K y *ᵥ (Pi.single w 1 : Word W q → ℂ) ≠ 0 := fun y => NearList.gprod_mulVec_ne _ w
  have hval : ∀ y, quad (F y) (Pi.single w 1) = vnorm (K y *ᵥ (Pi.single w 1 : Word W q → ℂ)) ^ 2 *
      (scale GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l ^ 2 - c₀ ^ 2) := fun y => by
    have e : scale GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l ^ 2 =
        (vecMean (K y *ᵥ Pi.single w 1) ((g.gate (u, y)).opᴴ * (g.gate (u, y)).op)).re := scale_sq
    rw [hF]
    beta_reduce
    rw [quad_conj, quad_sub, quad_real_smul, GibbsDepth.quad_one, quad_eq_vecMean (hφ y), e]
    ring
  have h0 : quad (F o) (Pi.single w 1) = 0 := by rw [hval, ← hc₀, sub_self, mul_zero]
  have hw : vnorm (Pi.single w 1 : Word W q → ℂ) = 1 := by simp [vnorm]
  have h3 : |quad (F y) (Pi.single w 1)| ≤ a ^ 8 * ε := by
    have h4 := abs_quad_le (F y - F o) (Pi.single w 1)
    rw [quad_sub, h0, sub_zero, hw, one_pow, mul_one] at h4
    exact h4.trans ((norm_le_digitNorm hR (fun y => F y - F o) y).trans hFd.low)
  have h5 : 1 ≤ a ^ 2 * vnorm (K y *ᵥ (Pi.single w 1 : Word W q → ℂ)) ^ 2 := by
    have h6 : ‖ginv (inner.map (gateAt (u, y)))‖ ≤ a :=
      ((norm_le_digitNorm hR (fun y => ginv (inner.map (gateAt (u, y)))) y).trans
        (digits_ginv hA1 hε u inner).1).trans hpow
    have h7 := vnorm_mulVec_ge (T := K y) (ginv_mul_gprod _) h6 (Pi.single w 1)
    rw [hw] at h7
    rw [← mul_pow]
    exact one_le_pow₀ h7
  rw [hval, abs_mul, abs_of_nonneg (sq_nonneg _)] at h3
  set D := |scale GateFam.reg (gateAt (u, y)) w I N (g.gate (u, y)) l ^ 2 - c₀ ^ 2| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  calc D ≤ a ^ 2 * vnorm (K y *ᵥ (Pi.single w 1 : Word W q → ℂ)) ^ 2 * D := le_mul_of_one_le_left hD0 h5
    _ = a ^ 2 * (vnorm (K y *ᵥ (Pi.single w 1 : Word W q → ℂ)) ^ 2 * D) := by ring
    _ ≤ a ^ 2 * (a ^ 8 * ε) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = a ^ 10 * ε := by ring

end Digits

/-! ### Only the near gates matter -/

section Congr
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {reg : ι → Finset V} {G G' : ι → Gate V q}
  {w : Word V q} {I N : Finset V} {g g' : Gate V q} {l : List ι}

theorem collar_congr (h : ∀ j ∈ nearPart reg N l, G j = G' j) : collar reg G I N l = collar reg G' I N l := by
  have h1 : (nearPart reg N l).map G = (nearPart reg N l).map G' := List.map_congr_left h
  have h2 : (outerPart reg I (nearPart reg N l)).map G = (outerPart reg I (nearPart reg N l)).map G' :=
    List.map_congr_left fun j hj => h j (List.mem_of_mem_filter hj)
  rw [collar, collar, collarOn, collarOn, h1, h2]

theorem completed_congr (h : ∀ j ∈ nearPart reg N l, G j = G' j) (hg : g = g') :
    completed reg G w I N g l = completed reg G' w I N g' l := by
  rw [completed, completed, rangeProj, rangeProj, collar_congr h, hg]

theorem unitPart_congr (h : ∀ j ∈ nearPart reg N l, G j = G' j) (hg : g = g') :
    unitPart reg G w I N g l = unitPart reg G' w I N g' l := by
  rw [unitPart, unitPart, completed_congr h hg]

theorem scale_congr (h : ∀ j ∈ nearPart reg N l, G j = G' j) (hg : g = g') :
    scale reg G w I N g l = scale reg G' w I N g' l := by
  have h1 : (innerPart reg I (nearPart reg N l)).map G = (innerPart reg I (nearPart reg N l)).map G' :=
    List.map_congr_left fun j hj => h j (List.mem_of_mem_filter hj)
  rw [scale, scale, h1, hg]

theorem correction_congr (h : ∀ j ∈ nearPart reg N l, G j = G' j) (hg : g = g') {c c' : ℝ} (hc : c = c') :
    correction reg G w I N g l c = correction reg G' w I N g' l c' := by
  rw [correction, correction, completed_congr h hg, rangeProj, rangeProj, collar_congr h, hc]

end Congr

/-! ### Patches -/

section Patches
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ}
  {A ε : ℝ} {ℓ r : ℕ} {g j : GateFam 𝒳 pos q d A ε}

theorem sites_subset_patch : g.sites ⊆ g.patch ℓ := fun y hy => by
  obtain ⟨z, hz, e⟩ := core_eq_of_mem hy
  exact mem_nbhd.mpr ⟨z, by rw [GateFam.centre, e]; exact mem_singleton_self z,
    (g.diam z hz y hy).trans (by omega)⟩

theorem diam_patch : DiamLE (g.patch ℓ) (patchDiam ℓ d) := fun _ hx _ hy => dist_le_of_mem_nbhd_core hx hy

theorem ball_subset_patch : siteBall pos g.centre (2 * ℓ) ⊆ spinsAt pos (g.patch ℓ) :=
  spinsAt_mono (nbhd_mono Subset.rfl (Nat.le_add_right _ _))

theorem supp_subset_ball (h : d ≤ 2 * ℓ) (x : 𝒳.Cfg) : (g.gate x).supp ⊆ siteBall pos g.centre (2 * ℓ) :=
  fun y hy => by
    have h1 := mem_spinsAt.mp (g.supp x hy)
    obtain ⟨z, hz, e⟩ := core_eq_of_mem h1
    exact mem_siteBall.mpr ⟨z, by rw [GateFam.centre, e]; exact mem_singleton_self z,
      (g.diam z hz _ h1).trans h⟩

/-- A gate near `g` acts at sites in the patch of `g`. -/
theorem sites_subset_of_near (h : ¬ Disjoint j.reg (siteBall pos g.centre (2 * ℓ))) : j.sites ⊆ g.patch ℓ :=
  fun y hy => by
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨z, hz, h1⟩ := mem_siteBall.mp hw2
    exact mem_nbhd.mpr ⟨z, hz, (Site.dist_triangle z (pos w) y).trans
      (Nat.add_le_add h1 (j.diam _ (mem_spinsAt.mp hw1) y hy))⟩

/-- The patch of a gate near `g` contains the centre of `g`. -/
theorem centre_subset_of_near (h : ¬ Disjoint j.reg (siteBall pos g.centre (2 * ℓ))) :
    g.centre.Nonempty ∧ g.centre ⊆ j.patch ℓ := by
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨z, hz, h1⟩ := mem_siteBall.mp hw2
  have h2 := mem_spinsAt.mp hw1
  refine ⟨⟨z, hz⟩, fun z₁ hz₁ => ?_⟩
  obtain rfl := card_le_one.mp (card_core_le g.sites) z hz z₁ hz₁
  obtain ⟨z', hz', e⟩ := core_eq_of_mem h2
  refine mem_nbhd.mpr ⟨z', by rw [GateFam.centre, e]; exact mem_singleton_self z', ?_⟩
  have h3 := j.diam z' hz' _ h2
  have h4 := Site.dist_triangle z' (pos w) z
  rw [Site.dist_comm (pos w) z] at h4
  omega

/-- **At most one gate of every class is near a given gate.** -/
theorem length_nearPart_le (g : GateFam 𝒳 pos q d A ε) (cs : List (List (GateFam 𝒳 pos q d A ε)))
    (hcs : ∀ m ∈ cs, m.Pairwise fun g h => Disjoint (g.patch ℓ) (h.patch ℓ)) :
    (nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) cs.flatten).length ≤ cs.length := by
  induction cs with
  | nil => simp [nearPart]
  | cons m cs ih =>
    have h1 := ih fun m' hm' => hcs m' (List.mem_cons_of_mem _ hm')
    have h2 : (nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) m).length ≤ 1 := by
      have h3 : (nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) m).Pairwise fun g h =>
        Disjoint (g.patch ℓ) (h.patch ℓ) := (hcs m List.mem_cons_self).sublist List.filter_sublist
      have h4 : ∀ j ∈ nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) m,
          ¬ Disjoint j.reg (siteBall pos g.centre (2 * ℓ)) := fun j hj => by
        simpa using (List.mem_filter.mp hj).2
      revert h3 h4
      generalize nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) m = m'
      intro h3 h4
      match m', h3, h4 with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: t, h3, h4 =>
        exfalso
        obtain ⟨⟨z, hz⟩, h5⟩ := centre_subset_of_near (h4 a List.mem_cons_self)
        have h6 := (centre_subset_of_near (h4 b (List.mem_cons_of_mem _ List.mem_cons_self))).2
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp h3).1 b List.mem_cons_self) (h5 hz) (h6 hz)
    rw [nearPart, List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    rw [nearPart] at h1 h2
    omega

end Patches

/-! ### The matrices of one gate -/

/-- The numbers in the bound of the correction. -/
theorem correction_numbers {a b p e δ ξ κ : ℝ} {ℓ m : ℕ} (hξ : 0 < ξ) (hκ : 100 * κ * ξ ≤ 1) (hm : ℓ ≤ 2 * m)
    (ha0 : 0 ≤ a) (ha : a ≤ 11 / 10) (hb : 10 / 11 ≤ b) (hp : 2 ≤ p) (he0 : 0 ≤ e) (he : e ≤ Real.exp (κ * ℓ))
    (hδ : δ ≤ Real.exp (-(ℓ / (3 * ξ))) / 20) :
    (p * a ^ 2 * e ^ 2 * Real.exp (-(m / ξ)) + δ) / b ^ 2 ≤ 2 * p * Real.exp (-(ℓ / (3 * ξ))) := by
  have hm' : (ℓ : ℝ) / 2 ≤ m := by
    have h : (ℓ : ℝ) ≤ 2 * m := by exact_mod_cast hm
    linarith
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h4 : e ^ 2 * Real.exp (-(m / ξ)) ≤ Real.exp (-(ℓ / (3 * ξ))) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0 he 2) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 : ((ℓ : ℝ) / 2) / ξ ≤ (m : ℝ) / ξ := div_le_div_of_nonneg_right hm' hξ.le
    have h6 : 2 * (κ * ℓ) ≤ ℓ / (6 * ξ) := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : (100 * κ * ξ) * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hκ hℓ
      nlinarith
    have h7 : (ℓ : ℝ) / 2 / ξ = ℓ / (6 * ξ) + ℓ / (3 * ξ) := by field_simp; ring
    push_cast at h5 ⊢
    linarith
  have h8 : a ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h9 : (10 / 11 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
  set E := Real.exp (-(ℓ / (3 * ξ))) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hp0 : 0 ≤ p := by linarith
  rw [div_le_iff₀ (by linarith [show (0 : ℝ) < (10 / 11) ^ 2 by norm_num])]
  have h10 : p * a ^ 2 * e ^ 2 * Real.exp (-(m / ξ)) ≤ p * (11 / 10) ^ 2 * E := by
    calc p * a ^ 2 * e ^ 2 * Real.exp (-(m / ξ)) = p * a ^ 2 * (e ^ 2 * Real.exp (-(m / ξ))) := by ring
      _ ≤ p * (11 / 10) ^ 2 * E :=
        mul_le_mul (mul_le_mul_of_nonneg_left h8 hp0) h4 (by positivity) (by positivity)
  have h11 : 2 * E ≤ p * E := mul_le_mul_of_nonneg_right hp hE0
  have h12 : 2 * p * E * (10 / 11) ^ 2 ≤ 2 * p * E * b ^ 2 := mul_le_mul_of_nonneg_left h9 (by positivity)
  nlinarith

section Entry
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ}
  {A ε : ℝ} [NeZero q]

/-- The unitary matrix `V` of the gate `g`, if the gates `l` act before it. -/
def unitFam (ℓ : ℕ) (g : GateFam 𝒳 pos q d A ε) (l : List (GateFam 𝒳 pos q d A ε)) (x : 𝒳.Cfg) : Op W q :=
  unitPart GateFam.reg (gateAt x) 0 (siteBall pos g.centre ℓ) (siteBall pos g.centre (2 * ℓ)) (g.gate x) l

/-- The number `c` of the gate. It is computed with all low digits zero. -/
def scaleFam (ℓ : ℕ) (g : GateFam 𝒳 pos q d A ε) (l : List (GateFam 𝒳 pos q d A ε)) (x : 𝒳.Cfg) : ℝ :=
  scale GateFam.reg (gateAt (base x)) 0 (siteBall pos g.centre ℓ) (siteBall pos g.centre (2 * ℓ))
    (g.gate (base x)) l

/-- The correction `R` of the gate. -/
def corrFam (ℓ : ℕ) (g : GateFam 𝒳 pos q d A ε) (l : List (GateFam 𝒳 pos q d A ε)) (x : 𝒳.Cfg) : Op W q :=
  correction GateFam.reg (gateAt x) 0 (siteBall pos g.centre ℓ) (siteBall pos g.centre (2 * ℓ)) (g.gate x) l
    (scaleFam ℓ g l x)

variable {ℓ r k N₀ : ℕ} {ξ κ : ℝ} {g : GateFam 𝒳 pos q d A ε} {l : List (GateFam 𝒳 pos q d A ε)}
  {cs : List (List (GateFam 𝒳 pos q d A ε))}

theorem unitFam_mem_unitary (x : 𝒳.Cfg) : unitFam ℓ g l x ∈ unitary (Op W q) := unitPart_mem_unitary

theorem scaleFam_pos (x : 𝒳.Cfg) : 0 < scaleFam ℓ g l x := scale_pos

/-- The unitary matrix depends only on the bits in the patch. -/
theorem unitFam_loc {x x' : 𝒳.Cfg} (h : 𝒳.AgreeOn (g.patch ℓ) x x') : unitFam ℓ g l x = unitFam ℓ g l x' :=
  unitPart_congr (fun j hj => j.loc x x' (h.mono (sites_subset_of_near (by
    simpa using (List.mem_filter.mp hj).2)))) (g.loc x x' (h.mono sites_subset_patch))

omit [NeZero L] in
theorem agreeOn_base {S : Finset (Site L)} {x x' : 𝒳.Cfg} (h : 𝒳.AgreeOn S x x') :
    𝒳.AgreeOn S (base x) (base x') := ⟨h.1, fun _ _ => rfl⟩

theorem scaleFam_loc {x x' : 𝒳.Cfg} (h : 𝒳.AgreeOn (g.patch ℓ) x x') : scaleFam ℓ g l x = scaleFam ℓ g l x' :=
  scale_congr (fun j hj => j.loc _ _ ((agreeOn_base h).mono (sites_subset_of_near (by
    simpa using (List.mem_filter.mp hj).2)))) (g.loc _ _ ((agreeOn_base h).mono sites_subset_patch))

/-- The correction depends only on the bits in the patch. -/
theorem corrFam_loc {x x' : 𝒳.Cfg} (h : 𝒳.AgreeOn (g.patch ℓ) x x') : corrFam ℓ g l x = corrFam ℓ g l x' :=
  correction_congr (fun j hj => j.loc x x' (h.mono (sites_subset_of_near (by
    simpa using (List.mem_filter.mp hj).2)))) (g.loc x x' (h.mono sites_subset_patch)) (scaleFam_loc h)

omit [NeZero L] [NeZero q] in
theorem norm_gate_le (hg : ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10) (x : 𝒳.Cfg) :
    ‖(g.gate x).op‖ ≤ 11 / 10 ∧ ‖(g.gate x).inv‖ ≤ 11 / 10 := by
  obtain ⟨h1, h2⟩ := norm_le_of_unitary_or_weak (by norm_num) (hg x)
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩

/-- The digits of the unitary matrix. -/
theorem digits_unitFam (hA : 2 ≤ A) (hε : 0 ≤ ε)
    (hk : (nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) l).length ≤ k)
    (hg : ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10) (hs : (A ^ (3 * k + 1)) ^ 35 * ε ≤ 1 / 10)
    (u : 𝒳.I → Bool) : digitNorm 𝒳.R (fun y => unitFam ℓ g l (u, y)) ≤ (A ^ (3 * k + 1)) ^ 18 :=
  digits_unitPart hA hε hk (norm_gate_le hg) hs u

theorem le_scaleFam (hg : ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10) (x : 𝒳.Cfg) :
    10 / 11 ≤ scaleFam ℓ g l x := by
  have h := (scale_bounds (reg := GateFam.reg) (G := gateAt (base x)) (w := (0 : Word W q))
    (I := siteBall pos g.centre ℓ) (N := siteBall pos g.centre (2 * ℓ)) (g := g.gate (base x)) (l := l)
    (a := 11 / 10) (by norm_num) (norm_gate_le hg _).1 (norm_gate_le hg _).2).1
  exact le_trans (by norm_num) h

/-- The digits of the correction. -/
theorem digits_corrFam (hA : 2 ≤ A) (hε : 0 ≤ ε)
    (hk : (nearPart GateFam.reg (siteBall pos g.centre (2 * ℓ)) l).length ≤ k)
    (hg : ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10) (hs : (A ^ (3 * k + 1)) ^ 35 * ε ≤ 1 / 10)
    (u : 𝒳.I → Bool) : digitNorm 𝒳.R (fun y => corrFam ℓ g l (u, y)) ≤ (A ^ (3 * k + 1)) ^ 15 :=
  digits_correction hA hε hk (norm_gate_le hg) hs (le_scaleFam (ℓ := ℓ) (l := l) hg (u, fun _ => false)) u

theorem torusList (h : ShortGates cs ℓ r ξ κ) (x : 𝒳.Cfg) :
    TorusList pos GateFam.sites (gateAt x) (max d r) cs.flatten :=
  ⟨fun j _ => j.supp x, fun j _ => j.diam.mono (le_max_left _ _),
    fun w => (h.cone x w).trans fun _ hy => mem_distBall.mpr ((mem_distBall.mp hy).trans (le_max_right _ _))⟩

theorem nested (h : ShortGates cs ℓ r ξ κ) (hℓ : 4 * d + 2 * r ≤ ℓ) (C : Finset (Site L)) (x : 𝒳.Cfg) :
    Nested GateFam.reg (gateAt x) (siteBall pos C ℓ) (siteBall pos C (2 * ℓ)) cs.flatten
      (siteBall pos C (ℓ + max d r)) := (torusList h x).nested (by omega) C

/-- The unitary matrix acts on the spins of the patch. -/
theorem supp_unitFam (h : ShortGates cs ℓ r ξ κ) (hℓ : 4 * d + 2 * r ≤ ℓ) (x : 𝒳.Cfg) :
    SupportedOn (spinsAt pos (g.patch ℓ)) (unitFam ℓ g cs.flatten x) :=
  ((nested h hℓ g.centre x).supportedOn_unitPart (supp_subset_ball (by omega) x)).mono ball_subset_patch

/-- The correction acts on the spins of the patch. -/
theorem supp_corrFam (h : ShortGates cs ℓ r ξ κ) (hℓ : 4 * d + 2 * r ≤ ℓ) (x : 𝒳.Cfg) :
    SupportedOn (spinsAt pos (g.patch ℓ)) (corrFam ℓ g cs.flatten x) :=
  ((nested h hℓ g.centre x).supportedOn_correction (supp_subset_ball (by omega) x)).mono ball_subset_patch

/-- **Eq. (58) for the families.** -/
theorem op_mulVec (h : ShortGates cs ℓ r ξ κ) (hℓ : 4 * d + 2 * r ≤ ℓ) (x : 𝒳.Cfg) :
    (g.gate x).op *ᵥ (gprod (cs.flatten.map (gateAt x)) *ᵥ Pi.single 0 1) = (scaleFam ℓ g cs.flatten x : ℂ) •
      ((unitFam ℓ g cs.flatten x * (1 + corrFam ℓ g cs.flatten x)) *ᵥ
        (gprod (cs.flatten.map (gateAt x)) *ᵥ Pi.single 0 1)) :=
  (nested h hℓ g.centre x).op_mulVec (scaleFam_pos x)

/-- **The size of the correction**, for every input. -/
theorem norm_corrFam_le (h : ShortGates cs ℓ r ξ κ) (hN₀ : ∀ y, #{w | pos w = y} ≤ N₀) (hA : 2 ≤ A)
    (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ) (hℓ' : 4 * d + 2 * r ≤ ℓ) (hξ : 0 < ξ) (hκ : 100 * κ * ξ ≤ 1)
    (hg : ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10)
    (hlow : (A ^ (3 * cs.length + 1)) ^ 10 * ε ≤ Real.exp (-(ℓ / (3 * ξ))) / 20) (x : 𝒳.Cfg) :
    ‖corrFam ℓ g cs.flatten x‖ ≤ corrBound N₀ d ℓ ξ := by
  have hk := length_nearPart_le (ℓ := ℓ) g cs h.classes
  have h1 := (nested h hℓ' g.centre x).norm_correction_le (w := (0 : Word W q)) (g := g.gate x)
    (isDist_posDist pos) (h.decay x) (m := ℓ + 1 - (2 * d + r)) (by omega)
    (fun y hy z hz => by
      have := le_dist_of_notMem (ℓ := ℓ) (g.supp x) g.diam hy hz
      omega)
    (fun j _ hc i hi y hy z hz => by
      rw [not_or] at hc
      obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hc.2
      have h1 := le_dist_of_notMem (ℓ := ℓ) (g.supp x) g.diam hb2 hz
      have h2 : posDist pos i y ≤ r := mem_distBall.mp (h.cone x i hy)
      have h3 := j.diam _ (mem_spinsAt.mp hb1) _ (mem_spinsAt.mp hi)
      have h4 := Site.dist_triangle (pos b) (pos i) (pos z)
      have h5 := Site.dist_triangle (pos i) (pos y) (pos z)
      rw [posDist] at h1 h2 ⊢; omega)
    (scaleFam_pos (ℓ := ℓ) (g := g) (l := cs.flatten) x)
    (abs_scale_sq_sub_le hA hε hk (norm_gate_le hg) x.1 x.2)
  have hsupp : (#(g.gate x).supp : ℝ) ≤ N₀ * (2 * d + 1) ^ 2 := by
    exact_mod_cast (card_le_card (g.supp x)).trans (GridAmplitude.card_spinsAt_le hN₀ g.diam)
  refine h1.trans ((correction_numbers hξ hκ (by omega) (norm_nonneg _) (norm_gate_le hg x).1
    (le_scaleFam hg x) (by linarith [Nat.cast_nonneg (α := ℝ) #(g.gate x).supp]) (by positivity)
    (h.edge x _ List.filter_sublist g.centre (card_core_le _)) hlow).trans ?_)
  rw [corrBound]
  gcongr

end Entry

/-! ### The product of the unitary matrices -/

section Product
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ}
  {A ε : ℝ} [NeZero q] {ℓ r N₀ : ℕ} {ξ κ : ℝ} {g : GateFam 𝒳 pos q d A ε} {l : List (GateFam 𝒳 pos q d A ε)}
  {cs : List (List (GateFam 𝒳 pos q d A ε))}

/-- A part of the list is again a list in classes. -/
theorem _root_.LocalExpectations.ShortGates.sublist (h : ShortGates cs ℓ r ξ κ) (hl : l.Sublist cs.flatten) :
    ∃ cs' : List (List (GateFam 𝒳 pos q d A ε)), cs'.length = cs.length ∧ cs'.flatten = l ∧
      ShortGates cs' ℓ r ξ κ := by
  obtain ⟨cs', hcs', rfl⟩ := exists_layers_of_sublist hl
  refine ⟨cs', hcs'.length_eq, rfl, fun x => (h.decay x).sublist (hl.map _),
    fun g hg => h.near_one g (hl.subset hg),
    fun x w => (reach_mono (hl.map _) Subset.rfl).trans (h.cone x w),
    fun x l' hl' => h.edge x l' (hl'.trans hl), ?_⟩
  have h1 := h.classes
  clear hl h
  induction hcs' with
  | nil => simp
  | @cons m' m _ _ h2 _ ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (h1 m List.mem_cons_self).sublist h2
    · exact ih (fun m hm => h1 m (List.mem_cons_of_mem _ hm)) n hn

/-- The gates before an entry are again a list in classes. -/
theorem _root_.LocalExpectations.ShortGates.split (h : ShortGates cs ℓ r ξ κ)
    {l₁ l₂ : List (GateFam 𝒳 pos q d A ε)} (e : cs.flatten = l₁ ++ g :: l₂) :
    (∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10) ∧
      ∃ cs' : List (List (GateFam 𝒳 pos q d A ε)), cs'.length = cs.length ∧ cs'.flatten = l₂ ∧
        ShortGates cs' ℓ r ξ κ := by
  have h1 : (g :: l₂).Sublist cs.flatten := e ▸ List.sublist_append_right l₁ (g :: l₂)
  exact ⟨h.near_one g (h1.subset List.mem_cons_self), h.sublist ((List.sublist_cons_self g l₂).trans h1)⟩

/-- The product of the unitary matrices of all gates of a list. -/
def unitProd (ℓ : ℕ) (l : List (GateFam 𝒳 pos q d A ε)) (x : 𝒳.Cfg) : Op W q :=
  unitaries (fun j l => unitFam ℓ j l x) l

theorem unitProd_mem_unitary (x : 𝒳.Cfg) : unitProd ℓ l x ∈ unitary (Op W q) :=
  unitaries_mem_unitary (fun _ _ => unitFam_mem_unitary x) l

theorem digitNorm_listProd_le {J 𝔸 E : Type*} [Fintype J] [DecidableEq J] [NormedRing 𝔸] {R : J → ℝ}
    (hR : ∀ j, 1 ≤ R j) (h1 : ‖(1 : 𝔸)‖ ≤ 1) {D : ℝ} (hD : 0 ≤ D) (f : E → (J → Bool) → 𝔸) (l : List E)
    (h : ∀ p ∈ l, digitNorm R (f p) ≤ D) :
    digitNorm R (fun y => (l.map fun p => f p y).prod) ≤ D ^ l.length := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]; rw [digitNorm_const]; exact h1
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [pow_succ']
    exact (digitNorm_mul_le hR _ _).trans (mul_le_mul (h p List.mem_cons_self)
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp)) (digitNorm_nonneg hR) hD)

/-- The product of the unitary matrices that a local operator meets. -/
def hitU (ℓ : ℕ) (l : List (GateFam 𝒳 pos q d A ε)) (Z : Finset (Site L)) (x : 𝒳.Cfg) : Op W q :=
  hitProd (GateFam.patch ℓ) (fun j l => unitFam ℓ j l x) l Z

/-- The sites reached by the conjugation of an operator at the sites `Z`. -/
def hitSet (ℓ : ℕ) (l : List (GateFam 𝒳 pos q d A ε)) (Z : Finset (Site L)) : Finset (Site L) :=
  spread (GateFam.patch ℓ) l Z

/-- A conjugation of a local operator involves only few unitary matrices. -/
theorem conj_unitProd (h : ShortGates cs ℓ r ξ κ) (hℓ : 4 * d + 2 * r ≤ ℓ) (x : 𝒳.Cfg) {Z : Finset (Site L)}
    {B : Op W q} (hB : SupportedOn (spinsAt pos Z) B) :
    (unitProd ℓ cs.flatten x)ᴴ * B * unitProd ℓ cs.flatten x =
        (hitU ℓ cs.flatten Z x)ᴴ * B * hitU ℓ cs.flatten Z x ∧
      SupportedOn (spinsAt pos (hitSet ℓ cs.flatten Z))
        ((unitProd ℓ cs.flatten x)ᴴ * B * unitProd ℓ cs.flatten x) :=
  conj_unitaries (P := GateFam.patch ℓ) (σ := spinsAt pos) (U := fun j l => unitFam ℓ j l x)
    disjoint_spinsAt spinsAt_mono (fun _ _ => unitFam_mem_unitary x) (l := cs.flatten)
    (fun _ _ _ e => by
      obtain ⟨-, cs', -, rfl, h'⟩ := h.split e
      exact supp_unitFam h' hℓ x) hB

/-- The matrices that are met depend only on the bits in the set that is reached. -/
theorem hitU_loc {Z : Finset (Site L)} {x x' : 𝒳.Cfg} (hx : 𝒳.AgreeOn (hitSet ℓ l Z) x x') :
    hitU ℓ l Z x = hitU ℓ l Z x' := by
  rw [hitU, hitU, hitProd, hitProd]
  exact congrArg List.prod (List.map_congr_left fun p hp =>
    unitFam_loc (hx.mono (patch_subset_spread l Z p hp)))

/-- The set that is reached, and the number of the matrices. -/
theorem hitSet_subset (h : ShortGates cs ℓ r ξ κ) (Z : Finset (Site L)) :
    hitSet ℓ cs.flatten Z ⊆ nbhd Z (cs.length * patchDiam ℓ d) ∧
      (hits (GateFam.patch ℓ) cs.flatten Z).length ≤ cs.length * #(nbhd Z (cs.length * patchDiam ℓ d)) := by
  rw [nbhd_eq_distNbhd]
  exact spread_flatten_subset (P := GateFam.patch ℓ) (D := patchDiam ℓ d) Site.isDist cs Z h.classes
    fun _ _ j _ => diam_patch (g := j)

theorem hitU_eq (l : List (GateFam 𝒳 pos q d A ε)) (Z : Finset (Site L)) (x : 𝒳.Cfg) :
    hitU ℓ l Z x = ((hits (GateFam.patch ℓ) l Z).map fun p => unitFam ℓ p.1 p.2 x).prod := rfl

theorem digits_hitU_le {Z : Finset (Site L)} {u : 𝒳.I → Bool} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ p ∈ hits (GateFam.patch ℓ) l Z, digitNorm 𝒳.R (fun y => unitFam ℓ p.1 p.2 (u, y)) ≤ D) :
    digitNorm 𝒳.R (fun y => hitU ℓ l Z (u, y)) ≤ D ^ (hits (GateFam.patch ℓ) l Z).length := by
  have h1 := digitNorm_listProd_le (J := 𝒳.J) (𝔸 := Op W q)
    (E := GateFam 𝒳 pos q d A ε × List (GateFam 𝒳 pos q d A ε)) 𝒳.one_le_R
    (CStarRing.norm_one (E := Op W q)).le hD (fun p y => unitFam ℓ p.1 p.2 (u, y))
    (hits (GateFam.patch ℓ) l Z) h
  have e : (fun y => hitU ℓ l Z (u, y)) =
      fun y => ((hits (GateFam.patch ℓ) l Z).map fun p => unitFam ℓ p.1 p.2 (u, y)).prod :=
    funext fun y => hitU_eq l Z (u, y)
  rw [e]
  exact h1

/-- The digits of the product of the matrices that are met. -/
theorem digits_hitU (h : ShortGates cs ℓ r ξ κ) (hA : 2 ≤ A) (hε : 0 ≤ ε)
    (hs : (A ^ (3 * cs.length + 1)) ^ 35 * ε ≤ 1 / 10) (Z : Finset (Site L)) (u : 𝒳.I → Bool) :
    digitNorm 𝒳.R (fun y => hitU ℓ cs.flatten Z (u, y)) ≤
      ((A ^ (3 * cs.length + 1)) ^ 18) ^ (hits (GateFam.patch ℓ) cs.flatten Z).length := by
  have hD : 0 ≤ (A ^ (3 * cs.length + 1)) ^ 18 := pow_nonneg (pow_nonneg (by linarith) _) _
  refine digits_hitU_le hD fun p hp => ?_
  obtain ⟨l₁, e⟩ := exists_split_of_mem_hits _ _ p hp
  obtain ⟨h4, cs', h5, h6, h'⟩ := h.split e
  have h7 := (length_nearPart_le (ℓ := ℓ) p.1 cs' h'.classes).trans h5.le
  rw [h6] at h7
  exact digits_unitFam hA hε h7 h4 hs u

/-- The number of sites near a set of diameter `ρ`. -/
theorem card_nbhd_le_of_diamLE {Z : Finset (Site L)} {ρ : ℕ} (hZ : DiamLE Z ρ) (s : ℕ) :
    #(nbhd Z s) ≤ (2 * (ρ + s) + 1) ^ 2 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [nbhd_empty, card_empty]; exact Nat.zero_le _
  · refine (card_le_card ?_).trans (card_nbhd_singleton_le z (ρ + s))
    rw [← nbhd_nbhd]
    exact nbhd_mono (hZ.subset_nbhd_singleton hz) le_rfl

/-- **The conjugation with the product of all unitary matrices** maps letters to letters. -/
theorem conjLetters (h : ShortGates cs ℓ r ξ κ) (hA : 2 ≤ A) (hε : 0 ≤ ε) (hℓ : 4 * d + 2 * r ≤ ℓ)
    (hs : (A ^ (3 * cs.length + 1)) ^ 35 * ε ≤ 1 / 10) {ρ₀ ρ' : ℕ} {A₀ A' : ℝ} (hA₀ : 0 ≤ A₀)
    (hρ : ρ₀ + 2 * (cs.length * patchDiam ℓ d) ≤ ρ') (hA' : A₀ * A ^ conjExp cs.length ℓ d ρ₀ ≤ A') :
    ConjLetters 𝒳 pos q ρ₀ A₀ ρ' A' (unitProd ℓ cs.flatten) := by
  intro a
  have hR := 𝒳.one_le_R
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨h1, h2⟩ := hitSet_subset h a.patch
  have hconj := fun x => conj_unitProd h hℓ x (a.supp x)
  have hloc : ∀ x x', 𝒳.AgreeOn (hitSet ℓ cs.flatten a.patch) x x' →
      (unitProd ℓ cs.flatten x)ᴴ * a.op x * unitProd ℓ cs.flatten x =
        (unitProd ℓ cs.flatten x')ᴴ * a.op x' * unitProd ℓ cs.flatten x' := fun x x' hx => by
    rw [(hconj x).1, (hconj x').1, hitU_loc hx, a.loc x x' (hx.mono (subset_spread _ _))]
  have hnorm : ∀ x, ‖(unitProd ℓ cs.flatten x)ᴴ * a.op x * unitProd ℓ cs.flatten x‖ ≤ 1 := fun x => by
    have hU := unitProd_mem_unitary (ℓ := ℓ) (l := cs.flatten) x
    rw [CStarRing.norm_mul_mem_unitary _ hU]
    exact (CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)).le.trans (a.norm_le x)
  have hdig : ∀ u, digitNorm 𝒳.R (fun y => (unitProd ℓ cs.flatten (u, y))ᴴ * a.op (u, y) *
      unitProd ℓ cs.flatten (u, y)) ≤ A' := fun u => by
    have e : (fun y => (unitProd ℓ cs.flatten (u, y))ᴴ * a.op (u, y) * unitProd ℓ cs.flatten (u, y)) =
      fun y => (hitU ℓ cs.flatten a.patch (u, y))ᴴ * a.op (u, y) * hitU ℓ cs.flatten a.patch (u, y) :=
      funext fun y => (hconj (u, y)).1
    rw [e]
    have h3 := digits_hitU h hA hε hs a.patch u
    set m := (hits (GateFam.patch ℓ) cs.flatten a.patch).length with hm
    set D : ℝ := (A ^ (3 * cs.length + 1)) ^ 18 with hD
    have hD0 : 0 ≤ D := by positivity
    have h4 : m ≤ cs.length * (2 * (ρ₀ + cs.length * patchDiam ℓ d) + 1) ^ 2 :=
      h2.trans (Nat.mul_le_mul_left _ (card_nbhd_le_of_diamLE a.diam _))
    have h5 := (digitNorm_mul_le hR (fun y => (hitU ℓ cs.flatten a.patch (u, y))ᴴ) fun y => a.op (u, y)).trans
      (mul_le_mul ((digitNorm_conjTranspose _ _).le.trans h3) (a.digits u) (digitNorm_nonneg hR)
        (by positivity))
    refine (digitNorm_mul_le hR _ _).trans ((mul_le_mul h5 h3 (digitNorm_nonneg hR) (by positivity)).trans
      (le_trans ?_ hA'))
    have h6 : D ^ m * D ^ m ≤ A ^ conjExp cs.length ℓ d ρ₀ := by
      rw [← pow_add, hD, ← pow_mul, ← pow_mul]
      refine pow_le_pow_right₀ hA1 ?_
      rw [conjExp]
      calc (3 * cs.length + 1) * (18 * (m + m)) = 36 * (3 * cs.length + 1) * m := by ring
        _ ≤ 36 * (3 * cs.length + 1) * (cs.length * (2 * (ρ₀ + cs.length * patchDiam ℓ d) + 1) ^ 2) :=
          Nat.mul_le_mul_left _ h4
        _ = _ := by ring
    calc D ^ m * A₀ * D ^ m = A₀ * (D ^ m * D ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 hA₀
  exact ⟨{ op := fun x => (unitProd ℓ cs.flatten x)ᴴ * a.op x * unitProd ℓ cs.flatten x
           patch := hitSet ℓ cs.flatten a.patch
           diam := ((a.diam.nbhd _).subset h1).mono hρ
           supp := fun x => (hconj x).2
           loc := hloc
           norm_le := hnorm
           digits := hdig }, fun _ => rfl⟩

end Product

/-! ### The corrections -/

section Corrections
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ}
  {A ε : ℝ} [NeZero q] {ℓ r N₀ : ℕ} {ξ κ : ℝ} {g : GateFam 𝒳 pos q d A ε} {l : List (GateFam 𝒳 pos q d A ε)}
  {cs : List (List (GateFam 𝒳 pos q d A ε))}

/-- The corrections of all gates, conjugated by the unitary matrices of the gates that act before. -/
def corrList (ℓ : ℕ) : List (GateFam 𝒳 pos q d A ε) → List (𝒳.Cfg → Op W q)
  | [] => []
  | g :: l => (fun x => (unitProd ℓ l x)ᴴ * corrFam ℓ g l x * unitProd ℓ l x) :: corrList ℓ l

theorem length_corrList (l : List (GateFam 𝒳 pos q d A ε)) : (corrList ℓ l).length = l.length := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [corrList, List.length_cons, List.length_cons, ih]

theorem corrList_apply (x : 𝒳.Cfg) (l : List (GateFam 𝒳 pos q d A ε)) : (corrList ℓ l).map (fun f => f x) =
    corrections (fun j l => unitFam ℓ j l x) (fun j l => corrFam ℓ j l x) l := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [corrList, List.map_cons, ih]; rfl

theorem mem_corrList {f : 𝒳.Cfg → Op W q} : ∀ {l : List (GateFam 𝒳 pos q d A ε)}, f ∈ corrList ℓ l →
    ∃ l₁ g l₂, l = l₁ ++ g :: l₂ ∧ f = fun x => (unitProd ℓ l₂ x)ᴴ * corrFam ℓ g l₂ x * unitProd ℓ l₂ x
  | [], h => absurd h List.not_mem_nil
  | g :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], g, l, rfl, rfl⟩
    · obtain ⟨l₁, g', l₂, rfl, e⟩ := mem_corrList h
      exact ⟨g :: l₁, g', l₂, rfl, e⟩

/-- **A correction, conjugated by the unitary matrices of the gates before**, is a small multiple of one
letter. -/
theorem nearWords_corr (h : ShortGates cs ℓ r ξ κ) (hN₀ : ∀ y, #{w | pos w = y} ≤ N₀) (hA : 2 ≤ A)
    (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ) (hℓ' : 4 * d + 2 * r ≤ ℓ) (hξ : 0 < ξ) (hκ : 100 * κ * ξ ≤ 1)
    (hg : ∀ x, (g.gate x).IsUnitary ∨ (g.gate x).size ≤ 1 / 10)
    (hs : (A ^ (3 * cs.length + 1)) ^ 35 * ε ≤ 1 / 10)
    (hlow : (A ^ (3 * cs.length + 1)) ^ 10 * ε ≤ Real.exp (-(ℓ / (3 * ξ))) / 20)
    {ρ' : ℕ} {A' Λ μ : ℝ} (hΛ : 0 ≤ Λ) (hρ : patchDiam ℓ d + 2 * (cs.length * patchDiam ℓ d) ≤ ρ')
    (hA' : A ^ (45 * cs.length + 15 + conjExp cs.length ℓ d (patchDiam ℓ d)) / corrBound N₀ d ℓ ξ ≤ A') :
    NearWords 𝒳 pos ρ' A' Λ μ (corrBound N₀ d ℓ ξ * Λ) μ 0
      fun x => (unitProd ℓ cs.flatten x)ᴴ * corrFam ℓ g cs.flatten x * unitProd ℓ cs.flatten x := by
  set B := corrBound N₀ d ℓ ξ with hB
  have hB0 : 0 < B := corrBound_pos _ _ _ _
  have hB1 : 0 ≤ B⁻¹ := inv_nonneg.mpr hB0.le
  have hA0 : 0 ≤ A := by linarith
  have hk := length_nearPart_le (ℓ := ℓ) g cs h.classes
  have hnorm : ∀ x, ‖((B⁻¹ : ℝ) : ℂ) • corrFam ℓ g cs.flatten x‖ ≤ 1 := fun x => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB1, inv_mul_le_one₀ hB0]
    exact norm_corrFam_le h hN₀ hA hε hℓ hℓ' hξ hκ hg hlow x
  have hdig : ∀ u, digitNorm 𝒳.R (fun y => ((B⁻¹ : ℝ) : ℂ) • corrFam ℓ g cs.flatten (u, y)) ≤
      A ^ (45 * cs.length + 15) / B := fun u => by
    rw [digitNorm_smul, Complex.norm_real, Real.norm_of_nonneg hB1, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((digits_corrFam hA hε hk hg hs u).trans_eq ?_) hB1
    rw [← pow_mul]; congr 1; ring
  let a : Letter 𝒳 pos q (patchDiam ℓ d) (A ^ (45 * cs.length + 15) / B) :=
    { op := fun x => ((B⁻¹ : ℝ) : ℂ) • corrFam ℓ g cs.flatten x
      patch := g.patch ℓ
      diam := diam_patch
      supp := fun x => (supp_corrFam h hℓ' x).smul _
      loc := fun x x' hx => by rw [corrFam_loc hx]
      norm_le := hnorm
      digits := hdig }
  obtain ⟨a', ha'⟩ := conjLetters h hA hε hℓ' hs (by positivity) hρ (A' := A')
    (le_trans (le_of_eq (by rw [pow_add _ (45 * cs.length + 15)]; ring)) hA') a
  have h1 := Letter.nearWords (μ := μ) hΛ a' hB0.le
  have e : (fun x => (unitProd ℓ cs.flatten x)ᴴ * corrFam ℓ g cs.flatten x * unitProd ℓ cs.flatten x) =
      fun x => ((B : ℝ) : ℂ) • a'.op x := funext fun x => by
    have h2 : a.op x = ((B⁻¹ : ℝ) : ℂ) • corrFam ℓ g cs.flatten x := rfl
    rw [ha' x, h2, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hB0.ne',
      Complex.ofReal_one, one_smul]
  rw [e]
  exact h1

/-- **Eq. (58) for the whole list.** -/
theorem gprod_mulVec (h : ShortGates cs ℓ r ξ κ) (hℓ : 4 * d + 2 * r ≤ ℓ) (x : 𝒳.Cfg) :
    ∃ c : ℂ, c ≠ 0 ∧ gprod (gatesAt cs.flatten x) *ᵥ Pi.single 0 1 =
      c • ((unitProd ℓ cs.flatten x * ((corrList ℓ cs.flatten).map fun f => 1 + f x).prod) *ᵥ
        Pi.single 0 1) := by
  have h1 := gprod_mulVec_eq_normal (U := fun j l => unitFam ℓ j l x) (R := fun j l => corrFam ℓ j l x)
    (c := fun j l => scaleFam ℓ j l x) (G := gateAt x) (φ := Pi.single 0 1) (fun _ _ => unitFam_mem_unitary x)
    (gs := cs.flatten) fun l₁ j l₂ e => by
      obtain ⟨-, cs', -, rfl, h'⟩ := h.split e
      exact op_mulVec h' hℓ x
  have h2 : 0 < scales (fun j l => scaleFam ℓ j l x) cs.flatten := scales_pos (fun _ _ => scaleFam_pos x) _
  refine ⟨_, Complex.ofReal_ne_zero.mpr h2.ne', h1.trans ?_⟩
  rw [← corrList_apply, List.map_map]
  rfl

end Corrections

/-! ### Sorting the layers -/

section Lists
variable {E : Type*} {ls ls' k k' : List (List E)}

theorem flatten_perm (h : List.Forall₂ List.Perm ls' ls) : ls'.flatten.Perm ls.flatten := by
  induction h with
  | nil => exact .refl _
  | cons h1 _ ih => rw [List.flatten_cons, List.flatten_cons]; exact h1.append ih

theorem flatten_sublist (h : List.Forall₂ List.Sublist ls' ls) : ls'.flatten.Sublist ls.flatten := by
  induction h with
  | nil => exact .slnil
  | cons h1 _ ih => rw [List.flatten_cons, List.flatten_cons]; exact h1.append ih

/-- A part of the sorted list is a sorted part of the list. -/
theorem exists_part (h : List.Forall₂ List.Perm ls' ls) (h' : List.Forall₂ List.Sublist k' ls') :
    ∃ k, List.Forall₂ List.Perm k' k ∧ List.Forall₂ List.Sublist k ls := by
  induction h' generalizing ls with
  | nil => cases h; exact ⟨[], .nil, .nil⟩
  | cons h1 _ ih =>
    cases h with
    | cons h2 h3 =>
      obtain ⟨k, h4, h5⟩ := ih h3
      obtain ⟨m, h6, h7⟩ := h1.subperm.trans h2.subperm
      exact ⟨m :: k, .cons h6.symm h4, .cons h7 h5⟩

end Lists

section Sorted
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {G : ι → Gate V q} {ls ls' k k' : List (List ι)}
  {reg : ι → Finset V} {I Z : Finset V}

theorem disjoint_of_sublist (h : List.Forall₂ List.Sublist k ls) (hd : ∀ m ∈ ls, DisjointLayer (m.map G)) :
    ∀ m ∈ k, DisjointLayer (m.map G) := by
  induction h with
  | nil => simp
  | @cons m' m _ _ h1 _ ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (hd m List.mem_cons_self).sublist (h1.map G)
    · exact ih (fun m hm => hd m (List.mem_cons_of_mem _ hm)) n hn

/-- The product of all gates does not depend on the order in the layers. -/
theorem gprod_sorted (h : List.Forall₂ List.Perm k' k) (hd : ∀ m ∈ k, DisjointLayer (m.map G)) :
    gprod (k'.flatten.map G) = gprod (k.flatten.map G) ∧
      ginv (k'.flatten.map G) = ginv (k.flatten.map G) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons m' m _ _ h1 _ ih =>
    obtain ⟨h2, h3⟩ := ih fun m hm => hd m (List.mem_cons_of_mem _ hm)
    have h4 := hd m List.mem_cons_self
    rw [List.flatten_cons, List.flatten_cons, List.map_append, List.map_append, gprod_append, gprod_append,
      ginv_append, ginv_append, h2, h3, h4.gprod_perm (h1.symm.map G), h4.ginv_perm (h1.symm.map G)]
    exact ⟨rfl, rfl⟩

/-- The edge does not depend on the order in the layers. -/
theorem edgeOn_sorted (h : List.Forall₂ List.Perm k' k) (hd : ∀ m ∈ k, DisjointLayer (m.map G)) :
    edgeOn reg G I k'.flatten = edgeOn reg G I k.flatten := by
  have h1 : uncrossed reg I k'.flatten = (k'.map (uncrossed reg I)).flatten := by
    rw [uncrossed, List.filter_flatten]; rfl
  have h2 : uncrossed reg I k.flatten = (k.map (uncrossed reg I)).flatten := by
    rw [uncrossed, List.filter_flatten]; rfl
  have h3 : List.Forall₂ List.Perm (k'.map (uncrossed reg I)) (k.map (uncrossed reg I)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun _ _ h => h.filter _
  have h4 : ∀ m ∈ k.map (uncrossed reg I), DisjointLayer (m.map G) := fun m hm => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    exact (hd n hn).sublist (List.filter_sublist.map G)
  rw [edgeOn, edgeOn, (gprod_sorted h hd).1, h1, h2, (gprod_sorted h3 h4).2]

/-- The cones do not depend on the order in the layers. -/
theorem reach_sorted (h : List.Forall₂ List.Perm k' k) (hd : ∀ m ∈ k, DisjointLayer (m.map G)) :
    reach (k'.flatten.map G) Z ⊆ reach (k.flatten.map G) Z := by
  induction h with
  | nil => exact Subset.rfl
  | @cons m' m a b h1 _ ih =>
    have h2 := ih fun m hm => hd m (List.mem_cons_of_mem _ hm)
    have h3 := hd m List.mem_cons_self
    intro x hx
    rw [List.flatten_cons, List.map_append] at hx ⊢
    rcases mem_reach_layer (h3.perm (h1.symm.map G)) hx with hx | ⟨g, hg, hxg, hm⟩
    · exact reach_mono (List.sublist_append_right _ _) Subset.rfl (h2 hx)
    · obtain ⟨m₁, m₂, e⟩ := List.append_of_mem ((h1.map G).mem_iff.mp hg)
      rw [e, List.append_assoc]
      refine reach_mono (List.sublist_append_right m₁ _) Subset.rfl ?_
      rw [List.cons_append]
      refine supp_subset_reach (fun hd' => hm (hd'.mono_right ?_)) hxg
      exact h2.trans (reach_mono (List.sublist_append_right _ _) Subset.rfl)

end Sorted

end NormalizeFamilies

/-! ### The main results -/

open NormalizeFamilies Normal BranchDecay

section Main
variable {L : ℕ} [NeZero L] {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ}
  {A ε : ℝ} [NeZero q]

/-- **Lemma 9 for families of gates**, in classes. -/
theorem exists_normal_family {cs : List (List (GateFam 𝒳 pos q d A ε))} {ℓ r N₀ : ℕ} {ξ κ : ℝ}
    (h : ShortGates cs ℓ r ξ κ) (hN₀ : ∀ y, #{w | pos w = y} ≤ N₀) (hA : 2 ≤ A) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ)
    (hℓ' : 4 * d + 2 * r ≤ ℓ) (hξ : 0 < ξ) (hκ : 100 * κ * ξ ≤ 1)
    (hlow : A ^ (108 * cs.length + 36) * ε ≤ Real.exp (-(ℓ / (3 * ξ))) / 20) :
    ∃ (U : 𝒳.Cfg → Op W q) (G : List (𝒳.Cfg → Op W q)),
      (∀ x, U x ∈ unitary (Op W q)) ∧ G.length = cs.flatten.length ∧
      (∀ {ρ₀ ρ' : ℕ} {A₀ A' : ℝ}, 0 ≤ A₀ → ρ₀ + 2 * (cs.length * patchDiam ℓ d) ≤ ρ' →
        A₀ * A ^ conjExp cs.length ℓ d ρ₀ ≤ A' → ConjLetters 𝒳 pos q ρ₀ A₀ ρ' A' U) ∧
      (∀ f ∈ G, ∀ {ρ' : ℕ} {A' Λ μ : ℝ}, 0 ≤ Λ → patchDiam ℓ d + 2 * (cs.length * patchDiam ℓ d) ≤ ρ' →
        A ^ (45 * cs.length + 15 + conjExp cs.length ℓ d (patchDiam ℓ d)) / corrBound N₀ d ℓ ξ ≤ A' →
          NearWords 𝒳 pos ρ' A' Λ μ (corrBound N₀ d ℓ ξ * Λ) μ 0 f) ∧
      ∀ x, ∃ c : ℂ, c ≠ 0 ∧ gprod (gatesAt cs.flatten x) *ᵥ Pi.single 0 1 =
        c • ((U x * (G.map fun f => 1 + f x).prod) *ᵥ Pi.single 0 1) := by
  have hA1 : 1 ≤ A := by linarith
  have hE : Real.exp (-(ℓ / (3 * ξ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have key : ∀ m ≤ 36, (A ^ (3 * cs.length + 1)) ^ m * ε ≤ Real.exp (-(ℓ / (3 * ξ))) / 20 := fun m hm => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) hlow
    rw [← pow_mul]
    exact pow_le_pow_right₀ hA1 ((Nat.mul_le_mul_left _ hm).trans (by omega))
  have hs : (A ^ (3 * cs.length + 1)) ^ 35 * ε ≤ 1 / 10 := (key 35 (by norm_num)).trans (by linarith)
  refine ⟨unitProd ℓ cs.flatten, corrList ℓ cs.flatten, unitProd_mem_unitary, length_corrList _,
    fun hA₀ hρ hA' => conjLetters h hA hε hℓ' hs hA₀ hρ hA', fun f hf {ρ' A' Λ μ} hΛ hρ hA' => ?_,
    gprod_mulVec h hℓ'⟩
  obtain ⟨l₁, g, l₂, e, rfl⟩ := mem_corrList hf
  obtain ⟨hg, cs', h1, rfl, h'⟩ := h.split e
  rw [← h1] at hs hρ hA' key
  exact nearWords_corr h' hN₀ hA hε hℓ hℓ' hξ hκ hg hs (key 10 (by norm_num)) hΛ hρ hA'

/-- **Layers can be sorted into classes**, `N + 1` for every layer. The product does not change. -/
theorem ShortLayers.exists_classes {ls : List (List (GateFam 𝒳 pos q d A ε))} {ℓ r N : ℕ} {ξ κ : ℝ}
    (h : ShortLayers ls ℓ r N ξ κ) : ∃ cs : List (List (GateFam 𝒳 pos q d A ε)),
      cs.length = ls.length * (N + 1) ∧ ShortGates cs ℓ r ξ κ ∧ cs.flatten.length = ls.flatten.length ∧
        ∀ x, gprod (gatesAt cs.flatten x) = gprod (gatesAt ls.flatten x) := by
  -- the classes of every layer
  have hcs : ∃ css : List (List (List (GateFam 𝒳 pos q d A ε))), css.flatten.length = ls.length * (N + 1) ∧
      List.Forall₂ List.Perm (css.map List.flatten) ls ∧
        ∀ m ∈ css.flatten, m.Pairwise fun g h => Disjoint (g.patch ℓ) (h.patch ℓ) := by
    have h1 := h.crowd
    clear h
    induction ls with
    | nil => exact ⟨[], by simp, .nil, by simp⟩
    | cons m ls ih =>
      obtain ⟨css, h2, h3, h4⟩ := ih fun m hm => h1 m (List.mem_cons_of_mem _ hm)
      obtain ⟨cs, h5, h6, h7⟩ := Normal.exists_classes
        (fun g h : GateFam 𝒳 pos q d A ε => ¬ Disjoint (g.patch ℓ) (h.patch ℓ)) m (h1 m List.mem_cons_self)
      refine ⟨cs :: css, ?_, .cons h6 h3, fun n hn => ?_⟩
      · rw [List.flatten_cons, List.length_append, h2, h5, List.length_cons]; ring
      · rw [List.flatten_cons] at hn
        rcases List.mem_append.mp hn with hn | hn
        · exact (h7 n hn).imp fun h => not_not.mp h
        · exact h4 n hn
  obtain ⟨css, h1, h2, h3⟩ := hcs
  have e : css.flatten.flatten = (css.map List.flatten).flatten := by
    rw [List.flatten_flatten]
  have hd : ∀ x, ∀ m ∈ ls, DisjointLayer (m.map (gateAt x)) := fun x m hm => h.disjoint m hm x
  have hperm := flatten_perm h2
  rw [← e] at hperm
  -- the parts of the sorted list
  have hpart : ∀ l : List (GateFam 𝒳 pos q d A ε), l.Sublist css.flatten.flatten →
      ∃ k' k : List (List (GateFam 𝒳 pos q d A ε)), k'.flatten = l ∧ List.Forall₂ List.Perm k' k ∧
        k.flatten.Sublist ls.flatten ∧ ∀ x, ∀ m ∈ k, DisjointLayer (m.map (gateAt x)) := fun l hl => by
    rw [e] at hl
    obtain ⟨k', h4, h5⟩ := exists_layers_of_sublist hl
    obtain ⟨k, h6, h7⟩ := exists_part h2 h4
    exact ⟨k', k, h5, h6, flatten_sublist h7, fun x => disjoint_of_sublist h7 (hd x)⟩
  refine ⟨css.flatten, h1, ⟨fun x hs hhs => ?_, fun g hg => h.near_one g (hperm.mem_iff.mp hg), fun x w => ?_,
    fun x l hl => ?_, h3⟩, hperm.length_eq, fun x => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hhs
    obtain ⟨k', k, rfl, h4, h5, h6⟩ := hpart l hl
    have h7 := h.decay x (k.flatten.map (gateAt x)) (h5.map _)
    rw [← (gprod_sorted h4 (h6 x)).1] at h7
    exact h7
  · have h4 := reach_sorted (Z := {w}) h2 (hd x)
    rw [← e] at h4
    exact h4.trans (h.cone x w)
  · obtain ⟨k', k, rfl, h4, h5, h6⟩ := hpart l hl
    have h7 := h.edge x k.flatten h5
    intro C hC
    have h8 : edgeOn GateFam.reg (gateAt x) (siteBall pos C ℓ) k'.flatten =
        edgeOn GateFam.reg (gateAt x) (siteBall pos C ℓ) k.flatten := edgeOn_sorted h4 (h6 x)
    change ‖edgeOn GateFam.reg (gateAt x) (siteBall pos C ℓ) k'.flatten‖ *
      ‖(edgeOn GateFam.reg (gateAt x) (siteBall pos C ℓ) k'.flatten)⁻¹‖ ≤ _
    rw [h8]
    exact h7 C hC
  · have h4 := (gprod_sorted h2 (hd x)).1
    rw [← e] at h4
    exact h4

end Main

end LocalExpectations
