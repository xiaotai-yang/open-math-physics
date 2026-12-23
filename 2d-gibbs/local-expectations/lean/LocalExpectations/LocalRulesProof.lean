import LocalExpectations.BranchMeans
import LocalExpectations.InputFamily
import LocalExpectations.LocalMean
import LocalExpectations.LocalRules
import LocalExpectations.MeasurementFamily
import GibbsDepth.GibbsEntropy

/-!
# From means in the branch vectors to the rules for the programs

The programs of Proposition 2 need two kinds of numbers for every input `x`: the conditional probability of
one digit of the label, and means of matrix units on a few sites in the state of the current branch.
`LocalRules` says that these numbers are quotients of local computations. BranchMeans.lean writes them as
means of local operators in the vectors of the branches. This file puts the two together.

**The hypothesis.** `LocalMeans 𝒳 pos ψ X …` says that the means in the vectors `ψ x` of all operators on the
spins `X`, multiplied with one positive function, are local computations. It is the conclusion of the theorem
on branch means (`LocalMeans.of_count`).

**The operators are word sums.**
* `LocalFamily.nearWords_digitOp`, `LocalFamily.nearWords_digitOp_add`: the operator of one digit, and the sum
  over the two letters, are one letter on a ball around the digit. The reason is that the steps near a digit
  depend only on the input near this digit, and not on the low digits (`LocalFamily`).
* `nearWords_matrixUnit`: a matrix unit on `k` sites is a product of `k` one-site letters.
* `Decays.matrixUnit_split`: matrix units on distant groups of sites factorize in a state with decaying
  correlations.

**The result** is `localRules_of_localMeans`, for any local family of instruments. The error is multiplied by
the inverse of the smallest weight `κ ^ T` of the outcomes of the `T` steps near one digit.

**The measurement of Section 4.3.** The instrument belongs to the rounded Hamiltonian `𝒮.rounded x` of the
input, and the rotation `frame` belongs to the exact Hamiltonian `𝒮.ham.H x`.
* `PassFamily.digitMeasurement`: the measurement is a function of the digits of the Hamiltonian
  (`PassFamily.digitMeasurement_digits`).
* `PassFamily.localFamily`: the instruments of all inputs are a local family with the radius `readRadius`.
* `PassFamily.hasOperations_pattern`: the operations of the branches are those of the explicit pattern. The
  vector of a branch is `PassFamily.branchPsi`.
* `PassFamily.localRules`: the rules for this measurement, with explicit numbers.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

open BranchVector (asVector)
open LocalMeasurement

/-! ### Means that are local computations -/

/-- **The means in the vectors `ψ x` are local computations**, for operators on the spins in `X`. There is one
positive function `D`, such that for every family of operators `O` on `X` that is given by a word sum, `⟨O⟩ D`
is a local computation up to a small error. -/
def LocalMeans {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} (𝒳 : Bits L) (pos : W → Site L)
    (ψ : 𝒳.Cfg → Word W q → ℂ) (X : Finset W) (ρ₀ : ℕ) (A₀ Λ μ : ℝ) (ρ : ℕ) (A : ℝ) (m N : ℕ) (ε ε' : ℝ) :
    Prop :=
  ∃ D : 𝒳.Cfg → ℝ, (∀ x, 1 / 2 ≤ D x ∧ D x ≤ 4) ∧ ∀ {K₁ K₂ : ℝ}, 1 ≤ K₁ → 1 ≤ K₂ → ∀ {O : 𝒳.Cfg → Op W q},
    NearWords 𝒳 pos ρ₀ A₀ Λ μ K₁ K₂ 0 O → (∀ x, ‖O x‖ ≤ 1) → (∀ x, SupportedOn X (O x)) →
      ∃ (k : ℕ) (g : 𝒳.Cfg → ℂ), (k : ℝ) ≤ K₂ * m ∧ LocalSum 𝒳 ρ A (4 * K₁) k N g ∧
        ∀ x, ‖vecMean (ψ x) (O x) * (D x : ℂ) - g x‖ ≤ K₁ * ε + ε'

section Means
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} {𝒳 : Bits L} {pos : W → Site L}
  {ψ ψ' : 𝒳.Cfg → Word W q → ℂ} {X : Finset W} {ρ₀ ρ m m' N : ℕ} {A₀ Λ μ A ε₁ ε₂ ε ε' M : ℝ}

/-- The conclusion of `exists_branchMean`: `M` counts the words, and `C` counts the terms for one word. -/
theorem LocalMeans.of_count {C : ℕ} (hm : 4 * M * C ≤ m)
    (h : ∃ D : 𝒳.Cfg → ℝ, (∀ x, 1 / 2 ≤ D x ∧ D x ≤ 4) ∧ ∀ {K₁ K₂ : ℝ}, 1 ≤ K₁ → 1 ≤ K₂ →
      ∀ {O : 𝒳.Cfg → Op W q}, NearWords 𝒳 pos ρ₀ A₀ Λ μ K₁ K₂ 0 O → (∀ x, ‖O x‖ ≤ 1) →
      (∀ x, SupportedOn X (O x)) → ∃ (k : ℕ) (g : 𝒳.Cfg → ℂ), (k : ℝ) ≤ 4 * K₂ * M ∧
        LocalSum 𝒳 ρ A (4 * K₁) (k * C) N g ∧
          ∀ x, ‖vecMean (ψ x) (O x) * (D x : ℂ) - g x‖ ≤ 16 * K₁ * ε₁ + ε') :
    LocalMeans 𝒳 pos ψ X ρ₀ A₀ Λ μ ρ A m N (16 * ε₁) ε' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, fun {K₁ K₂} hK₁ hK₂ {O} hO hO1 hOX => ?_⟩
  obtain ⟨k, g, hk, hg, hg1⟩ := h hK₁ hK₂ hO hO1 hOX
  refine ⟨k * C, g, ?_, hg, fun x => (hg1 x).trans_eq (by ring)⟩
  push_cast
  calc (k : ℝ) * C ≤ 4 * K₂ * M * C := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg C)
    _ = K₂ * (4 * M * C) := by ring
    _ ≤ K₂ * m := mul_le_mul_of_nonneg_left hm (by linarith)

/-- The means do not depend on the normalization of the vectors. -/
theorem LocalMeans.of_smul (h : LocalMeans 𝒳 pos ψ' X ρ₀ A₀ Λ μ ρ A m N ε ε')
    (hψ : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ ψ x = c • ψ' x) : LocalMeans 𝒳 pos ψ X ρ₀ A₀ Λ μ ρ A m N ε ε' := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, fun {K₁ K₂} hK₁ hK₂ {O} hO hO1 hOX => ?_⟩
  obtain ⟨k, g, hk, hg, hg1⟩ := h hK₁ hK₂ hO hO1 hOX
  refine ⟨k, g, hk, hg, fun x => ?_⟩
  obtain ⟨c, hc, e⟩ := hψ x
  rw [e, vecMean_smul hc]
  exact hg1 x

theorem LocalMeans.mono (h : LocalMeans 𝒳 pos ψ X ρ₀ A₀ Λ μ ρ A m N ε ε') (hm : m ≤ m') (h₁ : ε ≤ ε₁)
    (h₂ : ε' ≤ ε₂) : LocalMeans 𝒳 pos ψ X ρ₀ A₀ Λ μ ρ A m' N ε₁ ε₂ := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, fun {K₁ K₂} hK₁ hK₂ {O} hO hO1 hOX => ?_⟩
  obtain ⟨k, g, hk, hg, hg1⟩ := h hK₁ hK₂ hO hO1 hOX
  refine ⟨k, g, hk.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by linarith)), hg, fun x => ?_⟩
  exact (hg1 x).trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by linarith)) h₂)

end Means

/-! ### Matrix units -/

section Units
variable {L : ℕ} [NeZero L]

/-- A matrix unit on two disjoint sets of sites is a product. -/
theorem matrixUnit_union {S T : Finset (Site L)} (h : Disjoint S T) (a b : Word (Site L) 2) :
    matrixUnit (S ∪ T) a b = matrixUnit S a b * matrixUnit T a b := by
  ext u v
  -- the only word in the middle that contributes
  set w : Word (Site L) 2 := fun y => if y ∈ S then b y else u y with hw
  have w₁ : ∀ {y}, y ∈ S → w y = b y := fun hy => if_pos hy
  have w₂ : ∀ {y}, y ∉ S → w y = u y := fun hy => if_neg hy
  have hST : ∀ {y}, y ∈ T → y ∉ S := fun hy hy' => disjoint_left.mp h hy' hy
  rw [Matrix.mul_apply, sum_eq_single w]
  · rw [matrixUnit_apply, matrixUnit_apply, matrixUnit_apply]
    have key : ((∀ y ∈ S ∪ T, u y = a y ∧ v y = b y) ∧ ∀ y ∉ S ∪ T, u y = v y) ↔
        ((∀ y ∈ S, u y = a y ∧ w y = b y) ∧ ∀ y ∉ S, u y = w y) ∧
          (∀ y ∈ T, w y = a y ∧ v y = b y) ∧ ∀ y ∉ T, w y = v y := by
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨fun y hy => ⟨(h₁ y (mem_union_left _ hy)).1, w₁ hy⟩, fun y hy => (w₂ hy).symm⟩,
          fun y hy => ?_, fun y hy => ?_⟩
        · exact ⟨(w₂ (hST hy)).trans (h₁ y (mem_union_right _ hy)).1, (h₁ y (mem_union_right _ hy)).2⟩
        · by_cases hS : y ∈ S
          · exact (w₁ hS).trans (h₁ y (mem_union_left _ hS)).2.symm
          · exact (w₂ hS).trans (h₂ y fun h' => (mem_union.mp h').elim hS hy)
      · rintro ⟨⟨h₁, -⟩, h₂, h₃⟩
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · by_cases hT : y ∈ T
          · exact ⟨(w₂ (hST hT)).symm.trans (h₂ y hT).1, (h₂ y hT).2⟩
          · have hS := (mem_union.mp hy).resolve_right hT
            exact ⟨(h₁ y hS).1, (h₃ y hT).symm.trans (w₁ hS)⟩
        · rw [mem_union, not_or] at hy
          exact (w₂ hy.1).symm.trans (h₃ y hy.2)
    rw [if_congr key rfl rfl, ite_and, ite_mul, one_mul, zero_mul]
  · intro w' _ hw'
    rw [matrixUnit_apply, if_neg, zero_mul]
    rintro ⟨h₁, h₂⟩
    refine hw' (funext fun y => ?_)
    by_cases hS : y ∈ S
    · rw [w₁ hS, (h₁ y hS).2]
    · rw [w₂ hS, h₂ y hS]
  · exact fun h => absurd (mem_univ _) h

/-- A matrix unit at one site as a letter. -/
def LocalRulesProof.unitLetter (𝒳 : Bits L) (ρ₀ : ℕ) {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (y : Site L)
    (a b : Word (Site L) 2) : Letter 𝒳 Spins.pos 2 ρ₀ A₀ where
  op _ := extendOp Function.Embedding.inl (matrixUnit {y} a b)
  patch := {y}
  diam x hx x' hx' := by
    rw [mem_singleton.mp hx, mem_singleton.mp hx', Site.dist_self]; exact Nat.zero_le _
  supp _ := (supportedOn_extendOp _ (supportedOn_matrixUnit {y} a b)).mono fun w hw => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    exact mem_spinsAt.mpr hx
  loc _ _ _ := rfl
  norm_le _ := (norm_extendOp _ _).le.trans (norm_matrixUnit_le _ _ _)
  digits _ := by
    rw [digitNorm_const]
    exact ((norm_extendOp _ _).le.trans (norm_matrixUnit_le _ _ _)).trans hA₀

/-- **A matrix unit** on at most `k` sites is a word of one-site letters. -/
theorem nearWords_matrixUnit {𝒳 : Bits L} {ρ₀ : ℕ} {A₀ Λ μ : ℝ} (hA₀ : 1 ≤ A₀) (hΛ : 1 ≤ Λ) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) {S : Finset (Site L)} {k : ℕ} (hS : #S ≤ k) (a b : Word (Site L) 2) :
    NearWords 𝒳 Spins.pos ρ₀ A₀ Λ μ (Λ ^ k) 1 0
      fun _ => (extendOp Function.Embedding.inl (matrixUnit S a b) : Op (Spins L) 2) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have key : Words 𝒳 Spins.pos ρ₀ A₀ Λ μ (Λ ^ #S) (μ ^ #S)
      fun _ => (extendOp Function.Embedding.inl (matrixUnit S a b) : Op (Spins L) 2) := by
    clear hS
    induction S using Finset.induction_on with
    | empty =>
      rw [card_empty, pow_zero, pow_zero]
      refine Words.one.congr fun _ => ?_
      rw [matrixUnit_empty, map_one]
    | insert y S hy ih =>
      have h₁ := (Words.letter (Λ := Λ) (μ := μ) (1 : ℂ)
        (LocalRulesProof.unitLetter 𝒳 ρ₀ hA₀ y a b)).mul hΛ0 hμ0 ih
      rw [card_insert_of_notMem hy, pow_succ', pow_succ']
      refine (h₁.mono (by rw [norm_one, one_mul]) le_rfl).congr fun _ => ?_
      rw [insert_eq, matrixUnit_union (disjoint_singleton_left.mpr hy), map_mul, one_smul]
      rfl
  exact key.near.mono (pow_le_pow_right₀ hΛ hS) (pow_le_one₀ hμ0 hμ1) le_rfl

/-- **Distant groups factorize** in a state with decaying correlations. -/
theorem Decays.matrixUnit_split {σ : Op (Site L) 2} {Λ₀ η : ℝ} (hσ : Decays σ Λ₀) (hΛ₀ : 0 < Λ₀) {k D : ℕ}
    (hη : Λ₀ * (k : ℝ) ^ 2 * Real.exp (-(D / (k * Λ₀))) ≤ η) {S T : Finset (Site L)} (hk : #S + #T ≤ k)
    (hd : ∀ x ∈ S, ∀ y ∈ T, D < k * Site.dist x y) (a b : Word (Site L) 2) :
    ‖trace (σ * matrixUnit (S ∪ T) a b) -
      trace (σ * matrixUnit S a b) * trace (σ * matrixUnit T a b)‖ ≤ η := by
  have hST : Disjoint S T := disjoint_left.mpr fun x hx hx' => by
    have h := hd x hx x hx'
    rw [Site.dist_self, mul_zero] at h
    exact absurd h (Nat.not_lt_zero _)
  have hl : ∀ x ∈ S, ∀ y ∈ T, D / k + 1 ≤ Site.dist x y := fun x hx y hy =>
    Nat.div_lt_of_lt_mul (hd x hx y hy)
  have h := hσ S T (matrixUnit S a b) (matrixUnit T a b) (D / k + 1) (supportedOn_matrixUnit _ _ _)
    (supportedOn_matrixUnit _ _ _) (norm_matrixUnit_le _ _ _) (norm_matrixUnit_le _ _ _) hl
  rw [matrixUnit_union hST]
  refine h.trans (le_trans ?_ hη)
  have hS : (#S : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have hT : (#T : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have he : Real.exp (-(((D / k + 1 : ℕ) : ℝ) / Λ₀)) ≤ Real.exp (-(D / (k * Λ₀))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hΛ₀.le
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.cast_zero, div_zero]; exact Nat.cast_nonneg _
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hk0)]
      exact_mod_cast (Nat.lt_div_mul_add (a := D) hk0).le.trans_eq (by ring)
  calc Λ₀ * #S * #T * Real.exp (-(((D / k + 1 : ℕ) : ℝ) / Λ₀))
      ≤ Λ₀ * k * k * Real.exp (-(D / (k * Λ₀))) := by gcongr
    _ = _ := by ring

end Units

/-! ### Local families of instruments -/

/-- The sites within distance `R` of `y`. -/
def nearSites {L : ℕ} [NeZero L] (y : Site L) (R : ℕ) : Finset (Site L) := {x | Site.dist x y ≤ R}

theorem mem_nearSites {L : ℕ} [NeZero L] {x y : Site L} {R : ℕ} : x ∈ nearSites y R ↔ Site.dist x y ≤ R :=
  mem_filter_univ x

/-- The registers within distance `R` of the site `y`, as spins of the branch vectors. -/
def nearRegs {L : ℕ} [NeZero L] (y : Site L) (R : ℕ) : Finset (Spins L) :=
  ({w : Reg L | Site.dist w.1 y ≤ R} : Finset (Reg L)).map Function.Embedding.inr

section Family
variable {L n kd : ℕ} [NeZero L] [NeZero n] {𝒳 : Bits L} {pos : Wires L n kd → Site L} {κ : ℝ} {r : ℕ}

/-- **The instrument and the label are local functions of the input.** The steps near a digit `i`, and the
letters of the digits near `i`, depend only on the input bits within distance `R₀` of `i`. The low digits do
not matter at all. The near steps act within distance `R₀` of `i`. -/
structure LocalFamily (I : 𝒳.Cfg → Instrument (Wires L n kd) 2 pos (flags L n kd) κ r)
    (z : 𝒳.Cfg → flags L n kd → Fin 2) (R₀ : ℕ) : Prop where
  near : ∀ (i : flags L n kd) x x', 𝒳.AgreeOn (nearSites (pos i) R₀) x x' →
    nearPart pos r {pos i} (I x).rounds = nearPart pos r {pos i} (I x').rounds
  label : ∀ (i f : flags L n kd) x x', 𝒳.AgreeOn (nearSites (pos i) R₀) x x' →
    Site.dist (pos f) (pos i) ≤ R₀ → z x f = z x' f
  low : ∀ x x', x.1 = x'.1 → I x = I x' ∧ z x = z x'
  radius : ∀ x, ((I x).rounds.length + 1) * r ≤ R₀

variable {I : 𝒳.Cfg → Instrument (Wires L n kd) 2 pos (flags L n kd) κ r}
  {z : 𝒳.Cfg → flags L n kd → Fin 2} {R₀ : ℕ}

/-- The near steps read and write only digits near `i`. -/
theorem LocalFamily.digit_near (h : LocalFamily I z R₀) {x : 𝒳.Cfg} {i : flags L n kd} {f : Step n × Fin kd}
    (hf : Sum.inr f ∈ stepRegion (nearPart pos r {pos i} (I x).rounds)) :
    Site.dist (pos (Sum.inr f)) (pos i) ≤ R₀ := by
  obtain ⟨p, hp, hw⟩ := mem_stepRegion.mp hf
  obtain ⟨y, hy, hd⟩ := (I x).goodRounds.near_region p hp _ hw
  rw [mem_singleton.mp hy] at hd
  exact hd.trans (h.radius x)

theorem LocalFamily.digitOp_congr (h : LocalFamily I z R₀) {x x' : 𝒳.Cfg} {i : flags L n kd}
    (hx : 𝒳.AgreeOn (nearSites (pos i) R₀) x x') (a : Fin 2) :
    digitOp (I x) i (z x) a = digitOp (I x') i (z x') a :=
  LocalExpectations.digitOp_congr (h.near i x x' hx) (fun _ hf => h.label i _ x x' hx (h.digit_near hf)) a

theorem LocalFamily.supportedOn (h : LocalFamily I z R₀) (hpos : ∀ w, pos (Sum.inl w) = w.1)
    (i : flags L n kd) (a : Fin 2) (x : 𝒳.Cfg) :
    SupportedOn ({w : Reg L | Site.dist w.1 (pos i) ≤ R₀} : Finset (Reg L)) (digitOp (I x) i (z x) a) :=
  (LocalExpectations.supportedOn_digitOp (I x) i (z x) a).mono fun w hw =>
    (mem_filter_univ w).mpr ((dist_nearRegisters hpos hw).trans (h.radius x))

omit [NeZero n] in
/-- Operators on the registers near `y` that depend only on the table bits near `y` are a letter. -/
theorem LocalRulesProof.nearWords_of_local {y : Site L} {R₀ ρ₀ : ℕ} {A₀ Λ μ : ℝ} (hρ₀ : 2 * R₀ ≤ ρ₀)
    (hA₀ : 1 ≤ A₀) (hμ1 : μ ≤ 1) {f : 𝒳.Cfg → Op (Reg L) 2}
    (hs : ∀ x, SupportedOn ({w : Reg L | Site.dist w.1 y ≤ R₀} : Finset (Reg L)) (f x))
    (hf : ∀ x x', 𝒳.AgreeOn (nearSites y R₀) x x' → f x = f x') (hlow : ∀ x x', x.1 = x'.1 → f x = f x')
    (hn : ∀ x, ‖f x‖ ≤ 1) : NearWords 𝒳 Spins.pos ρ₀ A₀ Λ μ Λ 1 0
      fun x => (extendOp Function.Embedding.inr (f x) : Op (Spins L) 2) := by
  let l : Letter 𝒳 Spins.pos 2 ρ₀ A₀ :=
    { op := fun x => extendOp Function.Embedding.inr (f x)
      patch := nearSites y R₀
      diam := fun x hx x' hx' => by
        have h₁ := mem_nearSites.mp hx
        have h₂ := mem_nearSites.mp hx'
        have h₃ := Site.dist_triangle x y x'
        rw [Site.dist_comm y x'] at h₃
        omega
      supp := fun x => (supportedOn_extendOp _ (hs x)).mono fun w hw => by
        obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
        exact mem_spinsAt.mpr (mem_nearSites.mpr ((mem_filter_univ w').mp hw'))
      loc := fun x x' h => by rw [hf x x' h]
      norm_le := fun x => (norm_extendOp _ _).le.trans (hn x)
      digits := fun u => by
        have e : (fun y' => (extendOp Function.Embedding.inr (f (u, y')) : Op (Spins L) 2)) =
            fun _ => extendOp Function.Embedding.inr (f (u, fun _ => false)) :=
          funext fun y' => by rw [hlow (u, y') (u, fun _ => false) rfl]
        rw [e, digitNorm_const]
        exact ((norm_extendOp _ _).le.trans (hn _)).trans hA₀ }
  have h := (Words.letter (Λ := Λ) (μ := μ) (1 : ℂ) l).near
  rw [norm_one, one_mul] at h
  simp only [one_smul] at h
  exact h.mono le_rfl hμ1 le_rfl

/-- **The operator of one digit is a letter** on a ball around this digit. -/
theorem LocalFamily.nearWords_digitOp (h : LocalFamily I z R₀) (hpos : ∀ w, pos (Sum.inl w) = w.1) {ρ₀ : ℕ}
    {A₀ Λ μ : ℝ} (hρ₀ : 2 * R₀ ≤ ρ₀) (hA₀ : 1 ≤ A₀) (hμ1 : μ ≤ 1) (i : flags L n kd) (a : Fin 2) :
    NearWords 𝒳 Spins.pos ρ₀ A₀ Λ μ Λ 1 0
      fun x => (extendOp Function.Embedding.inr (digitOp (I x) i (z x) a) : Op (Spins L) 2) :=
  LocalRulesProof.nearWords_of_local hρ₀ hA₀ hμ1 (fun x => h.supportedOn hpos i a x)
    (fun _ _ hx => h.digitOp_congr hx a)
    (fun x x' hx => by rw [(h.low x x' hx).1, (h.low x x' hx).2]) fun x => norm_digitOp_le (I x) i (z x) a

/-- The same for the sum over the two letters. -/
theorem LocalFamily.nearWords_digitOp_add (h : LocalFamily I z R₀) (hpos : ∀ w, pos (Sum.inl w) = w.1)
    {ρ₀ : ℕ} {A₀ Λ μ : ℝ} (hρ₀ : 2 * R₀ ≤ ρ₀) (hA₀ : 1 ≤ A₀) (hμ1 : μ ≤ 1) (i : flags L n kd) :
    NearWords 𝒳 Spins.pos ρ₀ A₀ Λ μ Λ 1 0 fun x =>
      (extendOp Function.Embedding.inr (digitOp (I x) i (z x) 0 + digitOp (I x) i (z x) 1) :
        Op (Spins L) 2) :=
  LocalRulesProof.nearWords_of_local hρ₀ hA₀ hμ1
    (fun x => (h.supportedOn hpos i 0 x).add (h.supportedOn hpos i 1 x))
    (fun _ _ hx => by rw [h.digitOp_congr hx 0, h.digitOp_congr hx 1])
    (fun x x' hx => by rw [(h.low x x' hx).1, (h.low x x' hx).2]) fun x => norm_digitOp_add_le (I x) i (z x)

theorem LocalFamily.supportedOn_digitOp (h : LocalFamily I z R₀) (hpos : ∀ w, pos (Sum.inl w) = w.1)
    (i : flags L n kd) (a : Fin 2) (x : 𝒳.Cfg) : SupportedOn (nearRegs (pos i) R₀)
      (extendOp Function.Embedding.inr (digitOp (I x) i (z x) a) : Op (Spins L) 2) :=
  supportedOn_extendOp _ (h.supportedOn hpos i a x)

end Family

/-! ### The rules from local means -/

/-- **The rules for the programs**, for a local family of instruments. `Ni i x` are the operations of the
branch without the steps near the digit `i`, and `Nq x` are those of the whole branch. -/
theorem localRules_of_localMeans {L R n kd k : ℕ} [NeZero L] [NeZero n] {b : ℝ} {p : ℕ}
    {𝒮 : InputShape L R b p} {G : Scales L R} {pos : Wires L n kd → Site L}
    (hpos : ∀ w, pos (Sum.inl w) = w.1) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {r : ℕ}
    (e : flags L n kd ≃ Fin 𝒮.d)
    {I : 𝒮.bits.Cfg → Instrument (Wires L n kd) 2 pos (flags L n kd) κ r} {R₀ : ℕ}
    (hI : LocalFamily I (fun x => 𝒮.label x ∘ e) R₀)
    (hcopy : ∀ x, ∀ p ∈ (I x).rounds.flatten, ∀ y, wireCopy L n kd y ∉ p.blank)
    (ℳ : HamDigits L R (width b p) → Measurement (Word (Site L) 2) (Fin 𝒮.d) (Fin 2))
    (hℳ : ∀ x ∈ 𝒮.valid, ℳ (𝒮.digits x) =
      (instrumentMeasurement G (𝒮.ham.H x) (I x) (wireCopy L n kd) (hcopy x)).relabel e)
    {T : ℕ} (hT : ∀ x ∈ 𝒮.valid, ∀ i : flags L n kd, (nearPart pos r {pos i} (I x).rounds).length ≤ T)
    {Ni : flags L n kd → 𝒮.bits.Cfg → Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ}
    (hNi : ∀ i : flags L n kd, ∀ x ∈ 𝒮.valid, HasOperations (I x) {pos i} (𝒮.label x ∘ e) (Ni i x))
    {Nq : 𝒮.bits.Cfg → Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ}
    (hNq : ∀ x ∈ 𝒮.valid, HasOperations (I x) ∅ (𝒮.label x ∘ e) (Nq x))
    {ρ₀ ρ m N : ℕ} {A₀ A Λ μ ε ε' : ℝ} (hρ₀ : 2 * R₀ ≤ ρ₀) (hA₀ : 1 ≤ A₀) (hA : 1 ≤ A) (hΛ : 1 ≤ Λ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hε : 0 ≤ ε)
    (hupd : ∀ i : flags L n kd, LocalMeans 𝒮.bits Spins.pos
      (fun x => asVector (branchMatrix G (𝒮.ham.H x) (Ni i x))) (nearRegs (pos i) R₀)
      ρ₀ A₀ Λ μ ρ A m N ε ε')
    {D : ℕ} (hqry : ∀ S : Finset (Site L), #S ≤ k → DiamLE S D → LocalMeans 𝒮.bits Spins.pos
      (fun x => asVector (branchMatrix G (𝒮.ham.H x) (Nq x))) (S.map Function.Embedding.inl)
      ρ₀ A₀ Λ μ ρ A m N ε ε')
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hdec : ∀ x ∈ 𝒮.valid, Decays ((ℳ (𝒮.digits x)).branch
      (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _)) (𝒮.label x)) Λ₀)
    {η : ℝ} (hη1 : η ≤ 1) (hsmall : 8 * (Λ ^ (k + 1) * ε + ε') ≤ η * κ ^ T)
    (hfar : Λ₀ * (k : ℝ) ^ 2 * Real.exp (-(D / (k * Λ₀))) ≤ η) :
    LocalRules 𝒮.bits 𝒮.valid 𝒮.d k D ρ m N A (8 * Λ ^ (k + 1) / κ ^ T) η
      (fun f x => heatBath ((ℳ (𝒮.digits x)).law
        (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _))) f (𝒮.label x) 1)
      (fun x O => trace ((ℳ (𝒮.digits x)).branch
        (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _)) (𝒮.label x) * O)) := by
  have hκT : 0 < κ ^ T := pow_pos hκ0 T
  have hκT1 : κ ^ T ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have hη0 : 0 ≤ η := le_trans (by positivity) hfar
  set K := Λ ^ (k + 1) with hK
  have hK0 : 0 ≤ K := pow_nonneg (zero_le_one.trans hΛ) _
  have hK1 : Λ ≤ K := le_self_pow₀ hΛ (Nat.succ_ne_zero k)
  have hK2 : Λ ^ k ≤ K := pow_le_pow_right₀ hΛ (Nat.le_succ k)
  -- the errors and the coefficients
  have herr : ∀ {K₁ : ℝ}, K₁ ≤ K → 8 * (K₁ * ε + ε') ≤ η * κ ^ T := fun h =>
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right h hε) ε') (by norm_num)).trans
      hsmall
  have hsum : ∀ {K₁ t : ℝ} {k₁ : ℕ} {g : 𝒮.bits.Cfg → ℂ}, (k₁ : ℝ) ≤ 1 * m →
      LocalSum 𝒮.bits ρ A (4 * K₁) k₁ N g → K₁ ≤ K → 0 ≤ t → t ≤ 2 / κ ^ T →
        LocalSum 𝒮.bits ρ A (8 * K / κ ^ T) m N fun x => (t : ℂ) * g x := by
    intro K₁ t k₁ g hk₁ hg hK₁ ht ht1
    refine (hg.smul ht).mono hA (by rw [one_mul] at hk₁; exact_mod_cast hk₁) ?_ (by positivity)
    calc t * (4 * K₁) ≤ t * (4 * K) := mul_le_mul_of_nonneg_left (by linarith) ht
      _ ≤ 2 / κ ^ T * (4 * K) := mul_le_mul_of_nonneg_right ht1 (by positivity)
      _ = 8 * K / κ ^ T := by ring
  refine ⟨fun f => ?_, fun S hS hSD a b => ?_, fun S T' hk hd a b x hx =>
    (hdec x hx).matrixUnit_split hΛ₀ hfar hk hd a b⟩
  · -- the updates
    obtain ⟨D', hD', h⟩ := hupd (e.symm f)
    obtain ⟨k₁, g, hk₁, hg, hg1⟩ := h hΛ le_rfl (hI.nearWords_digitOp hpos hρ₀ hA₀ hμ1 (e.symm f) 1)
      (fun x => (norm_extendOp _ _).le.trans (norm_digitOp_le _ _ _ _))
      fun x => hI.supportedOn_digitOp hpos (e.symm f) 1 x
    obtain ⟨k₂, g', hk₂, hg', hg1'⟩ := h hΛ le_rfl (hI.nearWords_digitOp_add hpos hρ₀ hA₀ hμ1 (e.symm f))
      (fun x => (norm_extendOp _ _).le.trans (norm_digitOp_add_le _ _ _))
      fun x => by
        rw [map_add]
        exact (hI.supportedOn_digitOp hpos (e.symm f) 0 x).add (hI.supportedOn_digitOp hpos (e.symm f) 1 x)
    have ht : (0 : ℝ) ≤ 2 / κ ^ T := by positivity
    refine ⟨_, _, hsum hk₁ hg hK1 ht le_rfl, hsum hk₂ hg' hK1 ht le_rfl, fun x hx => ?_⟩
    have hN := hNi (e.symm f) x hx
    have h₁ := quotient_of_unnormalized (hD' x).1 hκT
      (by rw [hN.mean_digitOp_add G (𝒮.ham.H x), Complex.ofReal_re])
      ((pow_le_pow_of_le_one hκ0.le hκ1 (hT x hx (e.symm f))).trans
        (hN.le_mean_digitOp_add G (𝒮.ham.H x) hκ0 (hcopy x)))
      (hN.norm_mean_digitOp_le G (𝒮.ham.H x) 1) (hg1 x) (hg1' x)
      ((herr hK1).trans (mul_le_of_le_one_left hκT.le hη1))
    refine ⟨h₁.1, ?_⟩
    have h₂ := hN.heatBath_relabel_eq G (𝒮.ham.H x) e (hcopy x) 1
    rw [← hℳ x hx] at h₂
    rw [← h₂] at h₁
    have h₃ := (Complex.abs_re_le_norm _).trans (h₁.2.trans ((div_le_iff₀ hκT).mpr (herr hK1)))
    rwa [Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re] at h₃
  · -- the queries
    obtain ⟨D', hD', h⟩ := hqry S hS hSD
    have hΛk : 1 ≤ Λ ^ k := one_le_pow₀ hΛ
    obtain ⟨k₁, g, hk₁, hg, hg1⟩ := h hΛk le_rfl (nearWords_matrixUnit hA₀ hΛ hμ0 hμ1 hS a b)
      (fun x => (norm_extendOp _ _).le.trans (norm_matrixUnit_le _ _ _))
      fun x => supportedOn_extendOp _ (supportedOn_matrixUnit S a b)
    obtain ⟨k₂, g', hk₂, hg', hg1'⟩ := h hΛk le_rfl (O := fun _ => 1) (Words.one.near.mono hΛk le_rfl le_rfl)
      (fun x => norm_one.le) fun x => SupportedOn.one _
    have ht : (2 / 1 : ℝ) ≤ 2 / κ ^ T := div_le_div_of_nonneg_left (by norm_num) hκT hκT1
    refine ⟨_, _, hsum hk₁ hg hK2 (by norm_num) ht, hsum hk₂ hg' hK2 (by norm_num) ht, fun x hx => ?_⟩
    have hN := hNq x hx
    have hmean : ∀ O : Op (Site L) 2, trace ((ℳ (𝒮.digits x)).branch
        (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _)) (𝒮.label x) * O) =
          vecMean (asVector (branchMatrix G (𝒮.ham.H x) (Nq x))) (extendOp Function.Embedding.inl O) := by
      intro O
      rw [hℳ x hx]
      exact hN.trace_branch_relabel G (𝒮.ham.H x) e (hcopy x) O
    -- the state of the branch has trace one
    have htr : trace ((ℳ (𝒮.digits x)).branch (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _))
        (𝒮.label x)) = 1 := by
      rw [hℳ x hx]
      exact Measurement.trace_branch _ _ ((pow_pos hκ0 _).trans_le
        (pow_le_law G (𝒮.ham.H x) (I x) (wireCopy L n kd) (hcopy x) hκ0.le (𝒮.label x ∘ e)))
    have h1 : vecMean (asVector (branchMatrix G (𝒮.ham.H x) (Nq x))) (1 : Op (Spins L) 2) = 1 := by
      have h₂ := hmean 1
      rw [Matrix.mul_one, htr, map_one] at h₂
      exact h₂.symm
    have h₁ := quotient_of_unnormalized (hD' x).1 one_pos (by rw [h1, Complex.one_re, Complex.ofReal_one])
      (by rw [h1, Complex.one_re]) (by
        rw [h1, Complex.one_re, ← hmean]
        exact (GibbsEntropy.norm_trace_mul_le (Measurement.branch_posSemidef _ _ _) htr _).trans
          (norm_matrixUnit_le S a b)) (hg1 x) (hg1' x)
      ((herr hK2).trans (mul_le_one₀ hη1 hκT.le hκT1))
    refine ⟨h₁.1, ?_⟩
    have h₂ := h₁.2
    rw [h1, div_one (vecMean _ _), ← hmean] at h₂
    exact (h₂.trans_eq (div_one _)).trans ((herr hK2).trans (mul_le_of_le_one_right hη0 hκT1))

/-! ### The measurement of Section 4.3 for all inputs -/

/-- The radius around a digit within which the input determines the steps near this digit. -/
def readRadius (ρ D₁ D₂ Nc r₀ : ℕ) : ℕ :=
  ρ + (stepReach D₁ D₂ + 3) * r₀ + (4 * Nc + 1) * stepRadius D₁ D₂ r₀

/-- A bound for the number of steps near one digit. -/
def nearCount (D₁ D₂ Nc r₀ kd : ℕ) : ℕ :=
  4 * Nc * ((5 * kd + 3) * (2 * (4 * Nc * stepRadius D₁ D₂ r₀) + 1) ^ 2)

namespace InputShape
variable {L R n kd : ℕ} [NeZero L] [NeZero n] {b : ℝ} {p : ℕ} (𝒮 : InputShape L R b p)

/-- The digits of all steps in a branch without the steps in `Y`: the letters of the label, and zeros at the
steps in `Y`. -/
def branchDigits (e : flags L n kd ≃ Fin 𝒮.d) (Y : Finset (Step n)) (x : 𝒮.bits.Cfg) :
    Step n → Fin kd → Fin 2 := fun p a =>
  if p ∈ Y then 0 else 𝒮.label x (e ⟨Sum.inr (p, a), mem_flags (p, a)⟩)

variable {𝒮}

/-- The digits of a step depend only on the bits at its position. -/
theorem branchDigits_congr {e : flags L n kd ≃ Fin 𝒮.d} {x₀ : Vtx n → Site L}
    (he : ∀ f, 𝒮.posLabel (e f) = digitPos x₀ kd f) (Y : Finset (Step n)) {x x' : 𝒮.bits.Cfg} {s : Step n}
    (h : ∀ i, 𝒮.bits.posI i = x₀ s.loc → x.1 i = x'.1 i) :
    𝒮.branchDigits e Y x s = 𝒮.branchDigits e Y x' s := by
  funext a
  rw [branchDigits, branchDigits]
  split_ifs
  · rfl
  · -- only the table bits of the input matter
    exact label_congr (x := (x.1, fun _ => false)) (x' := (x'.1, fun _ => false)) (S := {x₀ s.loc})
      ⟨fun i hi => h i (mem_singleton.mp hi), fun _ _ => rfl⟩ (mem_singleton.mpr (he _))

end InputShape

namespace Design

variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] [NeZero n] {Γ : MeshRegions L n} {M₁ M₂ : ℕ}
  {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ k Nc N₁ N₂ : ℕ} {t : ℝ}
  (d : Design q Γ p₁ p₂ D₁ D₂ k Nc N₁ N₂ t) {κ : ℝ} (hκ : d.Lower κ) {r₀ : ℕ}

theorem nearPart_eq {pos : Wires L n k → Site L} {r : ℕ} (X₀ : Finset (Site L)) (T : ℕ) :
    nearPart pos r X₀ ((List.range T).reverse.map fun t => (d.round t).map (d.flagStep hκ)) =
      ((d.order T).filter fun p => NearStep pos X₀ ((d.time p + 1) * r) (d.flagStep hκ p)).map
        (d.flagStep hκ) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have e : (List.range (T + 1)).reverse = T :: (List.range T).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [e, List.map_cons, nearPart, ih, StepChoices.order_succ, List.filter_append, List.map_append,
      List.length_map, List.length_reverse, List.length_range, List.filter_map]
    congr 2
    refine List.filter_congr fun p hp => ?_
    rw [d.mem_round.mp hp]
    rfl

/-- The near steps of the instrument. Which steps are near depends only on the geometry and on the choices. -/
theorem nearPart_rounds (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    (X₀ : Finset (Site L)) :
    nearPart (digitPos Γ.x₀ k) (stepRadius D₁ D₂ r₀) X₀ (d.instrument hκ hsq).rounds =
      ((d.order (4 * Nc)).filter fun p => p ∈ d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀).map
        (d.flagStep hκ) := by
  refine (d.nearPart_eq hκ X₀ (4 * Nc)).trans (congrArg _ ?_)
  refine List.filter_congr fun p _ => ?_
  rw [decide_eq_decide, d.mem_nearSteps]
  rfl

theorem length_rounds (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) :
    (d.instrument hκ hsq).rounds.length = 4 * Nc := by
  change ((List.range (4 * Nc)).reverse.map _).length = _
  rw [List.length_map, List.length_reverse, List.length_range]

theorem copy_notMem_blank (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) :
    ∀ s ∈ (d.instrument hκ hsq).rounds.flatten, ∀ x, wireCopy L n k x ∉ s.blank := by
  intro s hs x hx
  obtain ⟨l, hl, hs⟩ := List.mem_flatten.mp hs
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
  have a₁ := inl_mem_stepSupport.mp hx
  rcases p with v | v | v | e
  · exact notMem_empty _ a₁
  · exact (mem_both_reg.mp a₁).2 rfl
  · exact notMem_empty _ a₁
  · exact notMem_empty _ a₁

/-- A near step stands near one of the sites. -/
theorem dist_of_mem_nearSteps (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀)
    {X₀ : Finset (Site L)} {p : Step n} (hp : p ∈ d.nearSteps Γ (stepRadius D₁ D₂ r₀) X₀) :
    ∃ y ∈ X₀, Site.dist (Γ.x₀ p.loc) y ≤ (4 * Nc + 1) * stepRadius D₁ D₂ r₀ := by
  obtain ⟨w, hw, y, hy, hd⟩ := (d.mem_nearSteps Γ).mp hp
  refine ⟨y, hy, ?_⟩
  have h₁ := d.diam_region hsq (w := Sum.inr (p, ⟨0, d.k_pos⟩))
    (inr_mem_stepSupport.mpr (d.self_mem_reads p)) hw
  have h₂ := Site.dist_triangle (Γ.x₀ p.loc) (digitPos Γ.x₀ k w) y
  have h₃ : (d.time p + 1) * stepRadius D₁ D₂ r₀ ≤ 4 * Nc * stepRadius D₁ D₂ r₀ :=
    Nat.mul_le_mul_right _ (d.time_lt p)
  change Site.dist (Γ.x₀ p.loc) _ ≤ _ at h₁
  rw [Nat.succ_mul]
  omega

include d in
/-- The free sites of near disks are near each other. -/
theorem dist_x₀ (hsq : ∀ x y, Site.dist x y ≤ (supDist (Γ.sq x) (Γ.sq y) + 1) * r₀) {u v : Vtx n} {m : ℕ}
    (h : supDist u v ≤ m) : Site.dist (Γ.x₀ u) (Γ.x₀ v) ≤ (m + 3) * r₀ := by
  refine (hsq _ _).trans (Nat.mul_le_mul_right r₀ ?_)
  have h₁ := dist_of_around (d.square_x₀ u)
  have h₂ := dist_of_around (d.square_x₀ v)
  have h₃ := SeparatedSigns.supDist_triangle (Γ.sq (Γ.x₀ u)) u (Γ.sq (Γ.x₀ v))
  have h₄ := SeparatedSigns.supDist_triangle u v (Γ.sq (Γ.x₀ v))
  rw [SeparatedSigns.supDist_comm v (Γ.sq (Γ.x₀ v))] at h₄
  omega

end Design

namespace PassFamily
variable {L R n kd k : ℕ} [NeZero L] [NeZero n] {b : ℝ} {p : ℕ} (𝒮 : InputShape L R b p) {sq : Site L → Vtx n}
  {δ₁ Λ₁ δ₂ Λ₂ η₀ : ℝ} {c₁ c₂ ρ₁ : ℕ} {B : ℝ} {N₁ N₂ : ℕ}
  (F : PassFamily 2 R (inputBound R b) sq δ₁ Λ₁ δ₂ Λ₂ η₀ c₁ c₂ ρ₁ B N₁ N₂)
  {M₁ M₂ : ℕ} {p₁ : Fin M₁ → ℝ} {p₂ : Fin M₂ → ℝ} {D₁ D₂ Nc : ℕ}
  (ch : StepChoices 2 n p₁ p₂ D₁ D₂ kd Nc N₁ N₂) (hδ₁ : δ₁ ≤ ch.lam₁ ^ 4) (hδ₂ : δ₂ ≤ ch.lam₂ ^ 4)
  (hB : 1 ≤ B) (H₀ : Interaction L 2 R (inputBound R b)) {κ : ℝ}
  (hκ : ∀ H, (F.design ch hδ₁ hδ₂ hB H₀ H).Lower κ) {r₀ : ℕ}
  (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r₀)

/-- The instrument for the Hamiltonian `H`. All these instruments have the same registers. -/
def instrumentOf (H : Interaction L 2 R (inputBound R b)) :
    Instrument (Wires L n kd) 2 (digitPos (F.P H₀).D.x₀ kd) (flags L n kd) κ (stepRadius D₁ D₂ r₀) :=
  (F.design ch hδ₁ hδ₂ hB H₀ H).instrument (hκ H) hsq

theorem copy_notMem_blank (H : Interaction L 2 R (inputBound R b)) :
    ∀ p ∈ (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H).rounds.flatten, ∀ y, wireCopy L n kd y ∉ p.blank :=
  (F.design ch hδ₁ hδ₂ hB H₀ H).copy_notMem_blank (hκ H) hsq

/-- **The measurement for given digits `h` of the Hamiltonian.** The instrument belongs to the rounded
Hamiltonian, and the rotation of the input belongs to the exact one. The digits of the steps are numbered by
`e`. -/
def digitMeasurement (G : Scales L R) (e : flags L n kd ≃ Fin 𝒮.d) (h : HamDigits L R (width b p)) :
    Measurement (Word (Site L) 2) (Fin 𝒮.d) (Fin 2) :=
  (instrumentMeasurement G (digitHam b p 𝒮.p₀ p h)
    (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq (digitHam b p 𝒮.p₀ 𝒮.p₀ h)) (wireCopy L n kd)
    (F.copy_notMem_blank ch hδ₁ hδ₂ hB H₀ hκ hsq _)).relabel e

/-- The measurement for the input `x` is the one of the exact and of the rounded Hamiltonian in this input. -/
theorem digitMeasurement_digits (G : Scales L R) (e : flags L n kd ≃ Fin 𝒮.d) (x : 𝒮.bits.Cfg) :
    F.digitMeasurement 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq G e (𝒮.digits x) = (instrumentMeasurement G (𝒮.ham.H x)
      (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq (𝒮.rounded x)) (wireCopy L n kd)
      (F.copy_notMem_blank ch hδ₁ hδ₂ hB H₀ hκ hsq _)).relabel e := rfl

include hδ₁ hδ₂ hB hsq in
/-- The regions that determine the steps near a site `y` lie near `y`. -/
theorem near_subset {y : Site L} {p : Step n}
    (hp : p ∈ ch.nearSteps (geometryOf (F.P H₀)) (stepRadius D₁ D₂ r₀) {y}) :
    (∀ v, supDist v p.loc ≤ stepReach D₁ D₂ → F.near₁ v ⊆ nearSites y (readRadius ρ₁ D₁ D₂ Nc r₀)) ∧
      ∀ e : Edg n, supDist e.1 p.loc ≤ stepReach D₁ D₂ →
        F.near₂ e ⊆ nearSites y (readRadius ρ₁ D₁ D₂ Nc r₀) := by
  set d := F.design ch hδ₁ hδ₂ hB H₀ H₀ with hd
  obtain ⟨y', hy', h₁⟩ := d.dist_of_mem_nearSteps hsq hp
  rw [mem_singleton.mp hy'] at h₁
  -- a set of small diameter that contains the free site of a near disk
  have key : ∀ {A : Finset (Site L)} {v : Vtx n}, DiamLE A ρ₁ → (F.P H₀).D.x₀ v ∈ A →
      supDist v p.loc ≤ stepReach D₁ D₂ → A ⊆ nearSites y (readRadius ρ₁ D₁ D₂ Nc r₀) := by
    intro A v hA hv hvp s hs
    have h₂ := hA s hs _ hv
    have h₃ := d.dist_x₀ hsq hvp
    have h₄ := Site.dist_triangle s ((F.P H₀).D.x₀ v) y
    have h₅ := Site.dist_triangle ((F.P H₀).D.x₀ v) ((F.P H₀).D.x₀ p.loc) y
    change Site.dist ((F.P H₀).D.x₀ v) ((F.P H₀).D.x₀ p.loc) ≤ _ at h₃
    change Site.dist ((F.P H₀).D.x₀ p.loc) y ≤ _ at h₁
    rw [mem_nearSites, readRadius]
    omega
  have hx₀ : ∀ v, (F.P H₀).D.x₀ v ∈ F.near₁ v := fun v =>
    F.subset_near₁ H₀ v (mem_union_right _ (mem_sdiff.mp ((F.P H₀).D.x₀_mem v)).1)
  exact ⟨fun v hv => key (F.diam_near₁ v) (hx₀ v) hv,
    fun e he => key (F.diam_near₂ e) ((F.near₁_subset e).1 (hx₀ e.1)) he⟩

/-- The near steps, as a list of steps that does not depend on the Hamiltonian. -/
theorem nearPart_instrumentOf (H : Interaction L 2 R (inputBound R b)) (X₀ : Finset (Site L)) :
    nearPart (digitPos (F.P H₀).D.x₀ kd) (stepRadius D₁ D₂ r₀) X₀
        (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H).rounds =
      ((ch.order (4 * Nc)).filter fun p =>
        p ∈ ch.nearSteps (geometryOf (F.P H₀)) (stepRadius D₁ D₂ r₀) X₀).map
          ((F.design ch hδ₁ hδ₂ hB H₀ H).flagStep (hκ H)) :=
  (F.design ch hδ₁ hδ₂ hB H₀ H).nearPart_rounds (hκ H) hsq X₀

/-- **The near steps depend only on the Hamiltonian near `y`.** -/
theorem nearPart_congr {H H' : Interaction L 2 R (inputBound R b)} {y : Site L}
    (h : ∀ Z ⊆ nearSites y (readRadius ρ₁ D₁ D₂ Nc r₀), H.term Z = H'.term Z) :
    nearPart (digitPos (F.P H₀).D.x₀ kd) (stepRadius D₁ D₂ r₀) {y}
        (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H).rounds =
      nearPart (digitPos (F.P H₀).D.x₀ kd) (stepRadius D₁ D₂ r₀) {y}
        (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H').rounds := by
  rw [nearPart_instrumentOf, nearPart_instrumentOf]
  refine List.map_congr_left fun p hp => ?_
  have hp' : p ∈ ch.nearSteps (geometryOf (F.P H₀)) (stepRadius D₁ D₂ r₀) {y} := by
    simpa using (List.mem_filter.mp hp).2
  obtain ⟨h₁, h₂⟩ := F.near_subset ch hδ₁ hδ₂ hB H₀ hsq hp'
  exact F.flagStep_congr ch hδ₁ hδ₂ hB (hκ H) (hκ H') p
    ⟨fun v hv Z hZ => h Z (hZ.trans (h₁ v hv)), fun e he Z hZ => h Z (hZ.trans (h₂ e he))⟩

/-- **The instruments of all inputs are a local family.** -/
theorem localFamily (e : flags L n kd ≃ Fin 𝒮.d) (he : ∀ f, 𝒮.posLabel (e f) = digitPos (F.P H₀).D.x₀ kd f) :
    LocalFamily (fun x => F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq (𝒮.rounded x)) (fun x => 𝒮.label x ∘ e)
      (readRadius ρ₁ D₁ D₂ Nc r₀) where
  near i x x' hx := F.nearPart_congr ch hδ₁ hδ₂ hB H₀ hκ hsq fun Z hZ =>
    𝒮.rounded_term_congr_fst fun j hj => hx.1 j (hZ hj)
  label i f x x' hx hf := InputShape.label_congr hx (by rw [he]; exact mem_nearSites.mpr hf)
  low x x' hx := by
    refine ⟨by rw [𝒮.rounded_eq_of_fst hx], funext fun f => ?_⟩
    change 𝒮.label x (e f) = 𝒮.label x' (e f)
    rw [InputShape.label, InputShape.label, hx]
  radius x := by
    rw [instrumentOf, Design.length_rounds, readRadius]
    exact Nat.le_add_left _ _

/-- The number of steps near one digit is bounded. -/
theorem length_nearPart_le (H : Interaction L 2 R (inputBound R b)) (i : flags L n kd) :
    (nearPart (digitPos (F.P H₀).D.x₀ kd) (stepRadius D₁ D₂ r₀) {digitPos (F.P H₀).D.x₀ kd i}
      (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H).rounds).length ≤ nearCount D₁ D₂ Nc r₀ kd := by
  have h := (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H).goodRounds.length_near_le
    (X := {digitPos (F.P H₀).D.x₀ kd i}) le_rfl (card_near_le (card_wirePos_le (F.P H₀).D kd) _ _)
  rwa [instrumentOf, Design.length_rounds] at h

/-- The steps near `X₀`. They depend only on the geometry and on the choices. -/
abbrev stepsNear (r₀ : ℕ) (X₀ : Finset (Site L)) : Finset (Step n) :=
  ch.nearSteps (geometryOf (F.P H₀)) (stepRadius D₁ D₂ r₀) X₀

/-- The operations of a branch are those of the pattern with the digits `y`. -/
theorem hasOperations_of_digits (H : Interaction L 2 R (inputBound R b)) (X₀ : Finset (Site L))
    (z : flags L n kd → Fin 2) {y : Step n → Fin kd → Fin 2}
    (hy : ∀ p a, y p a = if p ∈ F.stepsNear ch H₀ r₀ X₀ then 0 else digitWord z (p, a))
    (hs : (F.design ch hδ₁ hδ₂ hB H₀ H).SmallGroups y (F.stepsNear ch H₀ r₀ X₀)ᶜ ρ₁) :
    HasOperations (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H) X₀ z
      (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ H) y (F.stepsNear ch H₀ r₀ X₀)ᶜ
        hs.diam).operations := by
  set d := F.design ch hδ₁ hδ₂ hB H₀ H with hd
  obtain rfl : y = fun p a => farDigits (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H) X₀ z (p, a) := by
    funext p a
    have h : (Sum.inr (p, a) : Wires L n kd) ∉ stepDigits (farPart (digitPos (F.P H₀).D.x₀ kd)
        (stepRadius D₁ D₂ r₀) X₀ (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq H).rounds) ↔
        p ∈ F.stepsNear ch H₀ r₀ X₀ := d.notMem_stepDigits (hκ H) hsq X₀ (p, a)
    rw [hy, farDigits]
    by_cases hp : p ∈ F.stepsNear ch H₀ r₀ X₀
    · rw [if_pos hp, if_neg (h.mpr hp)]
    · rw [if_neg hp, if_pos (not_not.mp fun h' => hp (h.mp h'))]
  exact ⟨fun z' hz' => d.branch_eq_zero (hκ H) hsq X₀ z' hz',
    d.branch_eq_pattern (hκ H) (F.realizes_design ch hδ₁ hδ₂ hB H₀ H) hsq X₀ _
      (fun _ hf => if_neg hf) hs.diam⟩

/-- **The operations of the branches** are those of the explicit pattern. -/
theorem hasOperations_pattern (e : flags L n kd ≃ Fin 𝒮.d) (X₀ : Finset (Site L)) (x : 𝒮.bits.Cfg)
    (hs : (F.design ch hδ₁ hδ₂ hB H₀ (𝒮.rounded x)).SmallGroups
      (𝒮.branchDigits e (F.stepsNear ch H₀ r₀ X₀) x) (F.stepsNear ch H₀ r₀ X₀)ᶜ ρ₁) :
    HasOperations (F.instrumentOf ch hδ₁ hδ₂ hB H₀ hκ hsq (𝒮.rounded x)) X₀ (𝒮.label x ∘ e)
      (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ (𝒮.rounded x))
        (𝒮.branchDigits e (F.stepsNear ch H₀ r₀ X₀) x) (F.stepsNear ch H₀ r₀ X₀)ᶜ hs.diam).operations :=
  F.hasOperations_of_digits ch hδ₁ hδ₂ hB H₀ hκ hsq (𝒮.rounded x) X₀ (𝒮.label x ∘ e) (fun _ _ => rfl) hs

/-- **The vector of the branch** for the input `x`, without the steps near `X₀`: the exact Hamiltonian of the
input, and the operations of the explicit pattern for the rounded one. -/
def branchPsi (G : Scales L R) (e : flags L n kd ≃ Fin 𝒮.d) (X₀ : Finset (Site L))
    (hs : ∀ x, (F.design ch hδ₁ hδ₂ hB H₀ (𝒮.rounded x)).SmallGroups
      (𝒮.branchDigits e (F.stepsNear ch H₀ r₀ X₀) x) (F.stepsNear ch H₀ r₀ X₀)ᶜ ρ₁) (x : 𝒮.bits.Cfg) :
    Word (Spins L) 2 → ℂ :=
  asVector (branchMatrix G (𝒮.ham.H x) (Design.pattern (F.realizes_design ch hδ₁ hδ₂ hB H₀ (𝒮.rounded x))
    (𝒮.branchDigits e (F.stepsNear ch H₀ r₀ X₀) x) (F.stepsNear ch H₀ r₀ X₀)ᶜ (hs x).diam).operations)

/-- **The rules for the programs, for the measurement of Section 4.3.** The hypothesis `hs` is
`Design.smallGroups`. The means are needed in the branch without the steps near one digit, for operators on
the registers near this digit, and in the whole branch, for operators on few sites. -/
theorem localRules (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (G : Scales L R) (e : flags L n kd ≃ Fin 𝒮.d)
    (he : ∀ f, 𝒮.posLabel (e f) = digitPos (F.P H₀).D.x₀ kd f)
    -- the groups of the labels are small
    (hs : ∀ (X₀ : Finset (Site L)), #X₀ ≤ 1 → ∀ x, (F.design ch hδ₁ hδ₂ hB H₀ (𝒮.rounded x)).SmallGroups
      (𝒮.branchDigits e (F.stepsNear ch H₀ r₀ X₀) x) (F.stepsNear ch H₀ r₀ X₀)ᶜ ρ₁)
    {ρ₀ ρ m N : ℕ} {A₀ A Λ μ ε ε' : ℝ} (hρ₀ : 2 * readRadius ρ₁ D₁ D₂ Nc r₀ ≤ ρ₀) (hA₀ : 1 ≤ A₀) (hA : 1 ≤ A)
    (hΛ : 1 ≤ Λ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hε : 0 ≤ ε)
    -- the means for the updates and for the queries
    (hupd : ∀ i : flags L n kd, LocalMeans 𝒮.bits Spins.pos
      (F.branchPsi 𝒮 ch hδ₁ hδ₂ hB H₀ G e {digitPos (F.P H₀).D.x₀ kd i} (hs _ (card_singleton _).le))
      (nearRegs (digitPos (F.P H₀).D.x₀ kd i) (readRadius ρ₁ D₁ D₂ Nc r₀)) ρ₀ A₀ Λ μ ρ A m N ε ε')
    {D : ℕ} (hqry : ∀ S : Finset (Site L), #S ≤ k → DiamLE S D → LocalMeans 𝒮.bits Spins.pos
      (F.branchPsi 𝒮 ch hδ₁ hδ₂ hB H₀ G e ∅ (hs _ (Nat.zero_le 1))) (S.map Function.Embedding.inl)
      ρ₀ A₀ Λ μ ρ A m N ε ε')
    -- the decay in the branches, and the smallness of the errors
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hdec : ∀ x ∈ 𝒮.valid, Decays
      ((F.digitMeasurement 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq G e (𝒮.digits x)).branch
        (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _)) (𝒮.label x)) Λ₀)
    {η : ℝ} (hη1 : η ≤ 1) (hsmall : 8 * (Λ ^ (k + 1) * ε + ε') ≤ η * κ ^ nearCount D₁ D₂ Nc r₀ kd)
    (hfar : Λ₀ * (k : ℝ) ^ 2 * Real.exp (-(D / (k * Λ₀))) ≤ η) :
    LocalRules 𝒮.bits 𝒮.valid 𝒮.d k D ρ m N A (8 * Λ ^ (k + 1) / κ ^ nearCount D₁ D₂ Nc r₀ kd) η
      (fun f x => heatBath ((F.digitMeasurement 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq G e (𝒮.digits x)).law
        (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _))) f (𝒮.label x) 1)
      (fun x O => trace ((F.digitMeasurement 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq G e (𝒮.digits x)).branch
        (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _)) (𝒮.label x) * O)) :=
  localRules_of_localMeans (fun _ => rfl) hκ0 hκ1 e (F.localFamily 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq e he)
    (fun _ => F.copy_notMem_blank ch hδ₁ hδ₂ hB H₀ hκ hsq _)
    (F.digitMeasurement 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq G e)
    (fun x _ => F.digitMeasurement_digits 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq G e x)
    (fun _ _ => F.length_nearPart_le ch hδ₁ hδ₂ hB H₀ hκ hsq _)
    (fun _ x _ => F.hasOperations_pattern 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq e _ x (hs _ (card_singleton _).le x))
    (fun x _ => F.hasOperations_pattern 𝒮 ch hδ₁ hδ₂ hB H₀ hκ hsq e ∅ x (hs ∅ (Nat.zero_le 1) x))
    hρ₀ hA₀ hA hΛ hμ0 hμ1 hε hupd hqry hΛ₀ hdec hη1 hsmall hfar

end PassFamily

end LocalExpectations
