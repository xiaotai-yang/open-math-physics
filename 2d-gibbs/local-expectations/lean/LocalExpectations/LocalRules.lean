import LocalExpectations.LocalWords
import LocalExpectations.Labels
import LocalExpectations.TheoremOne

/-!
# What the programs need to know about the branches

This file fixes the interface between the analysis of the branches and the programs of Proposition 2. An input
is a configuration `x` of bits: the digits of the Hamiltonian and the digits of the current label.
* For an update of the digit `f` the program needs the conditional probability `cond f x` that this digit is one.
* For a query it needs means of matrix units on a few sites in the current branch, `mean x O`.

`LocalRules` says that these numbers are quotients of two local computations (`LocalSum`) up to an error `η`, and
that means over distant sets of sites factorize. The means are needed only for sets of diameter at most `D`. For
the observable of a query the program splits its sites into groups.
-/

noncomputable section
open Matrix Finset GibbsDepth

namespace LocalExpectations

variable {L : ℕ}

open scoped Classical in
/-- The matrix unit `|a⟩⟨b|` on the sites in `S`, with the identity at all other sites. -/
def matrixUnit (S : Finset (Site L)) (a b : Word (Site L) 2) : Op (Site L) 2 :=
  Matrix.of fun u v => if (∀ y ∈ S, u y = a y ∧ v y = b y) ∧ ∀ y ∉ S, u y = v y then 1 else 0

theorem matrixUnit_apply [NeZero L] (S : Finset (Site L)) (a b u v : Word (Site L) 2) : matrixUnit S a b u v =
    if (∀ y ∈ S, u y = a y ∧ v y = b y) ∧ ∀ y ∉ S, u y = v y then 1 else 0 := by
  classical
  rw [matrixUnit, Matrix.of_apply]
  congr

theorem matrixUnit_empty (a b : Word (Site L) 2) [NeZero L] : matrixUnit ∅ a b = 1 := by
  ext u v
  rw [matrixUnit_apply, Matrix.one_apply]
  refine if_congr ⟨fun h => funext fun y => h.2 y (notMem_empty y), fun h => ⟨fun y hy => ?_, fun y _ => ?_⟩⟩ rfl rfl
  · exact absurd hy (notMem_empty y)
  · rw [h]

theorem supportedOn_matrixUnit [NeZero L] (S : Finset (Site L)) (a b : Word (Site L) 2) :
    SupportedOn S (matrixUnit S a b) where
  zero u v h := by
    rw [matrixUnit_apply, if_neg fun h1 => h h1.2]
  same u v u' v' h1 h2 h3 h4 := by
    rw [matrixUnit_apply, matrixUnit_apply]
    refine if_congr (and_congr (forall₂_congr fun y hy => ?_) ?_) rfl rfl
    · rw [h3 y hy, h4 y hy]
    · exact ⟨fun _ => h2, fun _ => h1⟩

open scoped Matrix.Norms.L2Operator in
/-- A matrix unit is a partial isometry. -/
theorem norm_matrixUnit_le [NeZero L] (S : Finset (Site L)) (a b : Word (Site L) 2) : ‖matrixUnit S a b‖ ≤ 1 := by
  classical
  have h : (matrixUnit S a b)ᴴ * matrixUnit S a b =
      diagonal fun v => if ∀ y ∈ S, v y = b y then (1 : ℂ) else 0 := by
    ext v v'
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [conjTranspose_apply, matrixUnit_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero, ite_mul,
      one_mul, zero_mul]
    by_cases hv : ∀ y ∈ S, v y = b y
    · -- the only row that contributes
      set u₀ : Word (Site L) 2 := fun y => if y ∈ S then a y else v y with hu₀
      rw [sum_eq_single u₀]
      · have h1 : (∀ y ∈ S, u₀ y = a y ∧ v y = b y) ∧ ∀ y ∉ S, u₀ y = v y :=
          ⟨fun y hy => ⟨if_pos hy, hv y hy⟩, fun y hy => if_neg hy⟩
        rw [if_pos h1]
        by_cases hvv : v = v'
        · subst hvv; rw [if_pos h1, if_pos rfl, if_pos hv]
        · rw [if_neg hvv, if_neg]
          rintro ⟨h2, h3⟩
          refine hvv (funext fun y => ?_)
          by_cases hy : y ∈ S
          · rw [hv y hy, (h2 y hy).2]
          · rw [← h1.2 y hy, h3 y hy]
      · intro u _ hu
        rw [if_neg]
        rintro ⟨h2, h3⟩
        refine hu (funext fun y => ?_)
        by_cases hy : y ∈ S
        · rw [(h2 y hy).1, hu₀]; exact (if_pos hy).symm
        · rw [h3 y hy, hu₀]; exact (if_neg hy).symm
      · intro h; exact absurd (mem_univ _) h
    · have h1 : ∀ u : Word (Site L) 2, ¬((∀ y ∈ S, u y = a y ∧ v y = b y) ∧ ∀ y ∉ S, u y = v y) :=
        fun u h => hv fun y hy => (h.1 y hy).2
      simp only [if_neg (h1 _), sum_const_zero]
      split_ifs <;> rfl
  have h2 := l2_opNorm_conjTranspose_mul_self (matrixUnit S a b)
  have h3 : ‖(diagonal fun v : Word (Site L) 2 => if ∀ y ∈ S, v y = b y then (1 : ℂ) else 0)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v => ?_
    split_ifs <;> simp
  rw [h] at h2
  nlinarith [norm_nonneg (matrixUnit S a b)]

/-- **The rules for the local computations.** The numbers `ρ, A, P, m, N` are those of the local computations, and
`valid` is the set of the inputs that occur. -/
structure LocalRules (𝒳 : Bits L) (valid : Set 𝒳.Cfg) (d k D ρ m N : ℕ) (A P η : ℝ) (cond : Fin d → 𝒳.Cfg → ℝ)
    (mean : 𝒳.Cfg → Op (Site L) 2 → ℂ) : Prop where
  /-- The conditional probabilities for the updates. -/
  update : ∀ f, ∃ num den : 𝒳.Cfg → ℂ, LocalSum 𝒳 ρ A P m N num ∧ LocalSum 𝒳 ρ A P m N den ∧
    ∀ x ∈ valid, 1 / 4 ≤ (den x).re ∧ |cond f x - (num x).re / (den x).re| ≤ η
  /-- The means of matrix units on at most `k` sites that are close to each other. -/
  query : ∀ S : Finset (Site L), #S ≤ k → DiamLE S D → ∀ a b : Word (Site L) 2, ∃ num den : 𝒳.Cfg → ℂ,
    LocalSum 𝒳 ρ A P m N num ∧ LocalSum 𝒳 ρ A P m N den ∧
      ∀ x ∈ valid, 1 / 4 ≤ (den x).re ∧ ‖mean x (matrixUnit S a b) - num x / ((den x).re : ℂ)‖ ≤ η
  /-- Means over two groups at a distance of more than `D / k` factorize. -/
  split : ∀ S T : Finset (Site L), #S + #T ≤ k → (∀ x ∈ S, ∀ y ∈ T, D < k * Site.dist x y) →
    ∀ a b : Word (Site L) 2, ∀ x ∈ valid,
      ‖mean x (matrixUnit (S ∪ T) a b) - mean x (matrixUnit S a b) * mean x (matrixUnit T a b)‖ ≤ η

end LocalExpectations
