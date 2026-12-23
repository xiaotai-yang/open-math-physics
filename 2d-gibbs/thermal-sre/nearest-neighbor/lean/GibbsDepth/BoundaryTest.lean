import GibbsDepth.PolarLog

/-!
# Section 12.3: tests that come from a boundary product

A cut of the lattice produces an invertible boundary product `G`. The test seen by one side is
`N = E(G G†)`, Eq. (253), for a unital completely positive map `E` that leaves the operators under
consideration unchanged. If the real-time evolution of an operator is nearly unaffected by the
similarity with `G`, Eq. (247), then the hypotheses of Lemma 18 hold for the square root of `N`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {n m κ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ]

/-- The data of a boundary test. The Kraus matrices `Kr` define the unital map, `R` is the square root of
`N = E(G G†)`. -/
structure BoundaryTest (Kr : κ → Matrix n m ℂ) (G Gi : Matrix n n ℂ) (R Ri : Matrix m m ℂ) : Prop where
  inv : G * Gi = 1
  root : R * R = unitalMap Kr (G * Gᴴ)
  hermR : Rᴴ = R
  invR : R * Ri = 1

/-- `O` on the large space restricts to `o` on the unchanged factors. -/
def Unchanged (Kr : κ → Matrix n m ℂ) (O : Matrix n n ℂ) (o : Matrix m m ℂ) : Prop :=
  (∀ a, O * Kr a = Kr a * o) ∧ ∀ a, Oᴴ * Kr a = Kr a * oᴴ

namespace BoundaryTest
variable {Kr : κ → Matrix n m ℂ} {G Gi : Matrix n n ℂ} {R Ri : Matrix m m ℂ}
  (h : BoundaryTest Kr G Gi R Ri)
include h

theorem inv' : Ri * R = 1 := mul_eq_one_comm.mp h.invR

theorem hermRi : Riᴴ = Ri := by
  have h1 : Riᴴ * R = 1 := by
    have := congrArg conjTranspose h.invR
    rwa [conjTranspose_mul, conjTranspose_one, h.hermR] at this
  calc Riᴴ = Riᴴ * (R * Ri) := by rw [h.invR, Matrix.mul_one]
    _ = Ri := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Eq. (254)** in both orders. -/
theorem norm_conj_le {O : Matrix n n ℂ} {o : Matrix m m ℂ} (hO : Unchanged Kr O o) :
    ‖Ri * o * R‖ ≤ ‖Gi * O * G‖ ∧ ‖R * o * Ri‖ ≤ ‖Gi * Oᴴ * G‖ := by
  refine ⟨norm_root_conj_le h.hermR h.inv' h.root h.inv hO.1 hO.2, ?_⟩
  have h1 := norm_root_conj_le (O := Oᴴ) (o := oᴴ) h.hermR h.inv' h.root h.inv hO.2
    (by simpa only [conjTranspose_conjTranspose] using hO.1)
  have h2 : (Ri * oᴴ * R)ᴴ = R * o * Ri := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.hermR, h.hermRi,
      Matrix.mul_assoc]
  rw [← h2, Matrix.l2_opNorm_conjTranspose]
  exact h1

/-- **Eq. (255).** The two orders of the similarity by `R` nearly agree. -/
theorem norm_conj_sub_le {O : Matrix n n ℂ} {o : Matrix m m ℂ} (hO : Unchanged Kr O o) :
    ‖R * o * Ri - Ri * o * R‖ ≤ ‖Gi * O * G - O‖ + ‖Gi * Oᴴ * G - Oᴴ‖ := by
  have h1 := norm_relative_commutator_le h.hermR h.inv' h.root h.inv hO.1 hO.2
  have e : R * o * Ri - Ri * o * R = -(Ri * (o * (R * R) - R * R * o) * Ri) := by
    have h2 := h.invR
    have h3 := h.inv'
    calc R * o * Ri - Ri * o * R = (Ri * R) * R * o * Ri - Ri * o * R * (R * Ri) := by
          rw [h2, h3, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, neg_sub]
  rw [e, norm_neg]; exact h1

/-- **From Eq. (247) to Lemma 18.** `K` generates the evolution on the small space, `P` commutes with
the test, and for each time up to `T` the evolved operator has an extension `O t` that the similarity
by `G` moves by at most `δ/2`, together with its adjoint. -/
theorem polarTest {J K P : Matrix m m ℂ} (hJ : J.IsHermitian) (hK : K.IsHermitian)
    (hrel : NormedSpace.exp J = gibbsRoot K * unitalMap Kr (G * Gᴴ) * gibbsRoot K)
    (hP : P * R = R * P) (hP1 : ‖P‖ ≤ 1) {T δ Λ : ℝ} (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hδ : δ ≤ 2)
    (hcost : ‖R‖ * ‖Ri‖ ≤ Real.exp Λ) {O : ℝ → Matrix n n ℂ}
    (hO : ∀ t, |t| ≤ T → Unchanged Kr (O t) (evo K t P)) (hO1 : ∀ t, |t| ≤ T → ‖O t‖ ≤ 1)
    (h1 : ∀ t, |t| ≤ T → ‖Gi * O t * G - O t‖ ≤ δ / 2)
    (h2 : ∀ t, |t| ≤ T → ‖Gi * (O t)ᴴ * G - (O t)ᴴ‖ ≤ δ / 2) : PolarTest J K R Ri P T δ Λ where
  hermJ := hJ
  hermK := hK
  hermR := h.hermR
  inv := h.invR
  rel := by rw [hrel, h.root]
  comm := hP
  norm := hP1
  time := hT
  pos := hΛ
  cost := hcost
  edge₁ t ht := by
    refine (h.norm_conj_le (hO t ht)).2.trans ?_
    calc ‖Gi * (O t)ᴴ * G‖ = ‖(Gi * (O t)ᴴ * G - (O t)ᴴ) + (O t)ᴴ‖ := by rw [sub_add_cancel]
      _ ≤ δ / 2 + 1 := (norm_add_le _ _).trans (add_le_add (h2 t ht) (by
          rw [Matrix.l2_opNorm_conjTranspose]; exact hO1 t ht))
      _ ≤ 2 := by linarith
  edge₂ t ht := by
    refine (h.norm_conj_le (hO t ht)).1.trans ?_
    calc ‖Gi * O t * G‖ = ‖(Gi * O t * G - O t) + O t‖ := by rw [sub_add_cancel]
      _ ≤ δ / 2 + 1 := (norm_add_le _ _).trans (add_le_add (h1 t ht) (hO1 t ht))
      _ ≤ 2 := by linarith
  small t ht := (h.norm_conj_sub_le (hO t ht)).trans (by linarith [h1 t ht, h2 t ht])

end BoundaryTest

end GibbsDepth
