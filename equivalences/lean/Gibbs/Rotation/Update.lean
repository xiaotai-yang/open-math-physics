import Gibbs.Rotation.Applicability

/-! # Pull a data test through the corrected circuit while retaining the old auxiliary state -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}
variable {G : Layout d} {j : T ⊆ Λ} {a s : ℕ}
  {Ω : Op (D.V Λ × G.V Λ)} {w : Vacuum (D.pair G)}
  {H : Sample d} {F : Family d}
open Contraction
variable {n k L : ℕ} {σ : State (D.V Λ)}
  {Z : Op (D.V Λ × G.V Λ)}

lemma widen (a : Range D U r) (l : r ≤ s) : Range D U s :=
  ⟨a.unit,fun _ _ _ h => (a.pull _ h).up (hood_mono l) _,
    fun _ _ _ h => (a.push _ h).up (hood_mono l) _⟩

lemma pull_effect {μ : Type} [Fintype μ] [DecidableEq μ] {U A : Op μ}
    (u : U ∈ unitary _) (e : Effect A) : Effect (back U A) := by
  refine ⟨e.1.conjTranspose_mul_mul_same _,?_⟩
  rw [back,CStarRing.norm_mul_mem_unitary _ u,
    CStarRing.norm_mem_unitary_mul _ (show Uᴴ ∈ unitary _ from Unitary.star_mem u)]
  exact e.2

lemma undo {μ : Type} [Fintype μ] [DecidableEq μ] {U : Op μ}
    (u : U ∈ unitary _) (A : Op μ) : act U (back U A) = A := by
  simp only [act,back,← Matrix.mul_assoc]
  rw [show U*Uᴴ = 1 from u.2,one_mul,Matrix.mul_assoc,show U*Uᴴ = 1 from u.2,mul_one]

lemma retained (u : Range (D.pair G) Ω r) (v : Range (D.pair G) Z t)
    (w : Vacuum (D.pair G)) (σ : State (D.V Λ)) (A : Op (D.V Λ)) :
    wt (adjusted v.unit (w.residual u σ)) (back (Ω*Z) (leftOp _ _ A)) = wt σ A := by
  let X := leftOp (D.V Λ) (G.V Λ) A
  have h : act Z (back (Ω*Z) X) = back Ω X := by
    rw [back_mul]
    exact undo v.unit (back Ω X)
  rw [wt,after]
  refine congrArg Complex.re ((congrArg (w.residual u σ).mean h).trans ?_)
  refine (returned u.unit (replace (D := D) (G := G) σ (w.post u)) X).trans ?_
  unfold X replace
  let η := aux (D := D) (G := G) (w.post u)
  exact (σ.prod_mean η A 1).trans (by rw [State.mean_one,mul_one])

lemma new_test (u : Range (D.pair G) Ω r) (v : Range (D.pair G) Z t)
    (v' : Range (D.pair G) (Ω*Z) k)
    (b : Adequate _ w (adjusted v.unit (w.residual u σ)) M z ε)
    (e : Effect A) (a : Local D i A) (h : Small (hood Λ I k) (M*z)) :
    wt (w.post v') (leftOp _ _ A) ≤ 4*wt σ A + ε := by
  have f : Effect (leftOp (D.V Λ) (G.V Λ) A) :=
    ⟨Channel.embed_positive _ e.1,(embed_norm _ _).trans e.2⟩
  have l := b _ h (v'.pull _ (a.left G)) (pull_effect v'.unit f)
  rw [retained u v] at l
  rw [wt,Vacuum.post,state_mean]
  exact l

end Rotation
end Gibbs
