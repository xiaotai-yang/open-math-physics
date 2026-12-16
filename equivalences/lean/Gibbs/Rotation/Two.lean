import Gibbs.Rotation.Physical

/-! # Joint vacuum failure in two separated regions of the reversed circuit -/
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

lemma act_prod {μ : Type} [Fintype μ] [DecidableEq μ] {U : Op μ} (u : U ∈ unitary _) (A B : Op μ) :
    act U (A*B) = act U A * act U B := by
  simp only [act,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Uᴴ U,show Uᴴ*U = 1 from u.1,mul_one]

lemma local_act (u : Range D U r) (j : Local D i A) :
    Local D (hood_sub : hood Λ I r ⊆ Λ) (act U A) := by
  have e := u.push i j
  rw [back,conjTranspose_conjTranspose] at e
  exact e

lemma moved (u : Range (D.pair G) Ω r) (w : Vacuum (D.pair G))
    (σ : State (D.V Λ)) (A : Op (D.V Λ × G.V Λ)) :
    (w.residual u σ).mean A =
      (σ.prod (aux (D := D) (G := G) (w.post u))).mean (act Ω A) := by
  rw [Vacuum.residual,reverseState,state_mean,conjTranspose_conjTranspose];rfl

lemma joint_weight {μ : Type} [Fintype μ] [DecidableEq μ] (ρ : State μ)
    {A B : Op μ} (p : Projection A) (q : Projection B)
    (e : ‖ρ.mean (A*B) - ρ.mean A * ρ.mean B‖ ≤ ε)
    (l : wt ρ A ≤ δ^2) (k : wt ρ B ≤ δ^2) : wt ρ (A*B) ≤ δ^4 + ε := by
  have m := (Complex.re_le_norm _).trans e
  rw [Complex.sub_re,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (ρ.mean_nonneg p.pos)).2,zero_mul,sub_zero] at m
  have f := mul_le_mul l k (wt_nonneg _ q) (sq_nonneg _)
  unfold wt at f ⊢
  nlinarith only [m,f]

lemma joint {σ : State (D.V Λ)} (u : Range (D.pair G) Ω r)
    (w : Vacuum (D.pair G)) (i : I ⊆ Λ) (j : T ⊆ Λ)
    (h : Disjoint (hood Λ I r) (hood Λ T r))
    (b : Disjoint (hood Λ (hood Λ I r) r) (hood Λ (hood Λ T r) r))
    (q : Split σ (D.apart (hood_sub : hood Λ I r ⊆ Λ) (hood_sub : hood Λ T r ⊆ Λ) h) ε)
    (l : wt (w.residual u σ) (miss w Λ I) ≤ δ^2)
    (k : wt (w.residual u σ) (miss w Λ T) ≤ δ^2) :
    wt (w.residual u σ) (miss w Λ I * miss w Λ T) ≤ δ^4 + ε := by
  have t := aux_split u w hood_sub hood_sub b h
  have v := local_act u (miss_local w i)
  have g := local_act u (miss_local w j)
  have e := paired_test h q t v g ((act_norm u.unit _).le.trans (miss_proj w Λ I).bound)
    ((act_norm u.unit _).le.trans (miss_proj w Λ T).bound)
  refine joint_weight _ (miss_proj _ _ _) (miss_proj _ _ _) ?_ l k
  rw [moved u w σ,moved u w σ,moved u w σ]
  refine le_trans (le_of_eq ?_) e
  congr 4
  exact act_prod u.unit _ _

end Rotation
end Gibbs
