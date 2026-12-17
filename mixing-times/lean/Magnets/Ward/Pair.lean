import Magnets.Ward.Algebra

/-!
# Two integrations by parts
A source has a rotation generator and its Gibbs current. Compactly
supported rotations will obey the identity with a small truncation error.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}

variable {δ M u : ℝ}

abbrev Source (ι : Type) := Op ι × Op ι
abbrev Test (ι : Type) := Op ι →ₗ[ℂ] ℂ

variable {m : Test ι} {F G : Source ι}

def Size (M : ℝ) (F : Source ι) := ‖F.1‖ ≤ M ∧ ‖F.2‖ ≤ M
def IBP (m : Test ι) (δ : ℝ) (F : Source ι) :=
  ∀ A, ‖m (F.2 ◇ₘ A) - m (F.1 ◃ₘ A)‖ ≤ δ * ‖A‖
def Controlled (m : Test ι) (u δ : ℝ) :=
  (∀ A, ‖m A‖ ≤ u * ‖A‖) ∧ ∀ A, -(δ * ‖A‖^2) ≤ (m (A ◇ₘ Aᴴ)).re

def score (F G : Source ι) := (F.2 ◇ₘ G.2) - F.1 ◃ₘ G.2
def action (F G : Source ι) (A : Op ι) := (G.1 ◃ₘ F.1 ◃ₘ A) - G.2 ◃ₘ F.2 ◃ₘ A

lemma Size.turn (p : Size M F) (A : Op ι) : ‖F.1 ◃ₘ A‖ ≤ M * ‖A‖ :=
  (norm_turn _ _).trans (mul_le_mul_of_nonneg_right p.1 (norm_nonneg _))
lemma Size.joint (p : Size M F) (A : Op ι) : ‖F.2 ◇ₘ A‖ ≤ M * ‖A‖ :=
  (norm_joint _ _).trans (mul_le_mul_of_nonneg_right p.2 (norm_nonneg _))
lemma Size.score (p : Size M F) (q : Size M G) : ‖Ward.score F G‖ ≤ 2*M^2 := by
  have n := (norm_nonneg _).trans p.1
  exact (norm_sub_le _ _).trans ((add_le_add (p.joint _) (p.turn _)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left q.2 n]))

omit [DecidableEq ι] in
lemma score_identity (F G : Source ι) (A : Op ι) :
    (score F G ◇ₘ A) - action F G A =
      ((F.2 ◇ₘ (G.2 ◇ₘ A)) - F.1 ◃ₘ (G.2 ◇ₘ A)) +
      ((G.2 ◇ₘ (F.1 ◃ₘ A)) - G.1 ◃ₘ F.1 ◃ₘ A) := by
  rw [score,action,joint_subL,associate,turn_joint]
  module

lemma IBP.twice (p : IBP m δ F) (q : IBP m δ G) (v : Size M F) (w : Size M G)
    (i : 0 ≤ δ) (A : Op ι) :
    ‖m (score F G ◇ₘ A) - m (action F G A)‖ ≤ 2*δ*M*‖A‖ := by
  rw [←map_sub,score_identity,map_add,map_sub,map_sub]
  refine (norm_add_le _ _).trans ((add_le_add (p _) (q _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (w.joint A) i,
    mul_le_mul_of_nonneg_left (v.turn A) i]

lemma IBP.score (p : IBP m δ F) (w : Size M G) (i : 0 ≤ δ) :
    ‖m (Ward.score F G)‖ ≤ δ*M := by
  rw [Ward.score,map_sub]
  exact (p _).trans (mul_le_mul_of_nonneg_left w.2 i)

lemma IBP.transfer (p : IBP m δ F) (q : IBP m δ G) (r : IBP m δ (A,B))
    (v : Size M F) (w : Size M G) (s : ‖B‖ ≤ M) (i : 0 ≤ δ) :
    ‖m (A ◃ₘ Ward.score F G) - m (action F G B)‖ ≤ 4*δ*M^2 := by
  have n := (norm_nonneg _).trans s
  refine (norm_sub_le_norm_sub_add_norm_sub _ (m (Ward.score F G ◇ₘ B)) _).trans ?_
  refine (add_le_add (b:=δ*(2*M^2)) ?_ (p.twice q v w i B)).trans ?_
  · rw [swap,norm_sub_rev]
    exact (r _).trans (mul_le_mul_of_nonneg_left (v.score w) i)
  linarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ 2*δ*M by positivity)]

end Magnets.Ward
