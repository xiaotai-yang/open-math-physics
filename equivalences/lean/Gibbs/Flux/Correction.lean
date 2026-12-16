import Gibbs.Flux.Bounds

/-! # The surplus and the weighted square are integrable quadratic tests -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {J : ℝ → Op (μ × κ)} {V : Op (μ × κ)}

def squareAt (D : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :=
  matHsNorm (act (root D N) (act R Y))^2

def surplus (D : Op μ) (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :=
  pair (act R Y * (act R Y)ᴴ) (lg D-lg (Y*Yᴴ))

omit [DecidableEq κ] in
lemma positive (v : (Y*Yᴴ).PosDef) (h : Y*Yᴴ ≤ D)
    (R : Op (μ × κ)) : 0 ≤ surplus D Y R :=
  positive_pair (posSemidef_self_mul_conjTranspose _).nonneg
    (sub_nonneg.mpr (logarithm_mono (Trial.enlarge v h) v h))

lemma Seed.tested (k : Seed J V) (Y : Matrix μ κ ℂ) (X : Op (μ × κ)) :
    Integrable (fun u => pair (act (J u) Y) (act X (act (J u) Y))) := by
  convert (sample (vec Y) (vec Y)).integrable_comp (k.integrable X) using 1
  funext u
  rw [test_gain,←Information.vec_pair,vec_act,vec_act,vec_act]

lemma Seed.squares (k : Seed J V) (Y : Matrix μ κ ℂ) (D : Op μ) (N : Op κ) :
    Integrable (fun u => squareAt D N Y (J u)) := by
  convert k.tested Y ((root D N)ᴴ * root D N) using 1
  funext u
  rw [squareAt,←diag_pair,←Information.vec_pair,←Information.vec_pair (act (J u) Y),
    vec_act,vec_act,Skew.switch,vec_act,vec_act,Matrix.mul_assoc]

lemma Seed.extra (k : Seed J V) (Y : Matrix μ κ ℂ) (D : Op μ) :
    Integrable (fun u => surplus D Y (J u)) := by
  convert k.tested Y (leftOp μ κ (lg D-lg (Y*Yᴴ))) using 1
  funext u
  rw [surplus,←ChangeLevel.charged,act_left]


end Gibbs.Flux
