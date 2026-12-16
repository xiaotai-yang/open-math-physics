import Gibbs.LocalAverage.Bilinear

/-! # Mean square variation is paid by the drop in the second moment -/
noncomputable section
open Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalAverage
open CkgGap Rotation Detector Response
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {H : Sample d} {η : ℝ}
  {F : Site d → Op H.Space} {ρ : State μ}
variable {A B : Op μ} {σ : State H.Space}

def moment (σ : State μ) (F : Site d → Op μ) (r : ℕ) (x : Site d) := amp σ (block r F x)^2

def cost (σ : State μ) (F : Site d → Op μ) (r l : ℕ) (x y : Site d) :=
  amp σ (block r F y - block l F x)^2

def Drop (r l : ℕ) (ε : ℝ) :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (σ : State ι) (f : Site 2 → Op ι),
  (∀ z, ‖f z‖ ≤ 1) → ∀ x, av l (cost σ f r l x) x ≤
    av l (moment σ f r) x - moment σ f l x + ε

lemma drop (r : ℕ) (p : 0 < ε) : ∀ᶠ l : ℕ in atTop, Drop r l ε := by
  filter_upwards [stable r p] with l h
  intro ι _ _ σ f u x
  let A := block l f x
  have k : ‖A‖ ≤ 1 := (norm_block _ _ _).trans (LocalAverage.bound fun y _ => u y)
  have e : av r (fun z => pair σ A (f z)) = fun y => pair σ A (block r f y) :=
    funext fun y => (pair_av _ _ _ _ _).symm
  have j := h _ (fun z => pair_le σ k (u z)) x
  rw [←pair_av,e,pair_self] at j
  have q : cost σ f r l x = fun y => moment σ f r y + moment σ f l x -
      pair σ A (block r f y) := by
    funext y
    exact variance _ _ _
  rw [q,LocalAverage.sub,LocalAverage.add,const]
  change 2*moment σ f l x ≤ _ at j
  linarith

lemma moment_le (u : Probe H s η F) (σ : State H.Space) (r : ℕ) (x : Site d) :
    moment σ F r x ≤ 1 := by
  have k := (Detector.bound σ _).trans (u.norm r x)
  exact (pow_le_pow_left₀ (nn _ _) k 2).trans_eq (one_pow _)

end Gibbs.LocalAverage
