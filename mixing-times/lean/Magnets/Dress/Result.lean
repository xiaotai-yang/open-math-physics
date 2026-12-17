import Magnets.Dress.Scale

/-! # Choosing the separation of energy scales

The quadratic gadget uses a = 1/t² and the cubic gadget uses a = s/t³.
The unscaled bond parameter is t² in both cases.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

namespace Dress
variable (p : Algebra H V W P L B C) (g : Size v H V W P L B C δ m)

open Filter Topology

def budget (m δ a : ℝ) := 10*m^3*δ + 4*a*(10*m^3*δ^2) + a^2*(10*m^3*δ^4)

lemma estimate (p : Algebra H V W P L B C) (g : Size v H V W P L B C δ m)
    (q : Gap G P 1) (x : 0 < a) :
    Relative ((↑(a^2):ℂ) • G) ((↑(a^2):ℂ) • residual v H V W B C δ) (budget m δ a) :=
  split q x (p.res_herm _ _) g.high (g.low p) (g.core p)

lemma budget_nn (x : 0 ≤ a) (s : 0 ≤ δ) (b : 0 ≤ m) : 0 ≤ budget m δ a := by
  unfold budget;positivity

lemma quadrant (m k : ℝ) :
    Tendsto (fun t : ℝ => budget m (t^2) (1/t^2) + k*t^2) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => 10*m^3*t^2 + 40*m^3*t^2 + 10*m^3*t^4 + k*t^2) := by fun_prop
  have g := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at g
  refine g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have u : 0 < t := ht
  dsimp [budget];field_simp;ring

lemma cubic (m b : ℝ) :
    Tendsto (fun t : ℝ => budget m (t^2) (b/t^3)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => 10*m^3*t^2 + 40*m^3*b*t + 10*m^3*b^2*t^2) := by fun_prop
  have g := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at g
  refine g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have u : 0 < t := ht
  dsimp [budget];field_simp;ring

end Dress
end Chiral
end Magnets
