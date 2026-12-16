import Gibbs.Grow.Point

/-! # Closing the differential inequality before choosing a state or a memory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

def Estimate (F : Family d) (C c K : ℝ) :=
  ∀ {H : Sample d}, H ∈ F →
    ∀ {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
      {U : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)},
      Direct.Frame w U (reference H) τ C c →
      ∀ {M : H.sites → Op (Block H)}, (∀ i : H.sites, Readout w U τ i.val (M i)) →
        ∀ ρ, wt ρ (Synthesis.sampler H (meter M)) ≤ K * wt ρ (meter M)

theorem estimate (h : Regular F) (j : 0 < C) (k : 0 < c) :
    ∃ K > 0, Estimate F C c K := by
  let q := step d
  obtain ⟨b,z,m⟩ := localized d (DecaySpace.demand d (q+q)) j k
  obtain ⟨a,o,l⟩ := DecaySpace.uniform h (q+q) z
  obtain ⟨u,y,s⟩ := Contract.constant d (q+q) j k
  let B := Nearest.factor q * Nearest.factor (q+q) * (a*u)
  have r : 0 < B := mul_pos (mul_pos (factor_pos _) (factor_pos _)) (mul_pos o y)
  have t := Weight.budget_pos d
  refine ⟨B * Weight.budget d ^ 2,by positivity,?_⟩
  intro H i G w U τ f M e ρ
  let X := input U f.unit ρ τ
  have a₀ (x : H.sites) : wt ρ (Synthesis.sampler H (M x)) ≤ B * avg w X q x.val ^ 2 := by
    have v := DecaySpace.kernel (H:=H) (f.read (e x)).1.isHermitian (kernel f (e x))
    exact point f s (l i (m f (x:=x) (e x))) v.1 v.2 ρ
  rw [read f e ρ,meter,map_sum,wt,Parent.mean_sum,Complex.re_sum]
  refine (sum_le_sum (fun x _ => a₀ x)).trans ?_
  rw [←Finset.mul_sum,mul_assoc B (Weight.budget d ^ 2)]
  exact mul_le_mul_of_nonneg_left (sum_avg w X (le_refl q)) r.le


end Gibbs.Grow
