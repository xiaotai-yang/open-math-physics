import ThermalSeparability.Quantum.Group

/-! Specialize the analytic iteration to an arbitrary extension with two
separate memories. Each column of the transfer on the right edge is a
product of local insertions for one common rotation parameter. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem PowerPath.lift {ρ : State A} {σ : State B} {V : ℂ → Op A} {s : ℝ}
    (h : PowerPath ρ V s) (L : Op A →⋆ₐ[ℂ] Op B) (hm : ∀ X, σ.mean (L X) = ρ.mean X) :
    PowerPath σ (fun z => L (V z)) s where
  diff z := (alg_deriv L (h.diff z).hasDerivAt).differentiableAt
  bound := by
    obtain ⟨C,hC,hv⟩ := h.bound
    exact ⟨C,hC,fun z hl hr => (embed_norm L _).trans (hv z hl hr)⟩
  start := by rw [h.start,map_one]
  slope := by
    obtain ⟨X,hX,he⟩ := h.slope
    exact ⟨L X,alg_deriv L hX,(hm X).trans he⟩
  unit t := embed_unitary _ (h.unit t)

theorem PowerPath.pair {ρ : State (A × B)} {V : ℂ → Op A} {W : ℂ → Op B} {s t : ℝ}
    (h : PowerPath (left ρ) V s) (g : PowerPath (right ρ) W t) :
    PowerPath ρ (fun z => V z ⊗ₖ W z) (s+t) := by
  have he := (h.lift _ (mean_fst ρ)).mul (g.lift _ (mean_snd ρ))
  simp only [fst_snd] at he
  exact he

namespace Transfer

theorem column_path {ρ : State (A × B)} (h : ρ.Faithful) :
    PowerPath ρ (jointColumn ρ) (S ρ + -S (right ρ)) := by
  have hg := PowerPath.pos (ρ := ρ) (StarAlgHom.id ℂ _) h (fun _ => rfl)
  exact hg.mul (PowerPath.neg _ (faithful_right h) (mean_snd ρ))

variable {U E V F : Type} [Fintype U] [Fintype E] [Fintype V] [Fintype F]
  [DecidableEq U] [DecidableEq E] [DecidableEq V] [DecidableEq F]
  {ρ : State ((U × E) × (V × F))}

def localColumn (ρ : State ((U × E) × (V × F))) (z : ℂ) :=
  together (jointColumn (left ρ) z) (jointColumn (right ρ) z)

def entropyCost (ρ : State ((U × E) × (V × F))) :=
  S (left ρ) + - S (right (left ρ)) + (S (right ρ) + -S (right (right ρ)))

def delta (ρ : State ((U × E) × (V × F))) :=
  mutualInfo ρ - mutualInfo (right (regroup ρ))

theorem local_path (h : ρ.Faithful) :
    PowerPath (regroup ρ) (localColumn ρ) (entropyCost ρ) :=
  ((column_path (faithful_left h)).pair (column_path (faithful_right h))).lift
    (renameOp (weave U E V F)) (ρ.relabel_mean _)

theorem increment_re (ρ : State ((U × E) × (V × F))) (σ : State (U × V)) :
    (increment (regroup ρ) σ (entropyCost ρ)).re =
      ((left (regroup ρ)).mean (σ.eval log)).re - delta ρ := by
  rw [increment,Complex.add_re,Complex.ofReal_re,entropyCost,delta,mutualInfo,mutualInfo,
    S_congr (right_regroup_left ρ),S_congr (right_regroup_right ρ),regroup,S_relabel]
  ring

/-- It is enough to control the pressure of the product of the two
local maps on a product input. There is no dimension factor per round. -/
theorem local_pressure (h : ρ.Faithful) {σ : State (U × V)} (hs : σ.Faithful)
    {C a : ℝ}
    (ht : ∀ n : ℕ, ∀ z : ℂ, z.re = 1/2 →
      (trace ((score σ (localColumn ρ z))^[n] 1)).re ≤ exp (C+n*a)) :
    ((left (regroup ρ)).mean (σ.eval log)).re ≤ delta ρ + a := by
  have he := amortize (faithful_relabel h (weave U E V F)) hs (local_path h) ht
  change (increment (regroup ρ) σ (entropyCost ρ)).re ≤ a at he
  rw [increment_re] at he
  linarith

end Transfer
end ThermalSeparability
