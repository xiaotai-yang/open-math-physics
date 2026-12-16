import Gibbs.JumpPatch.Expense
import Gibbs.JumpPatch.Localized
import Gibbs.Sandwich.Uniform

/-! # Pass the patch comparison through a quadratic bound -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.JumpPatch
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}

open Direct Filter
variable {R k p : ℕ} {J C₀ e t : ℝ} {F : Family d} {H : Sample d}
  {w₀ : Vacuum ((Layout.data d).pair G)} {T₀ : State (G.V H.sites)}
  {W₀ : Op (Block H × G.V H.sites)} {O₀ : Op (Block H)}

open Sandwich GramLine


omit [Fintype μ] in
lemma propagate {U V : Op μ} (l : Cap (A-(b:ℂ) • U) a)
    (h : Cap (U-(c:ℂ) • V) δ) (a₀ : 0 ≤ a) (t₀ : 0 ≤ t)
    (w : a*t = b) (e : t*δ ≤ 1) :
    Cap (A-((b*c:ℝ):ℂ) • V) (2*a) := by
  have z : 0 ≤ (b:ℂ) := Complex.nonneg_iff.mpr ⟨w ▸ mul_nonneg a₀ t₀,rfl⟩
  have y := PosSemidef.add l (PosSemidef.smul h z)
  rw [smul_sub,smul_sub,smul_smul,smul_smul,←Complex.ofReal_mul,←Complex.ofReal_mul] at y
  have p : a+b*δ ≤ 2*a := by
    rw [←w,mul_assoc]
    linarith [mul_le_mul_of_nonneg_left e a₀]
  apply raise _ p
  rw [Cap,Complex.ofReal_add,add_smul]
  convert y using 1
  abel

lemma suppress (l : Cap (A-(b:ℂ) • K) a)
    (h : Cap (K-(multiplierAt C:ℂ) • B) δ)
    (k : B.PosSemidef) (a₀ : 0 ≤ a) (t₀ : 0 ≤ t) (w : a*t = b) (e : t*δ ≤ 1) :
    Cap (Resolvent.low B (knob t C) * A * Resolvent.low B (knob t C)) (2*a) := by
  exact Resolvent.cost k (knob_nonneg t₀ _) (by positivity)
    (by rw [←w,knob]; ring) (propagate l h a₀ t₀ w e)

end Gibbs.JumpPatch
