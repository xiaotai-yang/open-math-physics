import Gibbs.Direct.Readout

/-! # Pulling a state back through the preparation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}
open Remote
variable {τ : State κ} {X Y : Op (μ × κ)} {η : State (G.V Λ)}
  {P₀ Q₀ : Op (D.V Λ × G.V Λ)}
variable {w : Vacuum (D.pair G)} {C : ℝ} {z : Site d}

def input (U : Op (μ × κ)) (u : U ∈ unitary _) (ρ : State μ) (τ : State κ) :=
  (ρ.prod τ).conjBy (show Uᴴ ∈ unitary _ from Unitary.star_mem u)

lemma input_mean (u : X ∈ unitary _) (ρ : State μ) (τ : State κ) (A : Op (μ × κ)) :
    (input X u ρ τ).mean A = (ρ.prod τ).mean (act X A) := by
  unfold input
  rw [Patch.state_mean,conjTranspose_conjTranspose]
  rfl

lemma undo_act (u : U ∈ unitary _) (A : Op μ) : back U (act U A) = A := by
  have l : Uᴴ * U = 1 := u.1
  rw [back,act,← Matrix.mul_assoc,← Matrix.mul_assoc,l,one_mul,Matrix.mul_assoc,l,mul_one]

lemma Frame.input_mat (h : Frame w P₀ ω η C c) :
    (input P₀ h.unit ω η).mat = (w.state Λ).mat := by
  change ((ω.prod η).conjBy _).eval id = _
  rw [State.eval_conjBy,conjTranspose_conjTranspose]
  change P₀ᴴ * (ω.prod η).mat * P₀ = _
  rw [State.prod_mat,←h.out]
  exact undo_act h.unit _

lemma Frame.read_zero (h : Frame w P₀ ω η C c) (a : Readout w P₀ η z L) :
    wt ω L = 0 := by
  unfold wt
  rw [Patch.Slice.mean a,←input_mean h.unit,State.mean,h.input_mat]
  change ((w.state Λ).mean (miss w Λ {z})).re = 0
  rw [miss,State.mean_diff,State.mean_one,pass_hit,sub_self,Complex.zero_re]

lemma Frame.input_overlap (h : Frame w P₀ ω η C c) (σ : State (D.V Λ)) :
    wt (input P₀ h.unit σ η) (w.state Λ).mat = wt σ ω.mat := by
  rw [wt,input_mean,h.out,State.prod_mean,hit h.aux,mul_one]
  rfl

end Direct
end Gibbs
