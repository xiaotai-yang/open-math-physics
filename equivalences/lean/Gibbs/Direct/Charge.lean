import Gibbs.Direct.Smooth
import Gibbs.Direct.Overlap

/-! # The input identity for each site and for their sum -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}
variable {η : ℝ} {L : Op (Block H)}
variable {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
  {U₀ : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)}
  {M : ℕ} {z : Site d} {C D₀ e : ℝ} {E : ℕ → ℝ}

def charged (H : Sample d) (U : Op (Block H × G.V H.sites))
    (L : Op (Block H)) (z : Site d) (s : ℕ) (b : ℝ) : Op (Block H × G.V H.sites) :=
  lift U (penalty H (boxAt H.sites z s) L b)

lemma Frame.identity (f : Frame w U₀ (reference H) τ C c) (t : Readout w U₀ τ z L)
    (k : VectorState (Parent.idOp _) (Parent.idOp _) Z ω) (s : ℕ) (b : ℝ) :
    wt (input U₀ f.unit ω τ) (charged (G := G) H U₀ L z s b) =
      wt (input U₀ f.unit ω τ) (miss w H.sites {z}) -
      b * Rows.patch H.energy (boxAt H.sites z s) Z := by
  have u := lift_mean f.unit ω τ (penalty H (boxAt H.sites z s) L b)
  have v := (Patch.Slice.mean t ω).trans
    (input_mean f.unit ω τ (miss w H.sites {z})).symm
  exact u.trans ((wt_penalty k L _ b).trans
    (congrArg (fun x : ℂ => x.re - b * Rows.patch H.energy (boxAt H.sites z s) Z) v))

lemma Frame.sum_identity (f : Frame w U₀ (reference H) τ C c)
    {D : H.sites → Op (Block H)} (t : ∀ x : H.sites, Readout w U₀ τ x.val (D x))
    (k : VectorState (Parent.idOp _) (Parent.idOp _) Z ω) (s : ℕ) (b : ℝ) :
    ∑ x : H.sites, wt (input U₀ f.unit ω τ) (charged (G := G) H U₀ (D x) x.val s b) =
      losses w (Λ := H.sites) (input U₀ f.unit ω τ) -
        b * ∑ x : H.sites, Rows.patch H.energy (boxAt H.sites x.val s) Z := by
  refine (sum_congr rfl fun x _ => f.identity (t x) k s b).trans ?_
  rw [sum_sub_distrib,←Finset.mul_sum,losses,sum_coe_sort H.sites
    (fun x => wt (input U₀ f.unit ω τ) (miss w H.sites {x}))]
  rfl

end Direct
end Gibbs
