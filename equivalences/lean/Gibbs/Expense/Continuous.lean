import Gibbs.Expense.Memory
import Gibbs.Decay.Energy

/-! # Continuity of the total probability of failed tests -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Expense
open Direct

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
variable {D : H.sites → Op (Block H)}

omit [DecidableEq μ] in
lemma vec_cont : Continuous (Alignment.vec : Op μ → Ket (μ × μ)) := by
  let f : Op μ →ₗ[ℂ] Ket (μ × μ) :=
    { toFun := Alignment.vec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact f.continuous_of_finiteDimensional

lemma count_cont (H : Sample d) (D : H.sites → Op (Block H)) :
    Continuous (count H D) := by
  unfold count
  refine continuous_finset_sum _ fun i _ => ?_
  have v := vec_cont (μ := H.Space)
  exact Complex.continuous_re.comp (v.matrix_conjTranspose.matrix_mul
    ((continuous_const (y := D i)).matrix_mul v)).matrix_trace

omit [DecidableEq κ] in
lemma failures_cont (H : Sample d) (D : H.sites → Op (Block H)) :
    Continuous (fun Y : Op (H.Space × κ) => failures H D Y) := by
  unfold failures
  exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    (count_cont H D).comp (blockMap _ _).continuous

end Gibbs.Expense
