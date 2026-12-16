import Gibbs.Resolvent.Near
import Gibbs.Direct.Scale

/-! # Suppressing a failure with the parent on a buffered patch -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}
variable {d n s r R : ℕ} {Λ I S : Region d} {B G : Layout d} {U V : Op (B.V Λ)}
  {i : I ⊆ Λ} {H : Sample d} {z : Site d} {C J e : ℝ}
open Double CompactChange Rotation
variable {F : Family d} {w : Vacuum ((Layout.data d).pair G)}
  {U₀ : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)}
  {A : Op (Block H)} {C₀ : ℝ}


def scale (d R s : ℕ) (J δ C c : ℝ) :=
  Direct.weight d R J (countAt d s) / budget d s δ C c

def energy (H : Sample d) (z : Site d) (s : ℕ) :=
  Parent.region H.energy (boxAt H.sites z s)

lemma budget_floor (d s : ℕ) (h : 0 ≤ δ) (l : 0 < C) (c : ℝ) :
    exp (-(countAt d s:ℝ)) ≤ budget d s δ C c := by
  have := profile_pos d l c s
  unfold budget
  linarith

lemma scale_pos (d R s : ℕ) (J : ℝ) (h : 0 ≤ δ) (l : 0 < C) (c : ℝ) :
    0 < scale d R s J δ C c :=
  div_pos (exp_pos _) ((exp_pos _).trans_le (budget_floor d s h l c))

lemma scale_bound (d R s : ℕ) (J : ℝ) (h : 0 ≤ δ) (l : 0 < C) (c : ℝ) :
    scale d R s J δ C c ≤ Direct.weight d R J (countAt d s) * exp (countAt d s) := by
  have o := div_le_div_of_nonneg_left
    (show 0 ≤ Direct.weight d R J (countAt d s) from (exp_pos _).le) (exp_pos _) (budget_floor d s h l c)
  rw [exp_neg,div_inv_eq_mul] at o
  exact o

lemma suppress (f : Direct.Frame w U₀ (reference H) τ C c)
    (m : Readout w U₀ τ z A) (j : z ∈ H.sites) (b₀ : Bounds F R J) (u : H ∈ F)
    (p : DoubleAt F 2 6 s δ) (h : Rows.minimum d R J 1 ≤ s) (g : 0 ≤ δ) :
    let T := low (energy H z s) (scale d R s J δ C c)
    Cap (T*A*T) (budget d s δ C c) := by
  have y := (exp_pos _).trans_le (budget_floor d s g f.coeff c)
  exact cost (K:=energy H z s) (b:=Direct.weight d R J (countAt d s)) (Parent.region_psd _ _) (scale_pos d R s J g f.coeff c).le y.le
    (mul_div_cancel₀ _ y.ne') (f.compare m j b₀ u p h)

end Gibbs.Resolvent
