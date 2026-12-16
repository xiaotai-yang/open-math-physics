import Gibbs.Feedback.Loop

/-! # Exact local conservation laws and a positive deficit -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
def D (A B X Y : Op μ) := m (A+B) X Y - m A X Y - m B X Y

theorem positive [Nonempty μ] (p : A.PosDef) (q : B.PosDef) (X : Op μ) :
    0 ≤ D A B X X := by
  unfold D
  linarith [superadd p q X]

lemma polar_scaled (A X Y : Op μ) (t : ℝ) :
    m A (X-(t:ℂ) • Y) (X-(t:ℂ) • Y) =
      m A X X + t^2*m A Y Y - 2*t*m A X Y := by
  rw [m_diff,m_scale,m_scale,sym A _ Y,m_scale]
  ring

lemma polarD (A B X Y : Op μ) (t : ℝ) :
    D A B (X-(t:ℂ) • Y) (X-(t:ℂ) • Y) =
      D A B X X + t^2*D A B Y Y - 2*t*D A B X Y := by
  unfold D
  rw [polar_scaled,polar_scaled,polar_scaled]
  ring

theorem youngD [Nonempty μ] (p : A.PosDef) (q : B.PosDef) (X Y : Op μ) (t : ℝ) :
    2*t*|D A B X Y| ≤ D A B X X + t^2*D A B Y Y := by
  have u := positive p q (X-(t:ℂ) • Y)
  have v := positive p q (X-((-t:ℝ):ℂ) • Y)
  rw [polarD] at u v
  rcases le_total 0 (D A B X Y) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

lemma young (A X Y : Op μ) (t : ℝ) :
    2*t*|m A X Y| ≤ m A X X + t^2*m A Y Y := by
  have u := m_pos A (X-(t:ℂ) • Y)
  have v := m_pos A (X-((-t:ℝ):ℂ) • Y)
  rw [polar_scaled] at u v
  rcases le_total 0 (m A X Y) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

def loss (A B Y Z : Op μ) := m A Y Y - m B Z Z

def change (A B X Y Z : Op μ) := m A Y X - m B Z X

lemma balance (h : Merge A B L M) (g : Z = L Y + M W) :
    loss A B Y Z - loss A B Z W =
      m A (Y-Z) (Y-Z) + m B (W-Z) (W-Z) + 2*D A B Z Z := by
  have k := h.mix Z Y W
  rw [←g,sym A,sym B] at k
  unfold loss D
  rw [m_diff,m_diff]
  linarith

lemma telescope (h : Merge A B L M) (g : Z = L Y + M W) (X : Op μ) :
    change A B X Y Z = D A B Z X + change A B X Z W := by
  have k := h.mix X Y W
  rw [←g,sym,sym A,sym B] at k
  unfold change D
  linarith

end Gibbs.Feedback
