import Gibbs.Twins.Theorem

/-! # Only the original amplitude and modular partners are needed -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Gradient
open CkgGap Ordered Alignment Double Loewner Shift FilteredList Regularization
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S G m : Op μ} {T H : Op κ} {A C : Op ι}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ} {D : Energy ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op κ}

def test (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (A : Op ι) (Y : Matrix μ κ ℂ) := f A * Y - Y * g (D.slide (1/2) A)

lemma partner (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (A : Op ι) (Y : Matrix μ κ ℂ) :
    test D g f A Yᴴ = -(test D f g (flip D A) Y)ᴴ := by
  have e : D.slide (1/2) (flip D A) = Aᴴ := by
    rw [←conjTranspose_conjTranspose (D.slide _ _),←FilteredList.flip,FilteredList.involutive]
  rw [test,test,e,FilteredList.flip,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    ←Matrix.star_eq_conjTranspose (g _),←Matrix.star_eq_conjTranspose (f _),
    ←map_star,←map_star,Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose,neg_sub]

lemma moves (D : Energy ι) (A : Op ι) (s t : ℝ) :
    flip D (move D A s t) = move D (flip D A) (-s) t := by
  rw [FilteredList.flip,FilteredList.flip,slide_move,move_adj,Energy.slide_star,move,move,slide_add,neg_add_rev]

def Control (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (A : Op ι) (a : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ 1 → ∀ t, matHsNorm (test D f g (move D A s t) Y) ≤ a*exp (π*|t|)

lemma Control.flip (h : Control D f g Y (FilteredList.flip D A) a) :
    Control D g f Yᴴ A a := by
  intro s k t
  rw [partner,moves,←flat_norm,show flat (-((test _ _ _ _ _)ᴴ)) =
    -flat ((test _ _ _ _ _)ᴴ) from rfl,norm_neg,flat_norm,matHsNorm_conjTranspose]
  exact h (-s) (by rwa [abs_neg]) t

end Gibbs.Gradient
