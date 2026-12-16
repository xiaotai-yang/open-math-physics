import Gibbs.FinitePatch.Action

/-! # Quantitative bounds for the remainder and each coefficient -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}
variable {B : Bins r ε} {a u z : ℝ}
variable {E : Aug H G} {η : ℝ}


lemma lift_bound (G : Layout d) (h : Tiny (Layout.data d) x p a M) :
    Tiny (double G) x p a (lift H G M) := Moment.left (plus G) h

lemma scaled (h : Tiny (double G) x p a E) (q : 0 ≤ t) :
    Tiny (double G) x p (t*a) ((t:ℂ) • E) := by
  have k := Moment.scale h (t:ℂ)
  rwa [Complex.norm_real,Real.norm_of_nonneg q] at k

lemma correction_bound (h : JumpPatch.Splits w H W x s p t η E)
    (f : Fine F p C δ B) (i : H ∈ F) (q : 0 ≤ t) (l : 0 ≤ δ) :
    Tiny (double G) x p (η+t*(3*η*(δ*loss d s p))) (correction B E t x s) :=
  Moment.add h.small (scaled (H:=H)
    (Moment.product h.small (lift_bound G (bound f i x s l))) q)

lemma coeff_bound (h : JumpPatch.Splits w H W x s p t η E)
    (f : Fine F p C δ B) (i : H ∈ F) (q : 0 ≤ t)
    {y : H.sites} (g : y ∈ window H x s) (a : Axis) (u : ℝ) :
    Tiny (double G) x p (t*(3*η*(C*drift s p))) (coeff E t y a u) :=
  scaled (H:=H) (Moment.product h.small
    (lift_bound G (Moment.star (Moment.move (f.start i y a u) (close g))))) q

end Gibbs.FinitePatch
