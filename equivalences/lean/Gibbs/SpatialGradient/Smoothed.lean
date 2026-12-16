import Gibbs.LocalAverage.Overlap

/-! # Two commutators on a block cost the square of its mean kernel -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}
open LocalAverage
variable {k : Kernel d} {f : Site d → Op H.Space} {σ : State H.Space}
variable {η : ℝ}

lemma distributed (r : ℕ) (a : ℝ) (f : Site d → ℝ) (x : Site d) :
    av r (fun y => f y * a) x = av r f x * a := by
  rw [av,av,←Finset.sum_mul,div_mul_eq_mul_div]

lemma Profile.single (h : Profile F s k C M) (m : H ∈ F) (p : Probe H s η f)
    (i : H.sites) (j : Axis) (t : ℝ) (x : Site d) (r : ℕ) :
    ‖brack (block r f x) (spin H i j t)‖ ≤ C*(k.mean r).entry i.val x*exp |t| := by
  rw [left]
  apply (norm_block _ _ _).trans
  apply (LocalAverage.mono (g:=fun y => C*k.entry i.val y*exp |t|)
    fun y _ => h.one H m i j t y _ (p.support y) (p.small y)).trans_eq
  rw [distributed,LocalAverage.mul]
  rfl

lemma Profile.mixed (h : Profile F s k C M) (m : H ∈ F) (p : Probe H s η f)
    (i : H.sites) (j : Axis) (t : ℝ) (x y : Site d) (r : ℕ) :
    ‖brack (f y) (brack (block r f x) (spin H i j t))‖ ≤
      M*(k.entry i.val y*(k.mean r).entry i.val x)*exp |t| := by
  rw [left,right]
  apply (norm_block _ _ _).trans
  apply (LocalAverage.mono (g:=fun z => M*(k.entry i.val y*k.entry i.val z)*exp |t|)
    fun z _ => h.two H m i j t y z _ _ (p.support y) (p.small y) (p.support z) (p.small z)).trans_eq
  rw [distributed,LocalAverage.mul,LocalAverage.mul]
  rfl

lemma Profile.double (h : Profile F s k C M) (m : H ∈ F) (p : Probe H s η f)
    (i : H.sites) (j : Axis) (t : ℝ) (x : Site d) (r : ℕ) :
    ‖brack (block r f x) (brack (block r f x) (spin H i j t))‖ ≤
      M*(k.mean r).entry i.val x^2*exp |t| := by
  rw [left]
  apply (norm_block _ _ _).trans
  apply (LocalAverage.mono (g:=fun y => M*(k.entry i.val y*(k.mean r).entry i.val x)*exp |t|)
    fun y _ => h.mixed m p i j t x y r).trans_eq
  rw [distributed,LocalAverage.mul,distributed,sq]
  rfl

end Gibbs.SpatialGradient
