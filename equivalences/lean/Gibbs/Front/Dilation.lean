import Gibbs.Front.LightCone

/-! # Lower the spatial exponent to permit a half-rate time envelope -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {p q : Index d} {V : Finset (Index d)} {Y : Index d → Op μ}
open scoped Classical

def reduce (a v : ℝ) := a/(1+8*v)

lemma reduced (j : 0 < a) (l : 0 ≤ v) :
    0 < reduce a v ∧ reduce a v ≤ a ∧ reduce a v+8*v*reduce a v = a := by
  have k : 0 < 1+8*v := by positivity
  exact ⟨div_pos j k,div_le_self j.le (by linarith),by
    rw [←one_add_mul,reduce,mul_div_cancel₀ _ k.ne']⟩

lemma speed_cut (j : 0 < a) (l : 0 ≤ v) (h : I.Nonempty) (p : Index d)
    (y : 0 ≤ u) {z : ℝ} (s : z ≤ 16*weight a h p * exp (4*v*u))
    (k : z ≤ 4*exp (-(5*a)*p.2)) :
    z ≤ 16*weight (reduce a v) h p * exp (u/2) := by
  let b := reduce a v
  let x := (radius h p.1:ℝ)
  have r : 0 ≤ (p.2:ℝ) := Nat.cast_nonneg _
  obtain ⟨_,w,e⟩ := reduced j l
  have m := mul_le_mul_of_nonneg_right w r
  rcases le_total (b*x) (u/2) with f|f
  · apply k.trans
    rw [mul_assoc,weight,decay,←exp_add,←exp_add]
    apply mul_le_mul (by norm_num) (exp_le_exp.mpr ?_) (exp_nonneg _) (by norm_num)
    unfold b x at f
    linarith only [f,m,mul_nonneg j.le r]
  apply s.trans
  rw [mul_assoc 16,mul_assoc 16]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ 16 by norm_num)
  simp only [weight,decay,←exp_add,exp_le_exp]
  have o := congrArg (fun z => z*x) e
  have g := mul_le_mul_of_nonneg_left f l
  dsimp only [b,x] at o g
  linarith only [m,g,o,y]

end Gibbs.Front
