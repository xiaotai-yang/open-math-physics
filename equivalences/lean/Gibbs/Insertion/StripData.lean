import Gibbs.Insertion.Instant

/-! # Spatial hypotheses for the one-insertion estimate -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



structure Adequate (d n R : ℕ) (J ε ρ M β : ℝ) : Prop where
  pos : 0 < M
  gain : 0 < β
  top : ∀ t ∈ band, height M β (rim t) ≤ 2
  loss_le : loss d R n ε ≤ spread β ρ
  slope : 4*multiplier d R*J*vol d (n^4) ≤ β*M/4

def Holds (F : Op (Bits Λ) →L[ℂ] ℂ) (H : Op (Bits Λ)) (n : ℕ)
    (M β K : ℝ) := 0 ≤ K ∧ ∀ t ∈ band,
      Bound (F.comp (run H (t:ℂ))) (n^4) K (height M β (rim t))

lemma shifted_real (o : Holds F H n M β K)
    (g : Control H n R J ε ρ) (v : Adequate d n R J ε ρ M β)
    (i : X ⊆ Λ) (h : Supported X A) :
    Shifted (fun z => F (run H z A)) M β ρ (K*‖A‖) (size Λ X (n^4)) := by
  intro z j t
  have k := (height_one v.pos v.gain (rim_range j).1)
  have b := g.shift (o.2 _ j) o.1 (zero_le_one.trans k) (v.top _ j) t
  have a := (b.raise (add_le_add le_rfl v.loss_le) le_rfl o.1) X i A h
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,←run_add,
    vertical,Complex.re_add_im,mul_right_comm] at a
  exact a

lemma rate_by_size (g : Control H n R J ε ρ) (v : Adequate d n R J ε ρ M β)
    (i : X ⊆ Λ) :
    4*multiplier d R*J*X.card ≤ β*M*size Λ X (n^4)/4 := by
  have w := size_pos Λ X (n^4)
  have p := multiplier_pos d R
  have t := g.nonneg
  apply (mul_le_mul_of_nonneg_left (card_cost i (n^4)) (by positivity)).trans
  linarith [mul_le_mul_of_nonneg_right v.slope w.le]

end Gibbs.Insertion

