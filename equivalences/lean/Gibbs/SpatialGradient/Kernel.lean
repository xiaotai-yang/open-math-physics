import Gibbs.SpatialGradient.Second

/-! # Normalize the spatial kernel on the entire lattice -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}

structure Kernel (d : ℕ) where
  entry : Site d → Site d → ℝ
  nonneg : ∀ x y, 0 ≤ entry x y
  row : ∀ x Q, ∑ y ∈ Q, entry x y ≤ 1
  column : ∀ y Q, ∑ x ∈ Q, entry x y ≤ 1

lemma normalized (d : ℕ) (p : 0 < a) :
    ∃ (k : Kernel d) (M : ℝ), 0 < M ∧ ∀ x y, decayAt a x y = M*k.entry x y := by
  obtain ⟨M,m,t⟩ := decay_sum d (half_pos p)
  have b (x : Site d) (Q : Region d) : ∑ y ∈ Q, decayAt a x y/M ≤ 1 := by
    rw [←Finset.sum_div,div_le_iff₀ m,one_mul]
    simpa only [card_singleton,Nat.cast_one,mul_one] using t (singleton_nonempty x) Q
  refine ⟨⟨fun x y => decayAt a x y / M,fun _ _ => div_nonneg (exp_nonneg _) m.le,b,?_⟩,
    M,m,?_⟩
  · intro y Q
    simpa only [decayAt,fun x => Weight.symm y x] using b y Q
  intro x y
  exact (mul_div_cancel₀ _ m.ne').symm

structure Profile (F : Family d) (s : ℕ) (k : Kernel d) (C M : ℝ) : Prop where
  one : ∀ H ∈ F, ∀ (i : H.sites) (j : Axis) (t : ℝ) (y : Site d) (U : Op H.Space),
    Supported (patch H.sites s y) U → ‖U‖ ≤ 1 →
      ‖brack U (spin H i j t)‖ ≤ C*k.entry i.val y*exp |t|
  two : ∀ H ∈ F, ∀ (i : H.sites) (j : Axis) (t : ℝ) (y z : Site d) (U V : Op H.Space),
    Supported (patch H.sites s y) U → ‖U‖ ≤ 1 →
    Supported (patch H.sites s z) V → ‖V‖ ≤ 1 →
      ‖brack U (brack V (spin H i j t))‖ ≤ M*(k.entry i.val y*k.entry i.val z)*exp |t|

theorem profile (w : Bounds F R J) (s : ℕ) :
    ∃ (k : Kernel d) (C M : ℝ), 0 < C ∧ 0 < M ∧ Profile F s k C M := by
  obtain ⟨C,a,p,q,h⟩ := first w s
  obtain ⟨k,M,u,j⟩ := normalized d q
  refine ⟨k,C*M,2*C*exp (a*s)*M^2,by positivity,by positivity,?_,?_⟩
  · intro H m i l t y U v e
    have g : exp (-a*sep i.val y) ≤ decayAt a i.val y := by
      rw [decayAt,exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [j] at g
    exact ((h H m i l t y U v e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left g p.le) (exp_nonneg _))).trans_eq (by ring)
  intro H m i l t y z U V b c f g
  apply (h.both q p m i l t b c f g).trans_eq
  rw [j,j]
  ring

end Gibbs.SpatialGradient
