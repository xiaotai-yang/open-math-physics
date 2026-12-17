import Gibbs.Open3.Divided

/-! # An upper bound for separated small values -/
noncomputable section
open Real Metric Filter Finset
open scoped Topology Classical
namespace Gibbs.Open3.Interpolation
variable {f : ℂ → ℂ} {K Y B M D A L Γ δ x y : ℝ} {z : ℂ} {I : Finset ℝ} {n : ℕ}

def Spaced (δ : ℝ) (I : Finset ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → δ ≤ |x-y|

lemma Spaced.mono {P : Finset ℝ} (h : Spaced δ I) (e : P ⊆ I) : Spaced δ P :=
  fun _ i _ j => h _ (e i) _ (e j)

lemma amplification (k : 0 < K) (p : 0 < δ) (q : 4*K ≤ δ*D) (d : 1 ≤ D)
    (h : DifferentiableOn ℂ f (closedBall 0 (3*K)))
    (a : ∀ z : ℂ, ‖z‖ = 3*K → ‖f z‖ ≤ M) (w : Y ≤ ‖f K‖)
    (l : ∀ x ∈ I, |x| ≤ K/4) (b : ∀ x ∈ I, ‖f x‖ ≤ B)
    (t : Spaced δ I) (c : B*D^I.card ≤ Y/8) :
    (4/3 : ℝ)^I.card * Y ≤ M := by
  induction I using Finset.induction_on generalizing f Y B with
  | empty => simpa using w.trans (at_endpoint k h a)
  | @insert x I i ih =>
    have j := mem_insert_self x I
    have z := l x j
    have b₀ := b x j
    have y := w.trans (at_endpoint k h a)
    have m : ‖f x‖ ≤ Y/8 :=
      b₀.trans ((le_mul_of_one_le_right ((norm_nonneg _).trans b₀) (one_le_pow₀ d)).trans c)
    have e : I ⊆ insert x I := subset_insert _ _
    rw [card_insert_of_notMem i,pow_succ] at c ⊢
    rw [mul_assoc]
    refine ih (remove_diff k z h) (fun _ r => remove_bound k z r (a _ r) (by linarith))
      (remove_lower k z w m) (fun y u => l y (e u)) (B := B*D) ?_ (t.mono e) ?_
    · intro r u
      have g := t r (e u) x j (fun f => i (f ▸ u))
      exact remove_small k p q g b₀ (b r (e u))
    have v : 0 ≤ Y := by linarith [norm_nonneg (f x)]
    linarith

def count (L : ℝ) := ⌈12*L⌉₊

lemma count_le (l : 1 ≤ L) : (count L:ℝ) ≤ 13*L := by
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ 12*L)
  unfold count
  linarith

lemma too_many (l : 1 ≤ L) (Γ : ℝ) :
    exp (Γ+L) < (4/3 : ℝ)^(count L) * exp (Γ-L) := by
  have h : 1/4 ≤ log (4/3) := by
    have v := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
    norm_num at v
    linarith
  have v : 12*L ≤ (count L:ℝ) := Nat.le_ceil _
  rw [← Real.log_lt_log_iff (exp_pos _) (by positivity),log_mul (by positivity)
    (exp_pos _).ne',log_exp,log_exp,log_pow]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (count L))]

theorem sparse (k : 0 < K) (p : 0 < δ) (q : 4*K ≤ δ*D) (d : 1 ≤ D)
    (l : 1 ≤ L) (c : exp A * D^(count L) ≤ exp (Γ-L)/8)
    (h : ∀ z : ℂ, ‖z‖ ≤ 3*K → DifferentiableAt ℂ f z)
    (a : ∀ z : ℂ, ‖z‖ ≤ 3*K → ‖f z‖ ≤ exp (Γ+L)) (w : exp (Γ-L) ≤ ‖f K‖)
    (r : ∀ x ∈ I, |x| ≤ K/4) (b : ∀ x ∈ I, ‖f x‖ ≤ exp A)
    (t : Spaced δ I) : I.card ≠ count L := by
  have h' : DifferentiableOn ℂ f (closedBall 0 (3*K)) :=
    fun z j => (h z (mem_closedBall_zero_iff.mp j)).differentiableWithinAt
  intro e
  have v := amplification k p q d h' (fun z j => a z j.le) w r b t (by rwa [e])
  rw [e] at v
  exact (too_many l Γ).not_ge v

end Gibbs.Open3.Interpolation
