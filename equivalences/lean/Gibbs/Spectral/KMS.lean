import Gibbs.Spectral.Change
import Gibbs.Conditioning.Measurement

/-! # Exponential clustering for the square-root pairing -/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Gibbs
variable {d R r : ℕ} {J K γ : ℝ} {F : Family d} {X Y : Region d}

lemma Apart.symm (h : Apart r X Y) : Apart r Y X :=
  fun y b x a k => h x a y b k.symm

lemma Kinetics.balance_time (k : Kinetics d R J) (g : 0 < γ) (p : 0 < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r n : ℕ, 1 ≤ (n:ℝ) → ∃ t : ℝ, 0 ≤ t ∧
      24*k.W*K*n * exp ((4*k.M+1)*t - (k.a/4)*r) + 4*exp (-γ*t) ≤
        C * n * exp (-c*r) := by
  have w := k.W_pos
  have m := k.M_pos
  have a := k.a_pos
  let τ := (k.a/8) / (4*k.M+1)
  have hτ : 0 < τ := by unfold τ; positivity
  let c := min (k.a/8) (γ*τ)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨24*k.W*K+4,c,by positivity,hc,?_⟩
  intro r n h
  refine ⟨τ*r,by positivity,?_⟩
  have u : (4*k.M+1)*τ = k.a/8 := mul_div_cancel₀ _ (by positivity)
  rw [← mul_assoc (4*k.M+1),u,show k.a/8*r - k.a/4*r = -(k.a/8)*r by ring,
    ← mul_assoc (-γ),neg_mul γ τ,add_mul,add_mul]
  have b := exp_weaken (show c ≤ k.a/8 from min_le_left _ _) (Nat.cast_nonneg r)
  have q := exp_weaken (show c ≤ γ*τ from min_le_right _ _) (Nat.cast_nonneg r)
  exact add_le_add (mul_le_mul_of_nonneg_left b (by positivity))
    (mul_le_mul (le_mul_of_one_le_right (by norm_num) h) q (exp_nonneg _) (by positivity))

theorem Gap.kms_clusters (g : Gap F) (b : Regular F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ S ∈ F, ∀ (X Y : Region d) (x : X ⊆ S.sites) (y : Y ⊆ S.sites),
      X.Nonempty → Y.Nonempty → ∀ r : ℕ, Apart r X Y →
      ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
        ‖S.energy.symmetric (localOp y B) (localOp x A) -
          S.target.mean (localOp x A)*S.target.mean (localOp y B)‖ ≤
          C * Y.card * exp (-c*r) * ‖A‖ * ‖B‖ := by
  obtain ⟨γ,hγ,gg⟩ := g
  obtain ⟨R,J,h⟩ := b
  obtain ⟨k⟩ := kinetics_exist d R h.nonneg
  obtain ⟨K,hK,l⟩ := decay_sum d (show 0 < k.a/4 by have := k.a_pos; positivity)
  obtain ⟨C,c,hC,hc,m⟩ := k.balance_time hγ hK
  refine ⟨C,c,hC,hc,?_⟩
  intro S hS X Y x y n j r e A B
  obtain ⟨t,ht,p⟩ := m r Y.card (Nat.one_le_cast.mpr j.card_pos)
  have u := k.kms_correlation (S := S) (h.range S hS) (h.incident S hS) j n e.symm y x Bᴴ A
    ht hK.le (l j S.sites) (gg S hS)
  have q : localOp y Bᴴ = (localOp y B)ᴴ := map_star _ _
  rw [q,S.energy.form_symmetric,S.target.mean_star,Complex.star_def,starRingEnd_self_apply,
    Matrix.l2_opNorm_conjTranspose,mul_comm (S.target.mean (localOp y B))] at u
  rw [mul_right_comm _ ‖A‖]
  exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p (norm_nonneg _))
    (norm_nonneg _))

end Gibbs
