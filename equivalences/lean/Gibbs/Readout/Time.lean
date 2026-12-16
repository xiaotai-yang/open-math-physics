import Gibbs.Readout.Local
import Gibbs.Propagation.Theorem
import Gibbs.Interior.Vacuum

/-! # Choose the running time and the first ball independently of the sample -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

structure Ready (F : Family d) (n r : ℕ) (t ε : ℝ) : Prop where
  time : 0 ≤ t
  gap : ∀ H ∈ F, ∃ γ, GapAt H.sampler H.target γ ∧ exp (-γ*t) ≤ ε
  bounds : ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites), I.Nonempty → I.card ≤ n →
    (Window.full (S:=H) r i).Motion t ε ∧ (Window.full (S:=H) r i).Truncates t ε

lemma small (c C : ℝ) (g : 0 < c) (p : 0 < C) (n : ℕ) (h : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, k ≤ n → C*(k:ℝ)*exp (-c*r) ≤ ε := by
  obtain ⟨r,j⟩ := exp_eventually_small (show 0 < C*n+1 by positivity) g h
  filter_upwards [eventually_ge_atTop r] with l u k v
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) p.le).trans
    (le_add_of_nonneg_right zero_le_one)) (exp_nonneg _)).trans (j l u)

theorem ready (u : Bounds F R J) (g : Gap F) (n : ℕ) (e : 0 < ε) :
    ∃ r t, Ready F n r t ε := by
  obtain ⟨γ,p,k⟩ := g
  obtain ⟨w⟩ := kinetics_exist d R u.nonneg
  have h := w.a_pos
  have l := w.C_pos
  have m := w.W_pos
  have z := runTime_pos w
  obtain ⟨K,q,v⟩ := decay_sum d (half_pos h)
  obtain ⟨L,q',v'⟩ := localized_tail d h
  obtain ⟨M,y⟩ := exp_eventually_small zero_lt_one (mul_pos p z) e
  obtain ⟨r,r₁,r₂,r₃⟩ := ((eventually_ge_atTop M).and
    ((small (w.a/8) (24*(w.C+w.W)*K) (by positivity) (by positivity) n e).and
    (small (w.a/8) (8*L) (by positivity) (by positivity) n e))).exists
  have t : 0 ≤ runTime w * r := by positivity
  refine ⟨r,_,⟨t,fun H b => ⟨γ,k H b,?_⟩,?_⟩⟩
  · simpa only [one_mul,neg_mul,mul_assoc] using y r r₁
  intro H a I i o b
  let W := Window.full (S:=H) r i
  have a₁ := W.motion w (u.range H a) (u.incident H a) o t q.le (v o H.sites)
  have a₂ := W.truncation w (u.range H a) (u.incident H a) o t q'.le
    (fun hb loc => v' o hb loc r)
  rw [propagation_at_time] at a₁ a₂
  constructor
  · exact fun E A => (a₁ E A).trans (mul_le_mul_of_nonneg_right (r₂ _ b) (norm_nonneg _))
  intro A
  obtain ⟨B,b₁⟩ := a₂ A
  exact ⟨B,b₁.trans (mul_le_mul_of_nonneg_right (r₃ _ b) (norm_nonneg _))⟩

end Gibbs.Readout
