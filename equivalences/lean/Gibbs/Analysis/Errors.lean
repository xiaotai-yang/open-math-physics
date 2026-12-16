import Gibbs.Double.Cost

/-! # A common calculus for errors at a fixed scale -/
noncomputable section
open Real
namespace Gibbs

/-- A power of the input error plus an exponentially small remainder. -/
def DecayAt (p : ℕ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℕ, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    u s b ≤ C * (b^p + exp (-c*s))

namespace DecayAt
variable {p q : ℕ} {u v : ℕ → ℝ → ℝ}

lemma dominate (h : DecayAt p u)
    (w : ∀ s b, 0 ≤ b → b ≤ 1 → v s b ≤ u s b) : DecayAt p v := by
  obtain ⟨C,c,x,y,t⟩ := h
  exact ⟨C,c,x,y,fun s b i j => (w s b i j).trans (t s b i j)⟩

lemma power (p : ℕ) : DecayAt p (fun _ b => b^p) :=
  ⟨1,1,one_pos,one_pos,fun _ _ _ _ => by rw [one_mul];exact le_add_of_nonneg_right (by positivity)⟩

lemma exponential (p : ℕ) {c : ℝ} (h : 0 < c) (m : ℕ) (a : 1 ≤ m) :
    DecayAt p (fun s _ => exp (-c*((m*s : ℕ):ℝ))) := by
  refine ⟨1,c,one_pos,h,fun s b i _ => ?_⟩
  rw [one_mul]
  apply le_add_of_nonneg_of_le (pow_nonneg i p)
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ a)) (neg_nonpos.mpr h.le)

lemma weaken (h : DecayAt p u) (w : q ≤ p) : DecayAt q u := by
  obtain ⟨C,c,x,y,t⟩ := h
  refine ⟨C,c,x,y,fun s b i j => (t s b i j).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_of_le_one i j w) _) x.le

lemma scale (h : DecayAt p u) {K : ℝ} (k : 0 < K) :
    DecayAt p (fun s b => K * u s b) := by
  obtain ⟨C,c,x,y,t⟩ := h
  refine ⟨K*C,c,by positivity,y,fun s b i j => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (t s b i j) k.le

lemma add (h : DecayAt p u) (g : DecayAt p v) : DecayAt p (fun s b => u s b + v s b) := by
  obtain ⟨C,c,x,y,t⟩ := h
  obtain ⟨D,d,e,f,z⟩ := g
  refine ⟨C+D,min c d,by positivity,lt_min y f,fun s b i j => ?_⟩
  rw [add_mul]
  refine (add_le_add (t s b i j) (z s b i j)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_right (exp_weaken (min_le_left c d) (Nat.cast_nonneg s)) _) x.le
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_right (exp_weaken (min_le_right c d) (Nat.cast_nonneg s)) _) e.le

end DecayAt
end Gibbs
