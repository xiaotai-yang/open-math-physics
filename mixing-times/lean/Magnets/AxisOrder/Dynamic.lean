import Magnets.AxisOrder.Motion

/-! # Turn a small probability of balance into a slow mode -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

variable {D : Energy (Bits Λ)} {r : Anisotropy} {a : Site d} {n : ℕ} {Q : Region d}

variable {s s' : Bits Λ} {W : Region d} {ε : ℝ}
open Contour

variable {F : Family d} {v : ℝ}

lemma budget_exp (j : 0 ≤ J) (b : J ≤ t) (w : 1 ≤ t) (r : (Q.card:ℝ) ≤ exp t) :
    2 * (J * Q.card) ≤ exp (3*t) ∧ 2 ≤ exp (3*t) := by
  have a : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have k : J ≤ exp t := by linarith [add_one_le_exp t]
  constructor
  · rw [show 3*t = t+(t+t) by ring,exp_add,exp_add]
    exact mul_le_mul a (mul_le_mul k r (by positivity) (by positivity)) (by positivity) (by positivity)
  exact a.trans (exp_le_exp.mpr (by linarith))

lemma tested (S : Sample d) [Nonempty S.sites] (f : RangeOn S.sites S.D R)
    (b : Incident S.sites S.D J) (l : Q ⊆ S.sites) (u : 4*(2*R+1)^d ≤ Q.card)
    (o : 2 * (J * Q.card) ≤ exp (3*t)) (y : 2 ≤ exp (3*t))
    (r : centralMass S.energy Q ≤ exp (-(2*v+6)*t)) :
    Barrier.Tests S (majority S.sites Q) (exp (-v*t)) := by
  have k : Barrier.size S.energy (window S.sites Q) ≤ exp (-(v+3)*t) := by
    apply le_of_sq_le_sq _ (exp_nonneg _)
    rw [window_size,sq,←exp_add]
    exact r.trans_eq (by ring_nf)
  have e : exp (3*t) * exp (-(v+3)*t) = exp (-v*t) := by rw [←exp_add]; ring_nf
  constructor
  · exact (ham_size S.energy_mat f b l u).trans
      ((mul_le_mul o k (Barrier.size_nn _ _) (exp_nonneg _)).trans_eq e)
  intro i j
  have h : 1 ≤ (2*R+1)^d := Nat.one_le_pow d _ (by omega)
  have x : 4*({i.val} : Region d).card ≤ Q.card := by rw [card_singleton]; omega
  have p : Supported {i.val} (onsite S.sites (i,j)) :=
    Supported.of_local (singleton_subset_iff.mpr i.property) (renameOp (readBit i.val) (pauli j))
  apply (move_size S.energy l p x).trans
  rw [onsite_norm,mul_one]
  exact (mul_le_mul y k (Barrier.size_nn _ _) (exp_nonneg _)).trans_eq e

theorem dynamic (w : Bounds F R J) :
    ∃ a u : ℝ, 0 < a ∧ 1 ≤ u ∧ ∀ S ∈ F, ∀ [Nonempty S.sites],
    ∀ {Q : Region d}, Q.Nonempty → Q ⊆ S.sites → 4*(2*R+1)^d ≤ Q.card →
    S.target.mean (majority S.sites Q) = 0 →
    ∀ t ≥ u, (Q.card:ℝ) ≤ exp t → centralMass S.energy Q ≤ exp (-a*t) →
    Lower S (exp t) := by
  obtain ⟨a,u,y,p,h⟩ := Barrier.slow w
  refine ⟨2*a+6,max u J,by positivity,p.trans (le_max_left _ _),?_⟩
  intro S s ns Q k l m i t e g r
  obtain ⟨z,c⟩ := max_le_iff.mp e
  have n := p.trans z
  obtain ⟨o,v⟩ := budget_exp w.nonneg c n g
  have j : centralMass S.energy Q ≤ 1/2 := by
    apply r.trans
    rw [neg_mul,exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [add_one_le_exp ((2*a+6)*t),mul_pos y (zero_lt_one.trans_le n)]
  exact h S s k l _ (majority_supported l) (majority_norm _ _) i
    (le_trans (by linarith only [j]) (majority_spread S.energy Q)) t z g
    (tested S (w.range S s) (w.incident S s) l m o v r)

end AxisOrder
end Magnets
