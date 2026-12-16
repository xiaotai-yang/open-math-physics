import Gibbs.Recovery.Terms

/-!
# A profile charged only to terms touching the observed end

Each term has an anchor in its support. Sum exponential profiles from
the anchors of the source terms. An extra unit source ensures strict
positivity even when every crossing vanishes.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}
namespace Expansion
variable (p : Expansion Λ H S R)

def source (I : Region d) (S : Finset (Region d)) :=
  univ.filter fun i : Label S => ¬Disjoint (backing i) I
def exitSet (Q : Region d) (S : Finset (Region d)) :=
  univ.filter fun i : Label S => ¬backing i ⊆ Q

lemma mem_source {i : Label S} : i ∈ source I S ↔ ¬Disjoint (backing i) I :=
  mem_filter.trans (and_iff_right (mem_univ _))
lemma mem_exit {i : Label S} : i ∈ exitSet Q S ↔ ¬backing i ⊆ Q :=
  mem_filter.trans (and_iff_right (mem_univ _))

def anchor (i : Label S) : Site d := (p.nonempty i).choose

lemma anchor_mem (i : Label S) : p.anchor i ∈ backing i := (p.nonempty i).choose_spec

lemma near_source {i : Label S} (m : i ∈ source I S) : p.anchor i ∈ hood Λ I R := by
  obtain ⟨x,hx,h⟩ := not_disjoint_iff.mp (mem_source.mp m)
  exact mem_hood.mpr ⟨p.contained i (p.anchor_mem i), x,h,p.size i _ hx _ (p.anchor_mem i)⟩

lemma overlap {i j : Label S} (m : ¬Disjoint (backing i) (backing j)) :
    Near (R+R) (p.anchor i) (p.anchor j) := by
  obtain ⟨x,h,k⟩ := not_disjoint_iff.mp m
  exact (p.size i _ (p.anchor_mem i) x h).trans (p.size j x k _ (p.anchor_mem j))

def toll (H : Interaction d) (i : Label S) := ‖H (backing i)‖
def fall (x y : Site d) := decay 1 (singleton_nonempty x) y

def sourceMass (H : Interaction d) (I : Region d) (S : Finset (Region d)) :=
  ∑ j ∈ source I S, toll H j

def profile (h : I.Nonempty) (y : Site d) :=
  fall h.choose y + ∑ j ∈ source I S, toll H j * fall (p.anchor j) y

def weight (h : I.Nonempty) (i : Label S) :=
  (if i ∈ source I S then 1 else 0) + p.profile h (p.anchor i)

variable {x y : Site d} {r : ℕ} (h : I.Nonempty)

lemma fall_pos (x y : Site d) : 0 < fall x y := decay_pos _ _ _
lemma fall_ratio (z : Site d) (k : Near r x y) : fall z y ≤ exp r * fall z x := by
  simpa only [one_mul] using decay_ratio (by norm_num : (0:ℝ) ≤ 1) (singleton_nonempty z) k

lemma profile_pos (y : Site d) : 0 < p.profile h y :=
  add_pos_of_pos_of_nonneg (fall_pos _ _) (sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (fall_pos _ _).le)

lemma weight_pos (i : Label S) : 0 < p.weight h i := by
  unfold weight
  exact add_pos_of_nonneg_of_pos (by split <;> norm_num) (p.profile_pos _ _)

lemma weight_source {i : Label S} (m : i ∈ source I S) : 1 ≤ p.weight h i := by
  rw [weight,if_pos m]
  exact le_add_of_nonneg_right (p.profile_pos _ _).le

lemma weight_a (i : Label S) : p.profile h (p.anchor i) ≤ p.weight h i :=
  le_add_of_nonneg_left (by split <;> norm_num)

lemma ratio (k : Near r x y) : p.profile h y ≤ exp r * p.profile h x := by
  rw [profile,profile,mul_add,Finset.mul_sum]
  refine add_le_add (fall_ratio _ k) (sum_le_sum fun j _ => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fall_ratio _ k) (norm_nonneg _)

end Expansion
end Gibbs.Recovery
