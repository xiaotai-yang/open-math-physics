import Gibbs.Open3.Crossing
import Gibbs.Dilute.Paths

/-!
# A mixing estimate for signed optional labels

The cost of a joint selection is charged once to each label of the
union. Controlling the entire tilted absolute sum avoids any degree
bound on the enlarged footprints of the large defects.
-/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U V : Finset α}
  {X Y : α → Prop} {w v : Finset α → ℝ}
  {a b c d l r i j : Finset α → ℂ} {z p m : α → ℝ}
open Real

namespace Signed
variable {t K : ℝ}

def mass (m : α → ℝ) (U : Finset α) := ∑ x ∈ U, m x
def tilted (m : α → ℝ) (w : Finset α → ℝ) (U : Finset α) :=
  exp (mass m U) * |w U|
def magnitude (w : Finset α → ℝ) (U : Finset α) := |w U|

lemma mass_union (g : ∀ x ∈ S, 0 ≤ m x) (u : U ∪ V ⊆ S) :
    mass m (U ∪ V) ≤ mass m U + mass m V := by
  have z : 0 ≤ ∑ x ∈ U ∩ V, m x := sum_nonneg fun _ i =>
    g _ (u (mem_union_left _ (mem_inter.mp i).1))
  exact (le_add_of_nonneg_right z).trans_eq sum_union_inter

lemma fuse_tilt (g : ∀ x ∈ S, 0 ≤ m x) (w : Finset α → ℝ) (u : T ⊆ S) :
    exp (mass m T) * fuse (magnitude w) (magnitude w) T ≤
      fuse (tilted m w) (tilted m w) T := by
  rw [fuse,mul_sum,fuse]
  refine sum_le_sum fun P j => ?_
  have l := mem_pairs.mp j
  rw [tilted,tilted,mul_mul_mul_comm,← exp_add]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (l ▸ mass_union g (show P.1 ∪ P.2 ⊆ S from l.symm ▸ u)))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

lemma cost_bound (h : Span G S m X Y t) (g : ∀ x ∈ S, 0 ≤ m x)
    (w : Finset α → ℝ) :
    (∑ U ∈ S.powerset with Joined G X Y U, fuse (magnitude w) (magnitude w) U) ≤
      exp (-t) * (Z (tilted m w) S * Z (tilted m w) S) := by
  rw [← Z_fuse,Z,mul_sum,sum_filter]
  refine sum_le_sum fun U i => ?_
  have k := mem_powerset.mp i
  have q : 0 ≤ fuse (magnitude w) (magnitude w) U :=
    fuse_pos (fun _ _ => abs_nonneg _ : Dilute.Positive S (magnitude w))
      (fun _ _ => abs_nonneg _) _ k
  have f := fuse_tilt g w k
  split
  next j =>
    obtain ⟨C,v,p,y⟩ := j
    have a : t ≤ mass m U := (h _ (v.1.trans k) v.2.2 p y).trans
      (sum_le_sum_of_subset_of_nonneg v.1 (fun _ l _ => g _ (k l)))
    apply le_trans _ (mul_le_mul_of_nonneg_left f (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    exact le_mul_of_one_le_left q (one_le_exp_iff.mpr (by linarith))
  exact mul_nonneg (exp_pos _).le ((mul_nonneg (exp_pos _).le q).trans f)

omit [DecidableEq α] in
lemma magnitude_bound (g : ∀ x ∈ S, 0 ≤ m x) (w : Finset α → ℝ) :
    Z (magnitude w) S ≤ Z (tilted m w) S :=
  sum_le_sum fun _ i => le_mul_of_one_le_left (abs_nonneg _)
    (one_le_exp_iff.mpr (sum_nonneg fun _ j => g _ (mem_powerset.mp i j)))

lemma Crossing_bound (h : Crossing G S X Y a b c d l r i j)
    (A : Dom S a (magnitude w)) (B : Dom S b (magnitude w))
    (C : Dom S c (magnitude w)) (D : Dom S d (magnitude w))
    (p : Span G S m X Y t) (g : ∀ x ∈ S, 0 ≤ m x) (q : Z (tilted m w) S ≤ K) :
    ‖Z a S * Z b S - Z c S * Z d S‖ ≤ 2 * exp (-t) * K^2 := by
  have e : 0 ≤ Z (tilted m w) S := sum_nonneg fun _ _ =>
    mul_nonneg (exp_pos _).le (abs_nonneg _)
  rw [mul_assoc,sq]
  exact (h.compare A B C D).trans (mul_le_mul_of_nonneg_left
    ((cost_bound p g w).trans (mul_le_mul_of_nonneg_left (mul_self_le_mul_self e q)
      (exp_pos _).le)) (by norm_num))

def observable (w : Finset α → ℝ) (a : Finset α → ℂ) (U : Finset α) := a U * (w U : ℂ)

def Bounded (S : Finset α) (a : Finset α → ℂ) := ∀ U ⊆ S, ‖a U‖ ≤ 1

def Depends (S : Finset α) (X : α → Prop) (a : Finset α → ℂ) :=
  ∀ U ⊆ S, ∀ V ⊆ S, ¬ Reaches X V → a (U ∪ V) = a U

omit [DecidableEq α] in
lemma Bounded.pair (h : Bounded S a) (k : Bounded S b) :
    Bounded S (fun U => a U * b U) :=
  fun _ i => (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (k _ i)).trans
    (h _ i))

omit [DecidableEq α] in
lemma Bounded.dom (h : Bounded S a) (w : Finset α → ℝ) :
    Dom S (observable w a) (magnitude w) := by
  intro U i
  rw [observable,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (h _ i)

lemma cross (f : Factors G S w) (h : Depends S X a) (k : Depends S Y b) :
    Crossing G S X Y (observable w (fun U => a U * b U)) (cx w)
      (observable w a) (observable w b) (observable w a) (observable w b) (cx w) (cx w) := by
  intro U i V j z l r
  have b' : b (U ∪ V) = b V := by rw [union_comm,k V j U i r]
  simp only [observable,cx,h U i V j l,b',f U i V j z,Complex.ofReal_mul]
  exact ⟨by ring,trivial,by ring,by ring⟩

theorem correlation (f : Factors G S w) (h : Depends S X a) (k : Depends S Y b)
    (A : Bounded S a) (B : Bounded S b) (p : Span G S m X Y t)
    (g : ∀ x ∈ S, 0 ≤ m x) (q : Z (tilted m w) S ≤ K) :
    ‖Z (observable w (fun U => a U * b U)) S * ((Z w S : ℝ) : ℂ) -
      Z (observable w a) S * Z (observable w b) S‖ ≤ 2 * exp (-t) * K^2 := by
  have n : Dom S (cx w) (magnitude w) := by
    intro U _
    rw [cx,Complex.norm_real,Real.norm_eq_abs];exact le_rfl
  have e := Crossing_bound (cross f h k) ((A.pair B).dom _) n (A.dom _) (B.dom _) p g q
  simpa only [Z,cx,Complex.ofReal_sum] using e

end Signed
end Gibbs.Open3
