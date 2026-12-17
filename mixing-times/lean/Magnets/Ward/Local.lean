import Magnets.Ward.Rotation

/-! # Local action of a rotation -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K L δ ε : ℝ}


lemma supported_zero (S : Region 2) : Supported S (0 : Op (Bits Λ)) :=
  fun _ _ => ⟨Commute.zero_left _,Commute.zero_left _⟩

lemma _root_.Gibbs.Supported.cmul (p : Supported S A) (z : ℂ) : Supported S (z • A) :=
  fun j m => ⟨(p j m).1.smul_left z,(p j m).2.smul_left z⟩
lemma _root_.Gibbs.Supported.plus (p : Supported S A) (q : Supported S B) :
    Supported S (A+B) :=
  fun j m => ⟨(p j m).1.add_left (q j m).1,(p j m).2.add_left (q j m).2⟩
lemma supported_sum {ι : Type*} {I : Finset ι} {F : ι → Op (Bits Λ)}
    (p : ∀ i ∈ I, Supported S (F i)) : Supported S (∑ i ∈ I, F i) :=
  fun j m => ⟨Commute.sum_left _ _ _ fun _ h => (p _ h j m).1,
    Commute.sum_left _ _ _ fun _ h => (p _ h j m).2⟩

lemma _root_.Gibbs.Supported.joint (p : Supported S A) (q : Supported S B) :
    Supported S (A ◇ₘ B) := ((p.mul q).plus (q.mul p)).cmul _

lemma _root_.Gibbs.Supported.turn (p : Supported S A) (q : Supported S B) :
    Supported S (A ◃ₘ B) := ((p.mul q).sub (q.mul p)).cmul _

lemma separate (p : Supported S A) (q : Supported T B) (h : Disjoint S T) : Commute A B := by
  have g : Supported (S ∩ Λ) A := fun j m =>
    p.off j (fun e => (mem_sdiff.mp m).2 (mem_inter.mpr ⟨e,j.property⟩))
  have e : S ∩ Λ ⊆ Λ := inter_subset_right
  obtain ⟨C,rfl⟩ := Central.support g e
  exact (Central.commutes (Z := S ∩ Λ) (A := B) (fun i u =>
    q.off i (Finset.disjoint_left.mp h (mem_inter.mp u).1)) e C).symm

lemma turn_out (p : Supported S A) (i : Λ) (h : i.val ∉ S) (a : Axis) :
    onsite Λ (i,a) ◃ₘ A = 0 :=
  turn_comm (separate (Supported.onsite i (mem_singleton_self _) a) p
    (disjoint_singleton_left.mpr h))

lemma turn_inside (p : Supported S A) (a : Axis) (f : Profile) :
    spin Λ a f ◃ₘ A =
      ∑ i ∈ univ.filter (fun j : Λ => j.val ∈ S),
        f i.val • (onsite Λ (i,a) ◃ₘ A) := by
  rw [spin_def,turn_sumL,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [turn_smulL]
  by_cases m : i.val ∈ S
  · exact (if_pos m).symm
  rw [turn_out p i m,smul_zero,if_neg m]

lemma _root_.Gibbs.Supported.rotate (p : Supported S A) (a : Axis) (f : Profile) :
    Supported S (spin Λ a f ◃ₘ A) := by
  rw [turn_inside p]
  exact supported_sum fun i m => ((Supported.onsite i (mem_filter.mp m).2 a).turn p).cmul _

lemma turn_eq (p : Supported S A) (a : Axis) (h : ∀ i ∈ S, f i = g i) :
    spin Λ a f ◃ₘ A = spin Λ a g ◃ₘ A := by
  rw [turn_inside p,turn_inside p]
  exact sum_congr rfl fun i m => by rw [h _ (mem_filter.mp m).2]

lemma spin_small (h : ∀ x ∉ S, f x = 0) : Supported S (spin Λ a f) := by
  rw [spin_def]
  refine supported_sum fun i _ => ?_
  by_cases m : i.val ∈ S
  · exact (Supported.onsite i m a).cmul _
  rw [h _ m,zero_smul]
  exact supported_zero _

lemma count_inside (Λ S : Region 2) :
    (univ.filter (fun j : Λ => j.val ∈ S)).card ≤ S.card :=
  card_le_card_of_injOn Subtype.val (fun _ m => (mem_filter.mp m).2)
    (fun _ _ _ _ h => Subtype.ext h)

lemma local_turn (p : Supported S A) (a : Axis) (q : 0 ≤ M) (h : ∀ x ∈ S, ‖f x‖ ≤ M) :
    ‖spin Λ a f ◃ₘ A‖ ≤ (S.card:ℝ) * M * ‖A‖ := by
  rw [turn_inside p]
  let I := univ.filter fun j : Λ => j.val ∈ S
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => M*‖A‖) ?_).trans ?_)
  · intro i m
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_turn _ _) (norm_nonneg _)).trans ?_
    rw [onsite_norm,one_mul]
    exact mul_le_mul_of_nonneg_right (h _ (mem_filter.mp m).2) (norm_nonneg _)
  · rw [sum_const,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (count_inside Λ S)) q) (norm_nonneg _)

end Magnets.Ward
