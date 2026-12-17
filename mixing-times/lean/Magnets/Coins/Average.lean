import Magnets.Chance.Coins

/-! # Conditioning finite Bernoulli samples -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}


lemma expect_empty (p : ℝ) (f : Finset α → ℝ) : expect p ∅ f = f ∅ := by
  simp [expect,mass]

lemma expect_congr (p : ℝ) (e : ∀ F ⊆ K, f F = g F) :
    expect p K f = expect p K g := by
  exact sum_congr rfl fun F h => by rw [e _ (mem_powerset.mp h)]

lemma expect_sub (p : ℝ) (K : Finset α) (f g : Finset α → ℝ) :
    expect p K (fun F => f F - g F) = expect p K f - expect p K g := by
  simp only [expect,mul_sub,sum_sub_distrib]

lemma expect_right (p : ℝ) (K : Finset α) (f : Finset α → ℝ) (a : ℝ) :
    expect p K (fun F => f F * a) = expect p K f * a := by
  simp only [expect,Finset.sum_mul,mul_assoc]

lemma mass_closed (p : ℝ) (e : i ∉ K) (h : F ⊆ K) :
    mass p (insert i K) F = (1-p)*mass p K F := by
  rw [mass,mass,insert_sdiff_of_notMem K (show i ∉ F from show i ∉ F from fun u => e (h u)),
    card_insert_of_notMem (show i ∉ K \ F from fun u => e (mem_sdiff.mp u).1),pow_succ]
  ring

lemma mass_open (p : ℝ) (e : i ∉ K) (h : F ⊆ K) :
    mass p (insert i K) (insert i F) = p*mass p K F := by
  rw [mass,mass,insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem (show i ∉ K \ F from fun u => e (mem_sdiff.mp u).1),
    card_insert_of_notMem (show i ∉ F from fun u => e (h u)),pow_succ]
  ring

lemma expect_insert (e : i ∉ K) (p : ℝ) (f : Finset α → ℝ) :
    expect p (insert i K) f = (1-p)*expect p K f + p*expect p K (fun F => f (insert i F)) := by
  rw [expect,sum_powerset_insert e,expect,expect,mul_sum,mul_sum]
  refine congrArg₂ (·+·) (sum_congr rfl fun F m => ?_) (sum_congr rfl fun F m => ?_)
  · rw [mass_closed p e (mem_powerset.mp m),mul_assoc]
  rw [mass_open p e (mem_powerset.mp m),mul_assoc]

lemma expect_exchange {β : Type*} [DecidableEq β] (p q : ℝ) (K : Finset α)
    (L : Finset β) (f : Finset α → Finset β → ℝ) :
    expect p K (fun F => expect q L (f F)) =
      expect q L (fun G => expect p K (fun F => f F G)) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma expect_union (h : Disjoint K L) (p : ℝ) (f : Finset α → ℝ) :
    expect p (K ∪ L) f = expect p K (fun F => expect p L (fun G => f (F ∪ G))) := by
  induction K using Finset.induction_on generalizing f with
  | empty => simp only [expect_empty,empty_union]
  | @insert i K m ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union,expect_insert (show i ∉ K ∪ L by simp [m,h.1]),expect_insert m,ih h.2,ih h.2]
    simp only [insert_union]

end Magnets
