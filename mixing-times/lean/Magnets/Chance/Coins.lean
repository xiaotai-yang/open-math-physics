import Magnets.Spin.Geometry

/-! # Independent retention of finitely many bond labels -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}

def mass (p : ℝ) (K F : Finset α) := p^F.card*(1-p)^(K \ F).card

def expect (p : ℝ) (K : Finset α) (f : Finset α → ℝ) :=
  ∑ F ∈ K.powerset, mass p K F * f F

open Classical in
def chance (p : ℝ) (K : Finset α) (A : Finset α → Prop) :=
  expect p K fun F => if A F then 1 else 0

lemma mass_nn (h : p ∈ Set.Icc (0:ℝ) 1) (K F : Finset α) : 0 ≤ mass p K F :=
  mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)

lemma mass_one (p : ℝ) (K : Finset α) : ∑ F ∈ K.powerset, mass p K F = 1 := by
  have b := Finset.prod_add (fun _ => p) (fun _ => 1-p) K
  simpa [mass] using b.symm

lemma expect_const (p : ℝ) (K : Finset α) (x : ℝ) : expect p K (fun _ => x) = x := by
  rw [expect,← sum_mul,mass_one,one_mul]

variable {A B : Finset α → Prop} {f g : Finset α → ℝ}

lemma expect_le (h : p ∈ Set.Icc (0:ℝ) 1) (k : ∀ F ⊆ K, f F ≤ g F) :
    expect p K f ≤ expect p K g :=
  sum_le_sum fun F m => mul_le_mul_of_nonneg_left (k F (mem_powerset.mp m)) (mass_nn h K F)

lemma expect_add (p : ℝ) (K : Finset α) (f g : Finset α → ℝ) :
    expect p K (fun F => f F + g F) = expect p K f + expect p K g := by
  simp only [expect,mul_add,sum_add_distrib]

lemma expect_scale (p : ℝ) (K : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    expect p K (fun F => c * f F) = c * expect p K f := by
  rw [expect,expect,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma expect_sum {ι : Type*} (p : ℝ) (K : Finset α) (I : Finset ι) (f : ι → Finset α → ℝ) :
    expect p K (fun F => ∑ i ∈ I, f i F) = ∑ i ∈ I, expect p K (f i) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

lemma chance_mono (h : p ∈ Set.Icc (0:ℝ) 1) (k : ∀ F ⊆ K, A F → B F) :
    chance p K A ≤ chance p K B := by
  apply expect_le h
  intro F m
  split_ifs with a b
  · rfl
  · exact (b (k F m a)).elim
  · exact zero_le_one
  · rfl

lemma chance_nn (h : p ∈ Set.Icc (0:ℝ) 1) (K : Finset α) (A : Finset α → Prop) :
    0 ≤ chance p K A := by
  refine (expect_const p K 0).symm.trans_le (expect_le h ?_)
  intro F _
  split <;> simp

lemma chance_le_one (h : p ∈ Set.Icc (0:ℝ) 1) (K : Finset α) (A : Finset α → Prop) :
    chance p K A ≤ 1 := by
  refine le_trans (expect_le h ?_) (expect_const p K 1).le
  intro F _
  split <;> simp

lemma chance_union (h : p ∈ Set.Icc (0:ℝ) 1) (k : ∀ F ⊆ K, A F → B F ∨ f F = 1)
    (v : ∀ F ⊆ K, 0 ≤ f F) : chance p K A ≤ chance p K B + expect p K f := by
  unfold chance
  rw [← expect_add]
  apply expect_le h
  intro F m
  have := v _ m
  split_ifs with a b
  · linarith
  · rw [(k _ m a).resolve_left b];simp
  · linarith
  · linarith

lemma union_bound {C : Finset α → Prop} (h : p ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ F ⊆ K, A F → B F ∨ C F) :
    chance p K A ≤ chance p K B + chance p K C := by
  classical
  refine chance_union h (fun F m a => (k F m a).imp_right (fun c => if_pos c)) ?_
  intro F m
  split <;> simp

lemma finite_union {ι : Type*} {I : Finset ι} {C : ι → Finset α → Prop}
    (h : p ∈ Set.Icc (0:ℝ) 1) (k : ∀ F ⊆ K, A F → ∃ i ∈ I, C i F) :
    chance p K A ≤ ∑ i ∈ I, chance p K (C i) := by
  classical
  unfold chance
  rw [← expect_sum]
  apply expect_le h
  intro F m
  have l (i) (_ : i ∈ I) : (0:ℝ) ≤ if C i F then 1 else 0 := by split <;> simp
  split
  · next a =>
    obtain ⟨i,hi,w⟩ := k F m a
    exact (if_pos w).symm.trans_le (single_le_sum l hi)
  · exact sum_nonneg l

end Magnets
