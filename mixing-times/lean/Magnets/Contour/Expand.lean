import Magnets.Contour.Pack

/-! # Expanding the minority-volume exponential over disjoint cuts -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

variable {S₀ Γ Δ : Finset (Finset (Edge d))}

variable {p α B₀ : ℝ}
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {s : Ω → Site d → Bool}

def extra (d n k : ℕ) := exp ((price d n k:ℝ)/(n+1:ℝ)) - 1

lemma extra_pos (d n k : ℕ) : 0 ≤ extra d n k := sub_nonneg.mpr (one_le_exp (by positivity))

open Classical in
def term (n : ℕ) (Δ : Finset (Finset (Edge d))) (M : Finset (Edge d)) :=
  if Pack Δ ∧ cover Δ ⊆ M then ∏ C ∈ Δ, extra d n C.card else 0

lemma term_nonneg (n : ℕ) (Δ : Finset (Finset (Edge d))) (M : Finset (Edge d)) :
    0 ≤ term n Δ M := by
  unfold term
  split
  · exact prod_nonneg fun _ _ => extra_pos ..
  exact le_rfl

lemma expand (u : 2 ≤ d) (a : Site d) (n : ℕ) (σ : Site d → Bool) :
    exp ((minority (cube a n) σ:ℝ)/(n+1:ℝ)) ≤
    ∑ Δ ∈ (pool (cube a n)).powerset, term n Δ (walls (cube a n) σ) := by
  obtain ⟨Γ,i,p,h,g⟩ := decompose u a n σ
  refine le_trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr g)
    (by positivity))) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr i)
    (fun _ _ _ => term_nonneg ..))
  rw [Nat.cast_sum,Finset.sum_div,exp_sum]
  have e (C : Finset (Edge d)) :
      exp ((price d n C.card:ℝ)/(n+1:ℝ)) = extra d n C.card + 1 :=
    (sub_add_cancel _ _).symm
  simp_rw [e]
  rw [prod_add_one]
  refine le_of_eq (sum_congr rfl fun Δ m => ?_)
  have l := mem_powerset.mp m
  exact (if_pos (And.intro (p.sub l) ((cover_sub l).trans h.le))).symm

def Small (μ : Ω → ℝ) (s : Ω → Site d → Bool) (Λ : Region d) (p : ℝ) :=
  ∀ C ⊆ axial Λ, (∑ ω, if C ⊆ walls Λ (s ω) then μ ω else 0) ≤ p^C.card


/-- Only edge sets that are entire cuts must be tested. -/
def CutSmall (μ : Ω → ℝ) (s : Ω → Site d → Bool) (Λ : Region d) (p : ℝ) :=
  ∀ τ, (∑ ω, if walls Λ τ ⊆ walls Λ (s ω) then μ ω else 0) ≤ p^(walls Λ τ).card

lemma Small.cuts (m : Small μ s Λ p) : CutSmall μ s Λ p :=
  fun _ => m _ wall_sub

lemma disjoint_cuts (h : Disjoint (walls Λ σ) (walls Λ τ)) :
    walls Λ (toggle σ τ) = walls Λ σ ∪ walls Λ τ := by
  ext e
  simp only [mem_union,mem_walls,toggle]
  have v (a : e ∈ axial Λ) (b : σ e.1 ≠ σ e.2) (c : τ e.1 ≠ τ e.2) : False :=
    disjoint_left.mp h (mem_walls.mpr ⟨a,b⟩) (mem_walls.mpr ⟨a,c⟩)
  revert v
  cases σ e.1 <;> cases σ e.2 <;> cases τ e.1 <;> cases τ e.2 <;> simp

lemma Pack.cut (h : Δ ⊆ pool Λ) (k : Pack Δ) : ∃ σ, walls Λ σ = cover Δ := by
  induction Δ using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp [cover,walls]⟩
  | @insert C Δ e ih =>
    have t := insert_subset_iff.mp h
    obtain ⟨σ,s₁⟩ := (in_pool.mp t.1).2.1
    obtain ⟨τ,s₂⟩ := ih t.2 (k.sub (subset_insert _ _))
    have r : Disjoint (walls Λ σ) (walls Λ τ) := by
      rw [s₁,s₂,cover,disjoint_biUnion_right]
      exact fun i m => k (mem_insert_self _ _) (mem_insert_of_mem m)
        (ne_of_mem_of_not_mem m e).symm
    exact ⟨toggle σ τ,by rw [disjoint_cuts r,s₁,s₂,cover,cover,biUnion_insert];rfl⟩

lemma CutSmall.one_term (l : 0 ≤ p) (g : CutSmall μ s Λ p) (h : Δ ⊆ pool Λ) (n : ℕ) :
    ∑ ω, μ ω * term n Δ (walls Λ (s ω)) ≤
      ∏ C ∈ Δ, extra d n C.card * p^C.card := by
  classical
  by_cases k : Pack Δ
  · obtain ⟨τ,y⟩ := k.cut h
    have w := g τ
    rw [y] at w
    have v := mul_le_mul_of_nonneg_left w
      (prod_nonneg (s:=Δ) (f:=fun C => extra d n C.card) (fun _ _ => extra_pos ..))
    rw [cover,card_biUnion k] at v
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    refine le_trans ?_ v
    rw [mul_sum]
    apply sum_le_sum
    intro ω _
    simp only [term,k,true_and,cover,mul_ite,ite_mul,mul_zero,zero_mul,mul_comm,le_refl]
  have e (ω : Ω) : term n Δ (walls Λ (s ω)) = 0 := if_neg fun t => k t.1
  simp only [e,mul_zero,sum_const_zero]
  exact prod_nonneg fun _ _ => mul_nonneg (extra_pos ..) (pow_nonneg l _)

end Contour
end Magnets
