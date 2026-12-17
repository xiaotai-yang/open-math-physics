import Magnets.Release.Covariance

/-!
# An additive cost for a sequence of one-site measurements

A constant per site and a constant per pair allow two uses of the
same argument without taking any averages of square roots.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

def indices (Λ S : Finset ι) := univ.filter (fun i : Λ => i.val ∈ S)
lemma mem_indices : i ∈ indices Λ S ↔ i.val ∈ S := by simp [indices]
lemma indices_card (Λ S : Finset ι) : (indices Λ S).card ≤ S.card := by
  have e : (indices Λ S).image Subtype.val ⊆ S := by
    intro j u
    obtain ⟨i,k,rfl⟩ := mem_image.mp u
    exact mem_indices.mp k
  have h := card_le_card e
  rwa [card_image_of_injective _ Subtype.val_injective] at h

lemma indices_one (i : Λ) : indices Λ {i.val} = {i} := by
  ext j
  simp only [mem_indices,mem_singleton,Subtype.ext_iff]

lemma indices_add (i : Λ) (S : Finset ι) :
    indices Λ (Insert.insert i.val S) = Insert.insert i (indices Λ S) := by
  ext j
  simp only [mem_indices,mem_insert,Subtype.ext_iff]

def fee (s : ι → ℝ) (ρ : State (Bits Λ)) (i : Λ) (T : Finset ι) (c d : ℝ) :=
  c + d * ∑ j ∈ indices Λ T, bond s ρ i j

def cost (s : ι → ℝ) (ρ : State (Bits Λ)) (S T : Finset ι) (c d : ℝ) :=
  ∑ i ∈ indices Λ S, fee s ρ i T c d

lemma Branch.fee_pos (h : Branch s ρ) (i : Λ) (T : Finset ι) (a : 0 ≤ c) (b : 0 ≤ d) :
    0 ≤ fee s ρ i T c d :=
  add_nonneg a (mul_nonneg b (sum_nonneg fun j _ => h.bond_pos i j))

lemma cost_add (i : Λ) (e : i.val ∉ S) (s : ι → ℝ) (ρ : State (Bits Λ))
    (T : Finset ι) (c d : ℝ) :
    cost s ρ (Insert.insert i.val S) T c d = cost s ρ S T c d + fee s ρ i T c d := by
  rw [cost,cost,indices_add,sum_insert (mt mem_indices.mp e),add_comm]

lemma Split.fee (h : Split s ρ p i σ τ) (u : i.val ≠ j.val) (v : i.val ∉ T) (c d : ℝ) :
    prob ρ (p.test i)*Lee.fee s σ j T c d + prob ρ (p.flip.test i)*Lee.fee s τ j T c d =
      Lee.fee s ρ j T c d := by
  have e := sum_congr (s₁:=indices Λ T) rfl fun k m =>
    h.bond (k:=k) u (fun r => v (r.symm ▸ mem_indices.mp m))
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at e
  unfold Lee.fee
  rw [← e]
  linear_combination c * (p.prob_sum i ρ)

lemma Split.cost (h : Split s ρ p i σ τ) (u : i.val ∉ S) (v : i.val ∉ T) (c d : ℝ) :
    prob ρ (p.test i)*Lee.cost s σ S T c d + prob ρ (p.flip.test i)*Lee.cost s τ S T c d =
      Lee.cost s ρ S T c d := by
  rw [Lee.cost,Lee.cost,Lee.cost,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j m => h.fee (fun r => u (r.symm ▸ mem_indices.mp m)) v c d

end Magnets.Lee
