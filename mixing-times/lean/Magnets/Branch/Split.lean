import Magnets.Branch.Outcome

/-! # Averaging and selecting a measurement outcome -/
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

structure Split (s : ι → ℝ) (ρ : State (Bits Λ)) (p : Compass) (i : Λ)
    (σ τ : State (Bits Λ)) : Prop where
  yes : Outcome s ρ p i σ
  no : Outcome s ρ p.flip i τ

lemma Branch.split (h : Branch s ρ) (p : Compass) (i : Λ) :
    ∃ σ τ, Split s ρ p i σ τ := by
  obtain ⟨σ,hσ⟩ := h.update p i
  obtain ⟨τ,hτ⟩ := h.update p.flip i
  exact ⟨σ,τ,hσ,hτ⟩

lemma Compass.prob_sum (p : Compass) (i : Λ) (ρ : State (Bits Λ)) :
    prob ρ (p.test i) + prob ρ (p.flip.test i) = 1 := by
  rw [p.opposite,prob_other];ring

lemma Split.average (h : Split s ρ p i σ τ) (k : Supported S A) (v : i.val ∉ S) :
    (prob ρ (p.test i):ℂ)*σ.mean A + (prob ρ (p.flip.test i):ℂ)*τ.mean A = ρ.mean A := by
  rw [h.yes.mean A (p.commutes k v),h.no.mean A (p.flip.commutes k v),
    p.opposite,Matrix.sub_mul,one_mul,State.mean_diff];ring

lemma Split.avg_real (h : Split s ρ p i σ τ) (k : Supported S A) (v : i.val ∉ S) :
    prob ρ (p.test i)*(σ.mean A).re + prob ρ (p.flip.test i)*(τ.mean A).re = (ρ.mean A).re := by
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using congrArg Complex.re (h.average k v)

lemma Split.bond (h : Split s ρ p i σ τ) (u : i.val ≠ j.val) (v : i.val ≠ k.val) :
    prob ρ (p.test i)*Lee.bond s σ j k + prob ρ (p.flip.test i)*Lee.bond s τ j k =
      Lee.bond s ρ j k := by
  have e := h.avg_real ((supp_j (at_self j)).product (supp_j (at_self k))) (by simp [u,v])
  unfold Lee.bond
  rw [← e];ring

lemma split_le (a : 0 ≤ u) (b : 0 ≤ v)
    (p : 0 < u → r ≤ c) (q : 0 < v → t ≤ d) : u*r+v*t ≤ u*c+v*d := by
  apply add_le_add
  · rcases a.eq_or_lt with j|j
    · simp [← j]
    exact mul_le_mul_of_nonneg_left (p j) a
  rcases b.eq_or_lt with j|j
  · simp [← j]
  exact mul_le_mul_of_nonneg_left (q j) b

lemma split_pick (a : 0 ≤ u) (b : 0 ≤ v) (h : u+v=1)
    (g : 0 ≤ δ) (e : u*c+v*d+δ = r) :
    (0 < u ∧ u*c+δ/2 ≤ u*r) ∨ (0 < v ∧ v*d+δ/2 ≤ v*r) := by
  rcases a.eq_or_lt with j|j
  · right;constructor
    · linarith
    simp only [← j,zero_mul,zero_add] at e h
    simp only [h,one_mul] at e ⊢
    linarith
  rcases b.eq_or_lt with k|k
  · left;refine ⟨j,?_⟩
    simp only [← k,zero_mul,add_zero] at e h
    simp only [h,one_mul] at e ⊢
    linarith
  by_cases w : u*c+δ/2 ≤ u*r
  · exact Or.inl ⟨j,w⟩
  exact Or.inr ⟨k,by linarith only [e,w,congrArg (· * r) h]⟩

end Magnets.Lee
