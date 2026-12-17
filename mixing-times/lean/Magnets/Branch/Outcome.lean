import Magnets.Branch.Collapse

/-! # Update identities with explicit handling of null outcomes -/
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

def Locked (ρ : State (Bits Λ)) (i : Λ) := ∃ p : Compass, p.test i * ρ.mat = ρ.mat
def Frozen (ρ : State (Bits Λ)) (S : Finset ι) := ∀ i : Λ, i.val ∈ S → Locked ρ i

lemma supported_commute (p : Supported S A) (q : Supported T B) (u : Disjoint S T) :
    Commute A B := by
  have k : Central (Λ ∩ T) A := fun i h =>
    p.off i (fun j => disjoint_left.mp u j (mem_inter.mp h).2)
  obtain ⟨Y,e⟩ := Central.support (A:=B) (X:=Λ ∩ T)
    (fun i h => q.off i fun j => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨i.property,j⟩))
    inter_subset_left
  rw [← e]
  exact k.commutes _ _

lemma Compass.commutes (p : Compass) (h : Supported S A) (u : i.val ∉ S) :
    Commute (p.test i) A :=
  supported_commute (p.support i (at_self i)) h (disjoint_singleton_left.mpr u)

lemma Compass.disjoint (p q : Compass) (h : i ≠ j) :
    Commute (p.test i) (q.test j) :=
  p.commutes (q.support _ (at_self _)) (off h)

structure Outcome (s : ι → ℝ) (ρ : State (Bits Λ)) (p : Compass) (i : Λ)
    (τ : State (Bits Λ)) : Prop where
  branch : Branch s τ
  mean : ∀ A, Commute (p.test i) A →
    (prob ρ (p.test i):ℂ)*τ.mean A = ρ.mean (p.test i*A)
  lock : 0 < prob ρ (p.test i) → Locked τ i
  keep : ∀ j : Λ, j ≠ i → Locked ρ j → Locked τ j

theorem Branch.update (h : Branch s ρ) (p : Compass) (i : Λ) :
    ∃ τ, Outcome s ρ p i τ := by
  let P := p.test i
  have q : Projection P := p.proj i
  rcases (prob_pos ρ q).eq_or_lt with v|v
  · refine ⟨ρ,h,fun A _ => ?_,fun w => (w.ne v).elim,fun _ _ a => a⟩
    change (prob ρ P:ℂ)*_ = _
    rw [← v,Complex.ofReal_zero,zero_mul,zero_weight q v.symm]
  obtain ⟨τ,b,e⟩ := collapse h q (p.network h.signs i) v
  refine ⟨τ,b,?_,?_,?_⟩
  · intro A k
    change (prob ρ P:ℂ)*τ.mean A = ρ.mean (P*A)
    rw [State.mean,e,Matrix.smul_mul,trace_smul,smul_eq_mul,← mul_assoc,Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr v.ne'),one_mul,collapse_mean,
      Matrix.mul_assoc P,k.eq.symm,← Matrix.mul_assoc,q.sq]
  · intro _
    exact ⟨p,by rw [e,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,q.sq]⟩
  intro j u a
  obtain ⟨z,k⟩ := a
  refine ⟨z,?_⟩
  have w : Commute (z.test j) P := z.disjoint p u
  rw [e,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,w.eq,Matrix.mul_assoc _ _ ρ.mat,k]

end Magnets.Lee
