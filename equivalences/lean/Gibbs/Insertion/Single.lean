import Gibbs.Insertion.Estimate

/-! # One insertion throughout the half-temperature interval -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



lemma first_bound (H : Op (Bits Λ)) (F : Op (Bits Λ) →L[ℂ] ℂ)
    (v : Adequate d n R J ε ρ M β) : ∃ K, Holds F H n M β K := by
  have h : Continuous (fun t : ℝ => F.comp (run H t)) := by
    have e := run_cont H
    fun_prop
  obtain ⟨K,i,o⟩ := bound_clm h (show (0:ℝ) ≤ 1/2 by norm_num)
  refine ⟨K,i,fun t j X _ A _ => ?_⟩
  have z := zero_le_one.trans (height_one v.pos v.gain (rim_range j).1)
  exact (o _ j A).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right i (one_le_exp_iff.mpr (mul_nonneg z (size_pos _ _ _).le)))
    (norm_nonneg _))

theorem Control.insert (g : Control H n R J ε ρ) (v : Adequate d n R J ε ρ M β)
    (y : 0 ≤ a) (l : Bound F (n^4) a 1)
    (u : Bound (F.comp (run H (1/2))) (n^4) a 1) (j : x ∈ band) :
    Bound (F.comp (run H x)) (n^4) (4*a) 2 := by
  intro X i A h
  by_cases z : A = 0
  · simp [z]
  have t := mul_pos (exp_pos (2*size Λ X (n^4))) (norm_pos_iff.mpr z)
  rw [mul_assoc (4*a),← div_le_iff₀ t]
  obtain ⟨m,r⟩ := ratioMax_range v.gain g.short.pos
  apply improve_bound (P := Holds F H n M β) (by positivity) m r
    (first_bound _ _ v) (fun _ k => k.1) (fun _ k => k.improve g v y l u)
  intro K o
  rw [div_le_iff₀ t,←mul_assoc]
  exact ((o.2 x j).raise (v.top _ j) le_rfl o.1) X i A h

end Gibbs.Insertion

