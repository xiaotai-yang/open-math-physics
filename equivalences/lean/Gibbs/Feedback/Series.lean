import Gibbs.Feedback.Choi

/-! # A normalized solution to the feedback equation via a geometric series -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
theorem limit {ι : Type} {l : Filter ι} [l.NeBot] {U : ι → Generator μ}
    (h : Tendsto U l (𝓝 T)) (p : ∀ i, CP (U i)) : CP T := by
  have c : Continuous (choi (μ := μ)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_id'.clm_apply (continuous_const (y := Matrix.single i.1 j.1 (1 : ℂ)))).matrix_elem i.2 j.2
  exact of_choi (psd_limit ((c.tendsto T).comp h) (Eventually.of_forall fun i => (p i).choi))

theorem cp_id : CP (1 : Generator μ) :=
  .mk (fun _ : Unit => 1) fun X => by simp [Kraus.apply]

theorem power (p : CP L) (n : ℕ) : CP (L^n) := by
  induction n with
  | zero => rw [pow_zero]; exact cp_id
  | succ n ih => rw [pow_succ]; exact ih.mul p

lemma series (p : CP L) (l : ‖L‖ < 1) :
    ∃ R, CP R ∧ R = 1 + L * R := by
  have s := summable_geometric_of_norm_lt_one (x := L) l
  refine ⟨_,limit (s.hasSum.tendsto_sum_nat) ?_,?_⟩
  · intro n
    induction n with
    | zero =>
      simp only [range_zero,sum_empty]
      exact .mk (fun _ : Empty => 0) fun X => by simp [Kraus.apply]
    | succ n ih =>
      rw [sum_range_succ]
      exact ih.add (power p n)
  · haveI : IsTopologicalSemiring (Generator μ) :=
      (fun (D : Type) [NormedRing D] => (inferInstance : IsTopologicalSemiring D)) (Generator μ)
    rw [←s.tsum_mul_left, s.tsum_eq_zero_add]
    simp only [pow_zero,pow_succ']

theorem normalize (p : CP L) (q : CP M) (l : ‖L‖ < 1)
    (e : L 1 + M 1 = 1) :
    ∃ T, UCP T ∧ ∀ X, T X = L (T X) + M X := by
  obtain ⟨R,r,k⟩ := series p l
  have f (X) : (R * M) X = L ((R * M) X) + M X := by
    simp only [ContinuousLinearMap.mul_apply]
    conv => lhs; rw [k]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,add_comm]
  refine ⟨_,⟨r.mul q,?_⟩,f⟩
  let D := (R*M) 1 - 1
  have d : L D = D := by
    change L ((R*M) 1 - 1) = (R*M) 1 - 1
    rw [map_sub]
    calc
      _ = (L ((R * M) 1) + M 1) - (L 1 + M 1) := by abel
      _ = _ := by rw [←f 1,e]
  by_contra h
  have u : 0 < ‖D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact (lt_irrefl ‖D‖) (calc
    ‖D‖ = ‖L D‖ := congrArg norm d.symm
    _ ≤ ‖L‖ * ‖D‖ := L.le_opNorm D
    _ < 1 * ‖D‖ := mul_lt_mul_of_pos_right l u
    _ = _ := one_mul _)

end Gibbs.Feedback
