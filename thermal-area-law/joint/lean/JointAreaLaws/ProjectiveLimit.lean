import JointAreaLaws.MoveCut

/-! Closing a projective estimate by an explicit finite-dimensional bound
on the residual. No compactness of the set of decompositions is assumed. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset Real Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {x B : ℝ}

theorem Cheap.entry (hx : 0 < x) (i j : ι × κ) (z : ℂ) :
    Cheap (1/x) (Matrix.single i j z) ‖z‖ := by
  have h : Cheap (1/x) (Matrix.single i j (1:ℂ)) 1 := by
    refine ⟨_,⟨Unit,inferInstance,fun _ => Matrix.single i.1 j.1 1,
      fun _ => Matrix.single i.2 j.2 1,?_,rfl⟩,?_⟩
    · simp [Matrix.single_kronecker_single]
    · rw [Fintype.sum_unique,← sx_pos hx,← sx_pos hx,sx_single _ hx.le,sx_single _ hx.le,one_mul]
  simpa using h.smul (by positivity) z

theorem Cheap.crude (hx : 0 < x) (X : Op (ι × κ)) :
    Cheap (1/x) X ((Fintype.card (ι × κ) : ℝ)^2 * ‖X‖) := by
  have h := Cheap.sum univ _ (fun _ : ι × κ => ∑ _ : ι × κ, ‖X‖) fun i _ =>
    Cheap.sum univ _ (fun _ => ‖X‖) fun j _ =>
      (Cheap.entry hx i j (X i j)).mono (Gibbs.entry_le_norm X i j)
  rw [← matrix_eq_sum_single] at h
  simpa only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc] using h

theorem cheap_limit {X : Op (ι × κ)} (hx : 0 < x) (F : ℕ → Op (ι × κ))
    (he : Tendsto F atTop (𝓝 X)) (h : ∀ n : ℕ, 0 < n → Cheap (1/x) (F n) B)
    (δ : ℝ) (hd : 0 < δ) : Cheap (1/x) X (B+δ) := by
  let c := (Fintype.card (ι × κ):ℝ)^2
  have ht : Tendsto (fun n => c * ‖X - F n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := X)).sub he).norm.const_mul c
  obtain ⟨n,hn,hδ⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hd))).exists
  have ha := (h n hn).add ((Cheap.crude hx (X-F n)).mono (le_of_lt hδ))
  rwa [add_sub_cancel] at ha

namespace Net

variable {W : Fin 0 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
variable {X : Op (Space ι κ W)}

theorem Bound.noSlabs (h : Bound X x B) (hx : 0 < x) (a d : Layer W) :
    Cheap (1/x) (block X a d) (exp B) := by
  obtain ⟨α,ia,P,L,R,w,hl,hr,hp,rfl,h⟩ := h
  have he : block P.eval a d = ∑ s, P.left s ⊗ₖ P.right s := by
    rw [block_eval,← (Equiv.funUnique (Fin 1) α).sum_comp
      (fun s => P.left s ⊗ₖ P.right s)]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_of_isEmpty,one_smul]
    rfl
  refine ⟨_,⟨α,ia,P.left,P.right,he,rfl⟩,?_⟩
  letI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  rw [weightCost,Fintype.prod_unique] at h
  refine le_trans ?_ h
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro s _
  rw [← sx_pos hx,← sx_pos hx,sq,mul_mul_mul_comm]
  exact mul_le_mul (hp.left s) (hp.right s) (sx_nonneg _ _) (mul_nonneg hl (hp.nonneg _ _))

variable [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)]

theorem LayerCost.linear {E : Energy (Space ι κ W)} (h : LayerCost E B)
    (hx : 0 < x) (hx' : x ≤ 1) (a d : Layer W) (δ : ℝ) (hδ : 0 < δ) :
    Cheap (1/x) (block (E.gibbs.eval (fun t => t^x)) a d) (exp (2*B*x)+δ) := by
  obtain ⟨F,h0,hd,hf⟩ := h.step (x:ℂ) hx.le hx'
  let z := Complex.exp (-(log E.Z * (x:ℂ)))
  let Y := fun n : ℕ => z • block ((F (n:ℝ)⁻¹)^n) a d
  have hc : Continuous (fun T : Op (Space ι κ W) => z • block T a d) :=
    continuous_const.smul (continuous_matrix fun i j => continuous_id.matrix_elem (i,a) (j,d))
  have ht : Tendsto Y atTop (𝓝 (block (E.gibbs.eval (fun t => t^x)) a d)) := by
    rw [← cp_real E.gibbs x hx,cp_from_heat]
    exact (hc.tendsto _).comp (product_formula h0 hd)
  refine cheap_limit hx Y ht ?_ δ hδ
  intro n hn
  have hi := ((Bound.iterate n hn hx.le hx' (hf n hn)).noSlabs hx a d).smul (by positivity) z
  have he : ‖z‖ * exp (log E.Z * (x:ℂ).re + 2*B*‖(x:ℂ)‖) = exp (2*B*x) := by
    rw [show z = Complex.exp _ from rfl,Complex.norm_exp,← exp_add,Complex.neg_re,
      Complex.mul_re, Complex.norm_real,Real.norm_of_nonneg hx.le]
    simp
  rw [he] at hi
  exact hi

end Net
end JointAreaLaws
