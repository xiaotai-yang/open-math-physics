import JointAreaLaws.Port.Switch
import JointAreaLaws.Port.Physical

/-! Sliding two independent end changes per site costs at most one selector change for each changed end. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype X] [DecidableEq X] {p : Perm I} {s : I → J → ℂ} {T L R : I → Op J}
    {k l : I → ℕ} {C M t : ℝ}

theorem costed (p : Perm I) (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hl : ∀ i, Switch (diagonal (s i)) (L i) (k i)) (hr : ∀ i,Switch 1 (R i) (l i)) :
    ∃ S : Finset I,S.card ≤ ∑ i,(k i+l i) ∧
    ∃ (a b : I → J) (v : I → ℂ),(∀ i,‖v i‖ ≤ 1) ∧
      ∀ i,R (p.symm i)*L i = v i • letThrough s S a b i := by
  obtain ⟨S,hS,a,b,v,hv,h⟩ := switches (fun i => (hr (p.symm i)).slide (hl i) (hs i))
  rw [sum_add_distrib,Equiv.sum_comp p.symm l,add_comm] at hS
  exact ⟨S,by rwa [sum_add_distrib],a,b,v,hv,h⟩

theorem Guard.bound (h : Guard p s T C M) (hc : 1 ≤ C) (hm : 0 ≤ M)
    (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hl : ∀ i, Switch (diagonal (s i)) (L i) (k i)) (hr : ∀ i,Switch 1 (R i) (l i)) :
    ‖value p (fun i => L i * T i * R i)‖ ≤ C^(∑ i,(k i+l i))*M := by
  obtain ⟨S,hS,a,b,v,hv,he⟩ := costed p hs hl hr
  rw [slide_both p L T R]
  simp only [he,Matrix.smul_mul]
  rw [constants,norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => hv i))).trans ((h S a b).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hS) hm))

def sandwich (L R : Op J) (T : Tile J X) : Tile J X :=
  fun a b => Matrix.of fun x y => (L * Matrix.of (fun j k => T j k x y) * R) a b

theorem Physical.bound {T : I → Tile J X} {j : J} (h : Physical p s T j t C M)
    (ht : 0 ≤ t) (hc : 1 ≤ C) (hm : 0 ≤ M) (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hl : ∀ i,Switch (diagonal (s i)) (L i) (k i)) (hr : ∀ i,Switch 1 (R i) (l i)) :
    sx t (evaluate p (fun i => sandwich (L i) (R i) (T i))) ≤ C^(∑ i,(k i+l i))*M := by
  obtain ⟨S,hS,a,b,v,hv,he⟩ := costed p hs hl hr
  have heq : evaluate p (fun i => sandwich (L i) (R i) (T i)) =
      (∏ i,v i) • evaluate p (modify p s S j a b T) := by
    ext x y
    rw [value_entry,Matrix.smul_apply,smul_eq_mul]
    change value p (fun i => L i * entry x y T i * R i) = _
    rw [slide_both p L (entry x y T) R]
    simp only [he,Matrix.smul_mul]
    rw [constants,rewire_entry p s S j a b T]
  rw [heq,sx_smul ht,norm_prod]
  exact (mul_le_of_le_one_left (sx_nonneg _ _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => hv i))).trans ((h S a b).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hS) hm))


end JointAreaLaws.Port
