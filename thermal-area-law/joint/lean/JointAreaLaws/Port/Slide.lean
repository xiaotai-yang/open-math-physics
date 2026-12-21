import JointAreaLaws.Boundary.Capacity

/-! A local change of virtual coordinates can be slid around a closed contraction. The same formula applies entrywise to physical operators. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop Boundary
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem slide (p : Perm I) (A B : I → Op J) :
    value p (fun i => A i * B i) = value p (fun i => B i * A (p i)) := by
  simp only [value,Matrix.mul_apply,Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  let e : (I → J) ≃ (I → J) := Equiv.arrowCongr p.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun g => ?_
  rw [prod_mul_distrib,prod_mul_distrib,mul_comm,← Equiv.prod_comp p
    (fun i => A i (g i) (f i))]
  rfl

omit [DecidableEq J] in
theorem slide_right (p : Perm I) (A B : I → Op J) :
    value p (fun i => A i * B i) = value p (fun i => B (p.symm i) * A i) := by
  simpa using (slide p (fun i => B (p.symm i)) A).symm

omit [DecidableEq J] in
theorem slide_both (p : Perm I) (L A R : I → Op J) :
    value p (fun i => L i * A i * R i) =
      value p (fun i => (R (p.symm i) * L i)*A i) := by
  rw [slide_right p (fun i => L i * A i) R]
  simp only [Matrix.mul_assoc]

def entry (x y : I → X) (T : I → Tile J X) (i : I) : Op J :=
  Matrix.of fun a b => T i a b (x i) (y i)

omit [DecidableEq J] in
theorem value_entry (p : Perm I) (x y : I → X) (T : I → Tile J X) :
    evaluate p T x y = value p (entry x y T) := by
  rw [evaluate,Matrix.sum_apply];rfl

def letThrough (w : I → J → ℂ) (S : Finset I) (a b : I → J) (i : I) :=
  if i ∈ S then Matrix.single (a i) (b i) (1:ℂ) else diagonal (w i)

def modify (p : Perm I) (w : I → J → ℂ) (S : Finset I) (j : J) (a b : I → J)
    (T : I → Tile J X) (i : I) : Tile J X := fun l r =>
  (if i ∈ S then 1 else w i l) • openTile p S j a b T i l r

def change (p : Perm I) (w : I → J → ℂ) (S : Finset I) (j : J) (a b : I → J)
    (T : I → Op J) (i : I) : Op J := Matrix.of fun l r =>
  (if i ∈ S then 1 else w i l) * broken p S j a b T i l r

theorem rewire (p : Perm I) (w : I → J → ℂ) (S : Finset I) (j : J) (a b : I → J)
    (T : I → Op J) :
    value p (fun i => letThrough w S a b i * T i) = value p (change p w S j a b T) := by
  let e : (I → J) ≃ (I → J) := piCongrRight fun i =>
    if i ∈ S then Equiv.swap j (a i) else Equiv.refl J
  have ho (f : I → J) (i) (h : i ∈ S) : e f i = Equiv.swap j (a i) (f i) := by
    simp [e,h]
  have hu (f : I → J) (i) (h : i ∉ S) : e f i = f i := by simp [e,h]
  rw [value,value,← e.sum_comp]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : ∀ i ∈ S,f i = j
  · have he (i) : e f i = atLabel a S i (f i) := by
      by_cases hi : i ∈ S
      · rw [ho f i hi,h i hi,swap_apply_left,atLabel,if_pos hi]
      rw [hu f i hi,atLabel,if_neg hi]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [he (p i),he i]
      simp [letThrough,change,broken,hi,h i hi,atLabel]
    rw [he (p i),hu f _ hi]
    simp [letThrough,change,broken,hi,atLabel]
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  have he : e f i ≠ a i := by
    rw [ho _ _ hi]
    exact fun h => hn ((Equiv.swap _ _).injective (h.trans (swap_apply_left j (a i)).symm))
  rw [prod_eq_zero (mem_univ i) (by
        rw [letThrough,if_pos hi];exact Matrix.single_mul_apply_of_ne _ _ _ _ _ he (T i)),
      prod_eq_zero (mem_univ i) (by simp [change,broken,hi,hn])]

theorem rewire_entry (p : Perm I) (w : I → J → ℂ) (S : Finset I) (j : J) (a b : I → J)
    (T : I → Tile J X) (x y : I → X) :
    value p (fun i => letThrough w S a b i * entry x y T i) =
      evaluate p (modify p w S j a b T) x y := by
  rw [rewire p w S j a b (entry x y T),value_entry]
  congr 1
  funext i;ext l r;simp [entry,change,modify,openTile,broken,apply_ite (fun M : Op X => M (x i) (y i))]


end JointAreaLaws.Port
