import JointAreaLaws.Port.Guard

/-! A selector may be replaced by one matrix unit of norm at most one. Adjacent replacements pay at most the sum of their individual charges. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    {s : J → ℂ} {L R M : Op J} {k l : ℕ}

def UnitEntry (M : Op J) := ∃ (i j : J) (c : ℂ), ‖c‖ ≤ 1 ∧ M = Matrix.single i j c

def Switch (D M : Op J) (k : ℕ) := M = D ∨ (UnitEntry M ∧ 1 ≤ k)

omit [Fintype J] [Nonempty J] in
theorem single_unit (a b : J) : UnitEntry (Matrix.single a b 1) :=
  ⟨a,b,1,norm_one.le,rfl⟩

omit [Fintype J] in
theorem zero_unit : UnitEntry (0:Op J) := by
  let i := Classical.arbitrary J
  exact ⟨i,i,0,by simp,by simp⟩

theorem UnitEntry.mul (h : UnitEntry L) (g : UnitEntry R) : UnitEntry (L*R) := by
  obtain ⟨i,j,c,hc,rfl⟩ := h
  obtain ⟨u,v,d,hd,rfl⟩ := g
  by_cases he : j = u
  · subst u
    exact ⟨i,v,c*d,(norm_mul _ _).trans_le (mul_le_one₀ hc (norm_nonneg _) hd),
      single_mul_single_same _ _ _ _ _⟩
  rw [single_mul_single_of_ne c i j u he d];exact zero_unit

omit [Nonempty J] in
theorem UnitEntry.diag (h : UnitEntry L) (hs : ∀ j,‖s j‖ ≤ 1) : UnitEntry (L*diagonal s) := by
  obtain ⟨i,j,c,hc,rfl⟩ := h
  refine ⟨i,j,c*s j,(norm_mul _ _).trans_le (mul_le_one₀ hc (norm_nonneg _) (hs _)),?_⟩
  ext a b
  rw [mul_diagonal,single_apply,single_apply]
  split
  · rename_i hv;rw [hv.2]
  simp

theorem Switch.slide (h : Switch 1 R k) (g : Switch (diagonal s) L l) (hs : ∀ j,‖s j‖ ≤ 1) :
    Switch (diagonal s) (R*L) (k+l) := by
  rcases h with rfl|⟨h,hk⟩
  · rw [one_mul];exact g.imp_right (fun ht => ⟨ht.1,by omega⟩)
  right
  refine ⟨?_,by omega⟩
  rcases g with rfl|⟨g,_⟩
  · exact h.diag hs
  exact h.mul g

theorem Switch.left (h : Switch (diagonal s) L k) (hs : ∀ j,‖s j‖ ≤ 1)
    (a b : J) : Switch (diagonal s) (Matrix.single a b 1 * L) (k+1) := by
  refine Or.inr ⟨?_,by omega⟩
  rcases h with rfl|⟨h,_⟩
  · exact (single_unit _ _).diag hs
  exact (single_unit _ _).mul h

theorem Switch.right (h : Switch 1 R k) (a b : J) :
    Switch 1 (R * Matrix.single a b 1) (k+1) := by
  refine Or.inr ⟨?_,by omega⟩
  rcases h with rfl|⟨h,_⟩
  · rw [one_mul];exact single_unit _ _
  exact h.mul (single_unit _ _)

theorem switches {s : I → J → ℂ} {A : I → Op J} {k : I → ℕ}
    (h : ∀ i,Switch (diagonal (s i)) (A i) (k i)) :
    ∃ S : Finset I,S.card ≤ ∑ i,k i ∧ ∃ (a b : I → J) (v : I → ℂ),
      (∀ i, ‖v i‖ ≤ 1) ∧ ∀ i,A i = v i • letThrough s S a b i := by
  classical
  let S := univ.filter (fun i => A i ≠ diagonal (s i))
  have hc : S.card ≤ ∑ i,k i := by
    have he : S.card = ∑ _i ∈ S,1 := by simp
    rw [he]
    exact (sum_le_sum fun i hi => ((h i).resolve_left (mem_filter.mp hi).2).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  have he (i) : ∃ (a b : J) (v : ℂ), ‖v‖ ≤ 1 ∧ A i =
      v • (if i ∈ S then Matrix.single a b 1 else diagonal (s i)) := by
    by_cases hi : i ∈ S
    · obtain ⟨a,b,v,hv,hu⟩ := ((h i).resolve_left (mem_filter.mp hi).2).1
      exact ⟨a,b,v,hv,by simp [hi,hu]⟩
    let a := Classical.arbitrary J
    exact ⟨a,a,1,norm_one.le,by rw [if_neg hi,one_smul];simpa [S] using hi⟩
  choose a b v hv hu using he
  exact ⟨S,hc,a,b,v,hv,hu⟩


end JointAreaLaws.Port
