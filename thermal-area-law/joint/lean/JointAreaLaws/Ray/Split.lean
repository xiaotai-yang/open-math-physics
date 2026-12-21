import JointAreaLaws.Ray.Detector

/-! Moving a cut along one fixed chain. The spins preceding the test point form the buffer, and the test point itself remains in the exterior. -/
noncomputable section
namespace JointAreaLaws.Ray
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m : ℕ} (i : Fin m)

abbrev Front (i : Fin m) := {k : Fin m // k.val < i.val} → Bool
abbrev Back (i : Fin m) := {k : Fin m // i.val ≤ k.val} → Bool
abbrev Rest (i : Fin m) := Back i × Bool
abbrev Cut (i : Fin m) := Space (Front i) (Rest i)

def paste (x : Front i) (y : Back i) : Mid m :=
  fun k => if h : k.val < i.val then x ⟨k,h⟩ else y ⟨k,le_of_not_gt h⟩

@[simp] theorem before (x : Front i) (y : Back i) (k : Fin m) (h : k.val < i.val) :
    paste i x y k = x ⟨k,h⟩ := dif_pos h
@[simp] theorem after (x : Front i) (y : Back i) (k : Fin m) (h : i.val ≤ k.val) :
    paste i x y k = y ⟨k,h⟩ := dif_neg (not_lt.mpr h)

def relabel : Cut i ≃ Lead m where
  toFun x := ((x.1.1,paste i x.1.2 x.2.1),x.2.2)
  invFun y := ((y.1.1,fun k => y.1.2 k.val),(fun k => y.1.2 k.val),y.2)
  left_inv x := by
    have h (k : {k : Fin m // k.val < i.val}) := k.property
    have g (k : {k : Fin m // i.val ≤ k.val}) := k.property
    simp only [before i _ _ _ (h _),after i _ _ _ (g _)]
  right_inv y := by
    have h : paste i (fun k => y.1.2 k.val) (fun k => y.1.2 k.val) = y.1.2 := by
      funext k;unfold paste;split <;> rfl
    simp only [h]

def switch (c : Rest i) : Rest i :=
  (fun k => if k.val.val = i.val then !c.1 k else c.1 k,c.2)
def reverse : Equiv.Perm (Rest i) where
  toFun c := (c.1,!c.2)
  invFun c := (c.1,!c.2)
  left_inv c := by simp
  right_inv c := by simp

def signAt (x : Front i) := parity i.castSucc (paste i x (fun _ => false))

theorem parity_eq (x : Front i) (c : Back i) :
    parity i.castSucc (paste i x c) = signAt i x := by
  unfold signAt parity
  refine prod_congr rfl fun k hk => ?_
  have h := (mem_filter.mp hk).2
  rw [before i _ _ _ h,before i _ _ _ h]

theorem parity_pair (x y : Front i) (c : Back i) :
    total (paste i x c) * total (paste i y c) = signAt i x * signAt i y := by
  rw [← parity_eq i x c,← parity_eq i y c,total,total,parity,parity,parity,parity,
    ← prod_mul_distrib,← prod_mul_distrib]
  symm
  apply prod_subset
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,k.isLt⟩
  intro k _ hk
  have hl : i.val ≤ k.val := by simpa using hk
  rw [after _ _ _ _ hl,after _ _ _ _ hl,bitSign_sq]

theorem paste_switch (x : Front i) (c : Rest i) :
    paste i x (switch i c).1 = turn i.castSucc (paste i x c.1) := by
  funext k
  by_cases h : k.val < i.val
  · rw [before _ _ _ _ h,turn,if_neg (show k.val ≠ i.castSucc.val from h.ne),before _ _ _ _ h]
  rw [after _ _ _ _ (le_of_not_gt h),turn,after _ _ _ _ (le_of_not_gt h)]
  rfl

def detector : Detector (Front i) (Rest i) where
  parity := signAt i
  sq _ := parity_sq _ _
  flip := switch i
  turn c := by
    refine Prod.ext ?_ rfl
    funext k
    change (if _ then !((switch i c).1 k) else (switch i c).1 k) = _
    simp only [switch]
    split <;> simp
  reflect := reverse i

def state (t : ℝ) := (lead m t).gibbs.relabel (relabel i)

theorem classical_bit (t : ℝ) : classicalBit (state i t) := by
  intro x y h
  rw [state,State.relabel_mat,submatrix_apply]
  exact lead_diagonal _ _ _ _ h

theorem covariance (t : ℝ) : (detector i).symmetry (state i t) := by
  intro a x y c
  have h := lead_reflected m (profile (m+1) t) a (paste i x c.1) c.2 a
    (paste i y (switch i c).1) c.2
  have he : total (paste i x c.1) * total (paste i y (switch i c).1) =
      -(signAt i x*signAt i y) := by
    rw [paste_switch,total_turn (show i.castSucc.val < m from i.isLt),mul_neg,parity_pair]
  rw [he] at h
  simp only [state,State.relabel_mat,submatrix_apply]
  exact h


end JointAreaLaws.Ray
