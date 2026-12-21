import JointAreaLaws.Scan.Count

/-! Returning a fixed-size basis with zeros in the unused columns and bounding the projection residual for every sheet. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Wire Kernel
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {d r : ℕ} {δ : ℝ}

def frame (d : ℕ) (L : Log J A) : Matrix A (Fin d) ℂ :=
  Matrix.of fun a i => if h : i.val < L.length then (L.get ⟨i,h⟩).2 a else 0

omit [Fintype A] in
theorem complement_eq (L : Log J A) (a b : A) :
    (1-complement L) a b = ∑ i : Fin L.length,(L.get i).2 a * star ((L.get i).2 b) := by
  induction L with
  | nil => simp [complement]
  | cons p L ih =>
    rw [complement,show (1:Op A) - (complement L - proj p.2) =
      proj p.2 + (1-complement L) by abel,Matrix.add_apply,ih]
    exact (Fin.sum_univ_succ (n := L.length) (fun i => ((p::L).get i).2 a *
      star (((p::L).get i).2 b))).symm

omit [Fintype A] in
theorem frame_eq {L : Log J A} (h : L.length ≤ d) :
    frame d L * (frame d L)ᴴ = 1 - complement L := by
  ext a b
  rw [complement_eq,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    have hh : ¬i.val < L.length := fun he => hi ⟨⟨i,he⟩,rfl⟩
    simp [frame,hh]
  intro i
  simp [frame,i.isLt]

variable [DecidableEq B] [DecidableEq J] [Fintype J]
    {M : J → Matrix A B ℂ} {L : Log (J × B) A} {l : List (J × B)}

omit [DecidableEq A] [DecidableEq B] in
theorem hs_cols (P : Matrix A B ℂ) : matHsNorm P ^ 2 = ∑ b,len (P.col b)^2 := by
  simp only [matHsNorm_sq,matHsNormSq_eq_sum,len_sq,mass]
  rw [sum_comm];rfl

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem mulcol (Q : Op A) (M : Matrix A B ℂ) (b : B) :
    (Q*M).col b = Q *ᵥ M.col b := by funext a;rfl

structure Fit (M : J → Matrix A B ℂ) (U : Matrix A (Fin d) ℂ) (δ : ℝ) : Prop where
  small : opNorm U ≤ 1
  projection : Orthogonal (U*Uᴴ)
  error : ∀ j, matHsNorm ((1-U*Uᴴ)*M j) ≤ √(Fintype.card B:ℝ)*(2*δ)

theorem Pass.fit (h : Pass (columns M) δ l L) (hd : 0 < δ) (hl : ∀ i,i ∈ l)
    (hr : 0 < r) (hm : ∀ j,Thin (M j) r (δ/2)) (hg : Fintype.card J*(r-1) ≤ d) :
    Fit M (frame d L) δ := by
  have ht := h.record hd
  have he := frame_eq ((ht.bound hd hr hm).trans hg)
  refine ⟨?_,he.symm ▸ ht.good.compl,?_⟩
  · have hh := opNorm_conjTranspose_mul_self (frame d L)ᴴ
    rw [conjTranspose_conjTranspose,opNorm_conjTranspose,he] at hh
    nlinarith [ht.good.compl.small]
  intro j
  rw [he,sub_sub_cancel]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs_cols,mul_pow,sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : B,(2*δ)^2 :=
      sum_le_sum fun b _ => by
        rw [mulcol]
        exact pow_le_pow_left₀ (len_nn _) (h.complete hd (j,b) (hl (j,b))) 2
    _ = _ := by simp


end JointAreaLaws.Scan
