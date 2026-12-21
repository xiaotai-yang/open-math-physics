import ThermalSeparability.Quantum.Rotate

/-! Both ways to return to zero. The common surviving unitary cancels
in the trace norm after taking the Gram matrices. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

section
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]

theorem gram_bridge {U : Op α} (hu : U ∈ unitaryGroup α ℂ)
    (A A' X : Matrix α β ℂ) (B B' Y : Matrix α γ ℂ)
    (ha : gram A' = U * gram A * Uᴴ) (hb : gram B' = U * gram B * Uᴴ)
    (ha' : matHsNorm A' = 1) (hb' : matHsNorm B' = 1)
    (hx : matHsNorm X = 1) (hy : matHsNorm Y = 1) :
    trNorm (gram A - gram B) ≤ trNorm (gram X - gram Y) + 2*matHsNorm (X-A') +
      2*matHsNorm (Y-B') := by
  rw [← tr_iso_diff hu, ← ha, ← hb]
  have e : matHsNorm (A'-X) = matHsNorm (X-A') := by
    simp only [matHsNorm,matHsNormSq_eq_sum, Matrix.sub_apply, norm_sub_rev (A' _ _) (X _ _)]
  have h₁ := gram_error A' X
  have h₂ := gram_error Y B'
  rw [e,ha',hx,one_add_one_eq_two] at h₁
  rw [hy,hb',one_add_one_eq_two] at h₂
  linarith [tr_triangle (gram A') (gram X) (gram B'),tr_triangle (gram X) (gram Y) (gram B')]

end

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]
  {ρ : State ((A × B) × G)}

theorem time_bridge {U : Op (A × A × B)} (hu : U ∈ unitaryGroup _ ℂ)
    (P : Op ((A × B) × G)) (Q : Op (A × B))
    (hp : matHsNorm P = 1) (hq : matHsNorm Q = 1)
    (hP : gram (retain P) = U * gram (retain (ρ.eval sqrt)) * Uᴴ)
    (hQ : gram (retainSmall Q) = U * gram (retainSmall ((left ρ).eval sqrt)) * Uᴴ)
    (t : ℝ) :
    kms ρ ≤ rotatedDistance ρ t + 2 * matHsNorm (cp ρ (edge t) - P) +
      2 * matHsNorm (cp (left ρ) (edge t) - Q) := by
  have h := gram_bridge hu _ _ (retain (cp ρ (edge t))) _ _
    (retainSmall (cp (left ρ) (edge t))) hP hQ
    ((retain_hs _).trans hp) ((retainSmall_hs _).trans hq)
    ((retain_hs _).trans (cp_half_hs ρ (edge_re t)))
    ((retainSmall_hs _).trans (cp_half_hs _ (edge_re t)))
  rw [← retain_sub,← retainSmall_sub,retain_hs,retainSmall_hs] at h
  exact h

omit [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G] in
theorem fromRight_sub (X Y : Op (A × B × G)) :
    fromRight (X-Y) = fromRight X - fromRight Y := rfl

theorem time_left (hp : ρ.Faithful) (t : ℝ) :
    kms ρ ≤ rotatedDistance ρ t + 2 * turn (ungroup ρ) t + 2 * turn (left ρ) t := by
  let σ := ungroup ρ
  let μ := left ρ
  let U := cp (left σ) (axis t)
  let V := cp (right σ) (axis t)
  let W := cp (right μ) (axis t)
  have hl : (left σ).mat = (left μ).mat := by
    ext i j : 1
    simp only [σ, μ,left_mat,ungroup,State.relabel_mat,matPtrace2,
      submatrix_apply,Fintype.sum_prod_type]
    rfl
  have hv : V ∈ unitaryGroup _ ℂ := cp_unitary _ (faithful_right (faithful_ungroup hp)) t
  have hw : W ∈ unitaryGroup _ ℂ := cp_unitary _ (faithful_right (faithful_left hp)) t
  have hu : U ∈ unitaryGroup _ ℂ := cp_unitary _ (faithful_left (faithful_ungroup hp)) t
  have ue : cp (left μ) (axis t) = U := by
    rw [cp_exp (faithful_left (faithful_left hp)),show U = _ from
      cp_exp (faithful_left (faithful_ungroup hp)) _,(left μ).eval_congr (left σ) hl.symm]
  let P := fromRight (separate σ (axis t) * σ.eval sqrt)
  let Q := separate μ (axis t) * μ.eval sqrt
  have hP : matHsNorm P = 1 :=
    (hs_reindex _ (Equiv.prodAssoc A B G) (Equiv.prodAssoc A B G)).trans
      ((matHsNorm_mul_unitary_left (separate_unit (faithful_ungroup hp) t) _).trans (root_hs _))
  have hQ : matHsNorm Q = 1 :=
    (matHsNorm_mul_unitary_left (separate_unit (faithful_left hp) t) _).trans (root_hs _)
  have ep : matHsNorm (cp ρ (edge t) - P) = turn σ t := by
    unfold P
    rw [← fromRight_cp ρ,show ungroup ρ = σ by rfl,← fromRight_sub]
    exact hs_reindex _ (Equiv.prodAssoc A B G) (Equiv.prodAssoc A B G)
  have eq : matHsNorm (cp μ (edge t) - Q) = turn μ t := rfl
  rw [show ungroup ρ = σ by rfl, show left ρ = μ by rfl, ← ep, ← eq]
  refine time_bridge (embed_unitary (fstOp A (A × B)) hu) P Q hP hQ ?_ ?_ t
  · unfold P
    rw [fromRight_mul,show σ = ungroup ρ by rfl, fromRight_root]
    change gram (retain (fromRight (U ⊗ₖ V) * _)) = _
    rw [full_left, gram_equiv (embed_unitary _ (unitary_transpose hv)), gram_rotate]
  · unfold Q separate
    rw [ue,small_left,gram_equiv (unitary_transpose hw),gram_rotate]

theorem time_right (hp : ρ.Faithful) (t : ℝ) :
    kms ρ ≤ rotatedDistance ρ t + 2 * turn ρ t := by
  let U := cp (left ρ) (axis t)
  let V := cp (right ρ) (axis t)
  have hu : U ∈ unitaryGroup _ ℂ := cp_unitary _ (faithful_left hp) t
  have hv : V ∈ unitaryGroup _ ℂ := cp_unitary _ (faithful_right hp) t
  let P := ρ.eval sqrt * separate ρ (axis t)
  have hP : matHsNorm P = 1 :=
    (matHsNorm_mul_unitary_right (separate_unit hp t) _).trans (root_hs _)
  have h := time_bridge (ρ := ρ) (embed_unitary (sndOp A (A × B)) (unitary_transpose hu))
    P (cp (left ρ) (edge t)) hP (cp_half_hs _ (edge_re t)) (by
      unfold P separate
      rw [full_right,gram_equiv (embed_unitary _ hv),gram_rotate]) (by
      rw [edge_split',small_right,gram_rotate]) t
  have hz : matHsNorm (0 : Op (A × B)) = 0 := by simp [matHsNorm,matHsNormSq,matInner]
  rw [sub_self,hz,mul_zero,add_zero] at h
  rw [← turn_other hp]
  exact h

end ThermalSeparability
