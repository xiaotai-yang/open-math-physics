import ThermalSeparability.Quantum.Gram

/-! Group the three tensor factors as (A B) G. Whenever the grouping
changes the equivalence is explicit, including on the mirror. -/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws CkgGap Real
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B G : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype G] [DecidableEq G]

theorem nonempty_state (ρ : State A) : Nonempty A := by
  by_contra! he
  have := ρ.sum
  simp at this

theorem mean_log (ρ : State A) : ρ.mean (ρ.eval log) = -(S ρ : ℂ) := by
  rw [State.mean_diag]
  simp only [State.eval, Matrix.mul_assoc, State.star_mul_U, mul_one]
  simp only [← Matrix.mul_assoc,State.star_mul_U,one_mul,diagonal_apply_eq,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,S,State.negEntropy,Complex.ofReal_neg,neg_neg]

theorem faithful_left {ρ : State (A × B)} (h : ρ.Faithful) : (left ρ).Faithful := by
  letI : Nonempty B := (nonempty_state ρ).map Prod.snd
  exact fun i => (posDef_matPtrace2 (pd_state h)).eigenvalues_pos i

theorem faithful_right {ρ : State (A × B)} (h : ρ.Faithful) : (right ρ).Faithful := by
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  exact fun i => (posDef_matPtrace1 (pd_state h)).eigenvalues_pos i

theorem faithful_relabel {ρ : State A} (h : ρ.Faithful) (e : B ≃ A) :
    (ρ.relabel e).Faithful := fun i => h (e i)

theorem faithful_ungroup {ρ : State ((A × B) × G)} (h : ρ.Faithful) :
    (ungroup ρ).Faithful := faithful_relabel h _

abbrev fstOp (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  leftOp A B

abbrev sndOp (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  onFactor (Equiv.prodComm A B)

abbrev tailOp (A B G : Type) [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G] :=
  onFactor ((Equiv.prodAssoc A B G).trans (Equiv.prodComm _ _))

theorem fst_eq (M : Op A) : fstOp A B M = M ⊗ₖ (1 : Op B) := rfl

theorem snd_eq (M : Op B) : sndOp A B M = (1 : Op A) ⊗ₖ M := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  exact mul_comm _ _

theorem tail_eq (M : Op (B × G)) :
    tailOp A B G M = ((1 : Op A) ⊗ₖ M).submatrix (Equiv.prodAssoc A B G)
      (Equiv.prodAssoc A B G) := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨c,d⟩,k⟩ : 1
  exact mul_comm _ _

theorem fst_snd (L : Op A) (R : Op B) :
    fstOp A B L * sndOp A B R = L ⊗ₖ R := by
  rw [fst_eq,snd_eq,← mul_kronecker_mul,mul_one,one_mul]

theorem snd_fst (L : Op A) (R : Op B) :
    sndOp A B R * fstOp A B L = L ⊗ₖ R := by
  rw [fst_eq,snd_eq,← mul_kronecker_mul,one_mul,mul_one]

theorem tail_middle (M : Op B) :
    tailOp A B G (fstOp B G M) = fstOp (A × B) G (sndOp A B M) := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨c,d⟩,k⟩ : 1
  rw [tail_eq,fst_eq,fst_eq,snd_eq]
  simp only [submatrix_apply,Equiv.prodAssoc_apply,kroneckerMap_apply,mul_assoc]

theorem mean_fst (ρ : State (A × B)) (M : Op A) :
    ρ.mean (fstOp A B M) = (left ρ).mean M := (left_mean _ _).symm

theorem mean_snd (ρ : State (A × B)) (M : Op B) :
    ρ.mean (sndOp A B M) = (right ρ).mean M := by rw [snd_eq,right_mean]

theorem mean_tail (ρ : State ((A × B) × G)) (M : Op (B × G)) :
    ρ.mean (tailOp A B G M) = (right (ungroup ρ)).mean M := by
  rw [right_mean, ungroup, ← ρ.relabel_mean (Equiv.prodAssoc A B G).symm (tailOp A B G M)]
  simp [tail_eq,submatrix_submatrix]

theorem same_middle (ρ : State ((A × B) × G)) :
    (left (right (ungroup ρ))).mat = (right (left ρ)).mat := by
  apply State.mat_ext
  intro M
  rw [← mean_fst, ← mean_tail, tail_middle,mean_fst,mean_snd]

theorem embed_unitary (e : Op A →⋆ₐ[ℂ] Op B) {M : Op A} (h : M ∈ unitaryGroup A ℂ) :
    e M ∈ unitaryGroup B ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,← embed_star,← map_mul,
    unitaryGroup_conjTranspose_mul h,map_one]

theorem product_unitary {U : Op A} {V : Op B}
    (hu : U ∈ unitaryGroup A ℂ) (hv : V ∈ unitaryGroup B ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (A × B) ℂ := matKron_unitary hu hv

theorem unitary_one (A : Type) [Fintype A] [DecidableEq A] :
    (1 : Op A) ∈ unitaryGroup A ℂ := by simp

theorem unitary_transpose {U : Op A} (hu : U ∈ unitaryGroup A ℂ) :
    Uᵀ ∈ unitaryGroup A ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
  have h := congrArg Matrix.transpose (unitaryGroup_mul_conjTranspose hu)
  rwa [transpose_mul,transpose_one,show Uᴴᵀ = Uᵀᴴ by rfl] at h

end ThermalSeparability
