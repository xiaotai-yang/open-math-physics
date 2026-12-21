import ThermalSeparability.Quantum.Path

/-!
# Appending a purifying register

In a matrix with row (A, N̄), right multiplication by the rectangular
environment matrix implements the map on B. The identity on the retained
rows is exact, even for nonzero rotation parameter.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]

section
omit [Fintype A] [Fintype B] [Fintype G]

def foldEquiv (A B G : Type) :
    (A × (A × B)) × ((B × G) × G) ≃ ((A × B) × G) × ((A × B) × G) where
  toFun p := (((p.1.1,p.2.1.1),p.2.1.2),(p.1.2,p.2.2))
  invFun p := ((p.1.1.1,p.2.1),((p.1.1.2,p.1.2),p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def foldSmallEquiv (A B : Type) : (A × (A × B)) × B ≃ (A × B) × (A × B) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def environment (R : Op (B × G)) : Matrix B ((B × G) × G) ℂ :=
  Matrix.of fun i j => R j.1 (i,j.2)

theorem retain_sub (X Y : Op ((A × B) × G)) : retain (X-Y) = retain X - retain Y := rfl

theorem retainSmall_sub (X Y : Op (A × B)) :
    retainSmall (X-Y) = retainSmall X - retainSmall Y := rfl

end

theorem retain_hs (X : Op ((A × B) × G)) :
    matHsNorm (retain X) = matHsNorm X := by
  unfold matHsNorm
  rw [matHsNormSq_eq_sum,matHsNormSq_eq_sum]
  exact congrArg Real.sqrt (by
    simpa only [Fintype.sum_prod_type] using
      (foldEquiv A B G).sum_comp (fun ij => ‖X ij.1 ij.2‖ ^ 2))

theorem retainSmall_hs (X : Op (A × B)) :
    matHsNorm (retainSmall X) = matHsNorm X := by
  unfold matHsNorm
  rw [matHsNormSq_eq_sum,matHsNormSq_eq_sum]
  exact congrArg Real.sqrt (by
    simpa only [Fintype.sum_prod_type] using
      (foldSmallEquiv A B).sum_comp (fun ij => ‖X ij.1 ij.2‖ ^ 2))

theorem environment_sq (R : Op (B × G)) :
    environment R * (environment R)ᴴ = (matPtrace2 (Rᴴ*R))ᵀ := by
  ext i j : 1
  simp only [Matrix.mul_apply,environment,conjTranspose_apply,of_apply,
    transpose_apply,matPtrace2,Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset B))]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp only [mul_comm]

variable [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem retain_append (R : Op (B × G)) (X : Op (A × B)) :
    retain (tailOp A B G R * fstOp (A × B) G X) = retainSmall X * environment R := by
  rw [tail_eq,fst_eq]
  ext ⟨a,n⟩ ⟨⟨b,g⟩,g'⟩ : 1
  simp only [retain,retainSmall,environment,of_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,submatrix_apply,Equiv.prodAssoc_apply,kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  simp [mul_comm]

/-- The new G label is the input column at the G leg of R. -/
def rotatedInsert (τ : State (B × G)) (μ : State B) (z : ℂ) :=
  cp τ z * fstOp B G (cp μ (-z))

theorem rotated_iso {τ : State (B × G)} {μ : State B} (hp : μ.Faithful)
    (hm : (left τ).mat = μ.mat) {z : ℂ} (hz : z.re = 1/2) :
    let R := environment (rotatedInsert τ μ z)
    R * Rᴴ = 1 := by
  intro R
  have h1 : star z + z = 1 := by apply Complex.ext <;> norm_num [hz]
  have h2 : star (-z) + 1 + -z = 0 := by
    rw [star_neg,← h1]; ring
  have he : (cp τ z)ᴴ * cp τ z = τ.mat := by rw [cp_star,cp_mul,h1,cp_one]
  let e := Equiv.refl (B × G)
  have hm' : restrictTo e τ.mat = μ.mat := by
    rw [←hm,left_mat]; rfl
  have hs : matPtrace2 ((rotatedInsert τ μ z)ᴴ * rotatedInsert τ μ z) = 1 := by
    rw [rotatedInsert,conjTranspose_mul,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (cp τ z)ᴴ,he, ← embed_star, cp_star]
    change restrictTo e (includeAt e _ * τ.mat * includeAt e _) = _
    rw [restrict_mul,restrict_mul', hm',← cp_one μ,cp_mul,cp_mul,h2,cp_full μ hp]
  rw [show R = _ from rfl,environment_sq,hs,transpose_one]

def recovered (ρ : State ((A × B) × G)) (z : ℂ) :=
  tailOp A B G (rotatedInsert (right (ungroup ρ)) (right (left ρ)) z) *
    fstOp (A × B) G (cp (left ρ) z)

theorem recovered_gram {ρ : State ((A × B) × G)} (hp : ρ.Faithful)
    {z : ℂ} (hz : z.re = 1/2) :
    gram (retain (recovered ρ z)) = gram (retainSmall (cp (left ρ) z)) := by
  rw [recovered,retain_append]
  exact gram_iso _ (rotated_iso (faithful_right (faithful_left hp)) (same_middle ρ) hz)

theorem recovered_hs {ρ : State ((A × B) × G)} (hp : ρ.Faithful)
    {z : ℂ} (hz : z.re = 1/2) : matHsNorm (recovered ρ z) = 1 := by
  rw [← retain_hs]
  exact hs_one_of_gram (recovered_gram hp hz) (by rw [retainSmall_hs,cp_half_hs _ hz])

end ThermalSeparability
