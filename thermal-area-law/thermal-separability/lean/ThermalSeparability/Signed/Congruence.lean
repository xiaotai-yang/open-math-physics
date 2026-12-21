import ThermalSeparability.Signed.Weight

/-!
# Moving a weight through a link

Conjugation on the input leg of a Choi matrix becomes transposed
conjugation on the state. The formulas also apply to a rectangular
compression of the purifying space.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {A B C X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]

def onReference (P : Matrix X B ℂ) (D : Op (X × C)) : Op (B × C) :=
  (P ⊗ₖ (1:Op C))ᴴ * D * (P ⊗ₖ (1:Op C))

def onInput (P : Op B) (Z : Op (A × B)) : Op (A × B) :=
  sndOp A B Pᵀ * Z * (sndOp A B Pᵀ)ᴴ

omit [Fintype B] [DecidableEq X] [DecidableEq B] in
theorem ref_entry (P : Matrix X B ℂ) (D : Op (X × C)) (i j : B × C) :
    onReference P D i j =
      ∑ u, ∑ v, star (P u i.1) * D (u,i.2) (v,j.2) * P v j.1 := by
  simp [onReference,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply, mul_ite,ite_mul,apply_ite (starRingEnd ℂ),Finset.sum_mul,
    conjTranspose_apply]
  rw [sum_comm]

omit [Fintype B] [DecidableEq X] [DecidableEq B] in
theorem ref_pt (P : Matrix X B ℂ) (D : Op (X × C)) :
    ptRight (onReference P D) = onReference P (ptRight D) := by
  ext i j : 1
  simp only [ptRight,of_apply,ref_entry]

omit [Fintype B] [DecidableEq X] [DecidableEq B] in
theorem ref_reduce (P : Matrix X B ℂ) (D : Op (X × C)) :
    matPtrace2 (onReference P D) = Pᴴ * matPtrace2 D * P := by
  ext i j : 1
  simp only [matPtrace2,ref_entry, Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset C)) (t := (univ : Finset X))]
  rw [sum_comm]

omit [DecidableEq X] [DecidableEq B] in
theorem ref_comp (P : Matrix X B ℂ) {Y : Type} [Fintype Y] (Q : Matrix B Y ℂ)
    (D : Op (X × C)) :
    onReference Q (onReference P D) = onReference (P*Q) D := by
  have he : (P*Q) ⊗ₖ (1:Op C) = (P ⊗ₖ (1:Op C)) * (Q ⊗ₖ (1:Op C)) := by
    rw [← mul_kronecker_mul,one_mul]
  rw [onReference,onReference,onReference,he,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem input_comp (P Q : Op B) (Z : Op (A × B)) :
    onInput Q (onInput P Z) = onInput (P*Q) Z := by
  rw [onInput,onInput,onInput,transpose_mul,map_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem input_trace (P : Op B) (Z : Op (A × B)) :
    matPtrace1 (sndOp A B P * Z * (sndOp A B P)ᴴ) =
      P * matPtrace1 Z * Pᴴ := by
  rw [←embed_star,ptr_right,ptr_left]

theorem input_psd (P : Op B) {Z : Op (A × B)} (hz : Z.PosSemidef) :
    (onInput P Z).PosSemidef := hz.mul_mul_conjTranspose_same _

theorem move_link (P : Op B) (Z : Op (A × B)) (D : Op (B × C)) :
    link Z (onReference P D) = link (onInput Pᴴ Z) D := by
  ext ⟨i,c⟩ ⟨j,d⟩ : 1
  simp only [link,of_apply,ref_entry,onInput,snd_eq,spectator_entry,transpose_apply,
    Finset.mul_sum,Finset.sum_mul]
  have swap (f : B → B → B → B → ℂ) :
      (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
    simpa only [Fintype.sum_prod_type] using
      (sum_comm (s := (univ : Finset (B × B))) (t := (univ : Finset (B × B)))
        (f := fun s t => f s.1 s.2 t.1 t.2))
  rw [swap]
  simp only [conjTranspose_apply,star_star,mul_left_comm,mul_comm]

theorem normalize_signed {P : Op B} {D : Op (B × C)} (hd : D.IsHermitian)
    (h₁ : Pᴴ * matPtrace2 (matAbs D) * P ≤ 1)
    (h₂ : Pᴴ * matPtrace2 (matAbs (ptRight D)) * P ≤ 1) :
    Signed (onReference P D) := by
  have h (Y : Op (B × C)) (hy : Y.IsHermitian) (hp : Pᴴ * matPtrace2 (matAbs Y) * P ≤ 1) :
      SubChoi (onReference P Y) := by
    have he : (onReference P Y).IsHermitian := by
      rw [IsHermitian,onReference,conjTranspose_mul,conjTranspose_mul,
        conjTranspose_conjTranspose,hy.eq,Matrix.mul_assoc]
    exact ⟨he,onReference P (matAbs Y),cover_sandwich (abs_cover hy) _,by rwa [ref_reduce]⟩
  exact ⟨h _ hd h₁, by rw [ref_pt];exact h _ (ptRight_herm hd) h₂⟩

end ThermalSeparability
