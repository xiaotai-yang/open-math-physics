import JointAreaLaws.Sharp.Probe
import JointAreaLaws.Wire.Order

/-! Padded orthogonal projections for a rectangular unfolding. The zero singular space is discarded exactly. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {d : ℕ}

def IsFrame (U : Matrix J (Fin d) ℂ) : Prop :=
  U * Uᴴ * (U * Uᴴ) = U * Uᴴ

theorem IsFrame.norm {U : Matrix J (Fin d) ℂ} (h : IsFrame U) : opNorm (U * Uᴴ) ≤ 1 :=
  Wire.projection_norm (by rw [conjTranspose_mul,conjTranspose_conjTranspose]) h

theorem IsFrame.complement {U : Matrix J (Fin d) ℂ} (h : IsFrame U) :
    opNorm (1-U * Uᴴ) ≤ 1 := by
  refine Wire.projection_norm ?_ ?_
  · rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,show U*Uᴴ*(U*Uᴴ)=_ from h,sub_self,sub_zero]

theorem embed_diagonal (f : J → ℂ) (h : (diagonal f).rank ≤ d) :
    ∃ U : Matrix J (Fin d) ℂ,U * Uᴴ = diagonal (fun i => if f i ≠ 0 then (1:ℂ) else 0) := by
  rw [rank_diagonal] at h
  let g : {i // f i ≠ 0} ↪ Fin d := (Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin])).some
  let U : Matrix J (Fin d) ℂ := Matrix.of fun i a =>
    if e : f i ≠ 0 then if g ⟨i,e⟩ = a then 1 else 0 else 0
  refine ⟨U,?_⟩
  ext i j
  by_cases hi : f i = 0
  · simp [Matrix.mul_apply,U,hi,diagonal_apply]
  by_cases hj : f j = 0
  · have hn : i ≠ j := by rintro rfl;contradiction
    simp [Matrix.mul_apply,U,hj,hn]
  have he : g ⟨j,hj⟩ = g ⟨i,hi⟩ ↔ i = j :=
    ⟨fun h => (congrArg Subtype.val (g.injective h)).symm,by rintro rfl;rfl⟩
  simp only [Matrix.mul_apply,U,of_apply,conjTranspose_apply,dif_pos hi,dif_pos hj,
    ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,he,diagonal_apply,if_pos hi]
  split <;> simp

omit [DecidableEq I] in
theorem diag_gram (M : Matrix I J ℂ) :
    ∃ V : Op J, V ∈ Matrix.unitaryGroup J ℂ ∧ ∃ f : J → ℂ,
      (M*V)ᴴ*(M*V) = diagonal f := by
  let h := posSemidef_conjTranspose_mul_self M
  let V := (h.1.eigenvectorUnitary : Op J)
  have hv : V ∈ Matrix.unitaryGroup J ℂ := h.1.eigenvectorUnitary.2
  refine ⟨V,hv,fun i => (h.1.eigenvalues i:ℂ),?_⟩
  have he : Mᴴ * M = V * diagonal (fun i => (h.1.eigenvalues i : ℂ)) * Vᴴ :=
    (hermFn_eq_spectral h.1).symm
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ]
  conv_lhs => rw [he]
  simp only [Matrix.mul_assoc,unitaryGroup_conjTranspose_mul hv,Matrix.mul_one]
  rw [← Matrix.mul_assoc,unitaryGroup_conjTranspose_mul hv,Matrix.one_mul]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem gram_zero {M : Matrix I J ℂ} {i : J} (h : (Mᴴ*M) i i = 0) (j : I) : M j i = 0 := by
  have he := congrArg Complex.re h
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.zero_re] at he
  have hh := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he j (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)

omit [DecidableEq I] in
theorem project_rank (M : Matrix I J ℂ) (h : M.rank ≤ d) :
    ∃ U : Matrix J (Fin d) ℂ,IsFrame U ∧ M*(U*Uᴴ) = M := by
  obtain ⟨V,hV,f,hg⟩ := diag_gram M
  have hl : (diagonal f).rank ≤ d := by
    rw [← hg];exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans h)
  obtain ⟨U,hu⟩ := embed_diagonal f hl
  let p := fun i => if f i ≠ 0 then (1:ℂ) else 0
  have hs : diagonal p * diagonal p = diagonal p := by
    rw [diagonal_mul_diagonal];congr 1;funext i;unfold p;split <;> simp
  have he : V*U*(V*U)ᴴ = V*diagonal p*Vᴴ := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V,hu]
  have hf : M*V*diagonal p = M*V := by
    ext a b;rw [mul_diagonal]
    by_cases hb : f b = 0
    · rw [gram_zero (M := M*V) (i := b) (by rw [hg,diagonal_apply_eq,hb]) a,zero_mul]
    rw [show p b = 1 from if_pos hb,mul_one]
  refine ⟨V*U,?_,?_⟩
  · rw [IsFrame,he,Matrix.mul_assoc (V*diagonal p),← Matrix.mul_assoc Vᴴ,
      ← Matrix.mul_assoc Vᴴ,unitaryGroup_conjTranspose_mul hV,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc V,hs]
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hf,Matrix.mul_assoc,unitaryGroup_mul_conjTranspose hV,Matrix.mul_one]

theorem project_error (M Y : Matrix I J ℂ) (h : Y.rank ≤ d) :
    ∃ U : Matrix J (Fin d) ℂ,IsFrame U ∧
      matHsNorm (M - M*(U*Uᴴ)) ≤ matHsNorm (M-Y) := by
  obtain ⟨U,hu,hy⟩ := project_rank Y h
  refine ⟨U,hu,?_⟩
  have he : M - M*(U*Uᴴ) = (M-Y)*(1-U*Uᴴ) := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hy];abel
  rw [he]
  exact (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
    (mul_le_of_le_one_right (matHsNorm_nonneg _) hu.complement)


end JointAreaLaws.Trains
