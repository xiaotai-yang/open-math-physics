import JointAreaLaws.Scan.Frame

/-! Two independent scans of the stacked sheets give a deterministic reduction on both history spaces. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel
variable {A B J X : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype X] [DecidableEq X] {d r : ℕ} {δ : ℝ}

open scoped Matrix.Norms.Frobenius in
omit [DecidableEq A] [DecidableEq B] in
theorem hs_triangle_rect (P Q : Matrix A B ℂ) :
    matHsNorm (P+Q) ≤ matHsNorm P + matHsNorm Q := by
  have h (M : Matrix A B ℂ) : matHsNorm M = ‖M‖ := by
    simp only [matHsNorm,matHsNormSq_eq_sum,frobenius_norm_def,sqrt_eq_rpow,Real.rpow_two]
  simp only [h]
  exact norm_add_le _ _

theorem Fit.both {M : J → Matrix A B ℂ}
    {U : Matrix A (Fin d) ℂ} {V : Matrix B (Fin d) ℂ}
    (hu : Fit M U δ) (hv : Fit (fun j => (M j)ᴴ) V δ) (j : J) :
    matHsNorm ((U*Uᴴ)*M j*(V*Vᴴ) - M j) ≤
      √(Fintype.card B:ℝ)*(2*δ) + √(Fintype.card A:ℝ)*(2*δ) := by
  have hr := hv.error j
  rw [← matHsNorm_conjTranspose,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hr
  have hg := (matHsNorm_mul_le_opNorm_mul_hsNorm (U*Uᴴ) (M j*(1-V*Vᴴ))).trans
    ((mul_le_of_le_one_left (matHsNorm_nonneg _) hu.projection.small).trans hr)
  have hl := (hs_triangle_rect _ _).trans (add_le_add (hu.error j) hg)
  have he : (1-U*Uᴴ)*M j + U*Uᴴ*(M j*(1-V*Vᴴ)) = -((U*Uᴴ)*M j*(V*Vᴴ) - M j) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_assoc];
    simp only [Matrix.mul_assoc];abel
  have hn (M : Matrix A B ℂ) : matHsNorm (-M) = matHsNorm M := by
    simp [matHsNorm,matHsNormSq_eq_sum]
  rwa [he,hn] at hl

def slices (M : Table A B X) (p : X × X) := sheet M p.1 p.2

def adj (M : J → Matrix A B ℂ) (j : J) := (M j)ᴴ

def compress (M : Table A B X) (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ) :=
  push Uᴴ Vᴴ M

structure Reduction (M : Table A B X) (U : Matrix A (Fin d) ℂ) (V : Matrix B (Fin d) ℂ)
    (δ : ℝ) : Prop where
  left : Fit (slices M) U δ
  right : Fit (adj (slices M)) V δ

theorem Reduction.drop {M : Table A B X} {U : Matrix A (Fin d) ℂ} {V : Matrix B (Fin d) ℂ}
    (h : Reduction M U V δ) (hd : 0 ≤ δ) :
    size (push U V (compress M U V) - M) ≤
      Fintype.card X * (√(Fintype.card B:ℝ)*(2*δ) + √(Fintype.card A:ℝ)*(2*δ)) := by
  rw [compress,push_push]
  refine size_bound (by positivity) fun i j => ?_
  rw [sheet_sub,sheet_push,conjTranspose_mul,conjTranspose_conjTranspose]
  exact h.left.both h.right (i,j)

def Scanned (M : J → Matrix A B ℂ) (δ : ℝ) (U : Matrix A (Fin d) ℂ) :=
  ∃ (l : List (J × B)) (L : Log (J × B) A), (∀ i,i ∈ l) ∧
    Pass (columns M) δ l L ∧ U = frame d L

theorem Scanned.fit [Fintype J] [DecidableEq J] {M : J → Matrix A B ℂ}
    {U : Matrix A (Fin d) ℂ} (h : Scanned M δ U) (hd : 0 < δ) (hr : 0 < r)
    (hm : ∀ j,Thin (M j) r (δ/2)) (hg : Fintype.card J*(r-1) ≤ d) : Fit M U δ := by
  obtain ⟨l,L,hl,hs,rfl⟩ := h
  exact hs.fit hd hl hr hm hg

omit [DecidableEq B] in
theorem scanned [Fintype J] (M : J → Matrix A B ℂ) (d : ℕ) (hd : 0 < δ) :
    ∃ U : Matrix A (Fin d) ℂ,Scanned M δ U := by
  classical
  let l := (univ : Finset (J × B)).toList
  exact ⟨_,l,_,by simp [l],exact_pass hd (columns M) l,rfl⟩

theorem reduce {M : Table A B X} (hd : 0 < δ) (hr : 0 < r)
    (hg : Fintype.card X^2*(r-1) ≤ d) (hm : ∀ i j,Thin (sheet M i j) r (δ/2))
    {U : Matrix A (Fin d) ℂ} {V : Matrix B (Fin d) ℂ}
    (hu : Scanned (slices M) δ U) (hv : Scanned (adj (slices M)) δ V) :
    Reduction M U V δ := by
  have he : Fintype.card (X × X)*(r-1) ≤ d := by rwa [Fintype.card_prod,← sq]
  exact ⟨hu.fit hd hr (fun j => hm j.1 j.2) he,hv.fit hd hr (fun j => (hm j.1 j.2).adj) he⟩


end JointAreaLaws.Scan
