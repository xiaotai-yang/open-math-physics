import JointAreaLaws.Kernel.Family

/-! Tests against arbitrary unit vectors commute with multiplying by contractive coordinate changes on the two history spaces. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Wire
variable {A B C D I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq I]
    {r : ℕ} {δ : ℝ}

def Vectors (U : Matrix A I ℂ) := ∀ i, len (fun a => U a i) ≤ 1

def Thin (M : Matrix A B ℂ) (r : ℕ) (δ : ℝ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = r →
    ∀ (U : Matrix A I ℂ) (V : Matrix B I ℂ), Vectors U → Vectors V →
      ‖(Uᴴ*M*V).det‖ ≤ δ^r

omit [Fintype I] [DecidableEq I] in
theorem Vectors.mul {U : Matrix A I ℂ} (h : Vectors U) {P : Matrix C A ℂ} (hp : opNorm P ≤ 1) :
    Vectors (P*U) := by
  intro i
  change len (P *ᵥ fun a => U a i) ≤ 1
  exact (opNorm_mulVec_le P (WithLp.toLp 2 (fun a => U a i))).trans
    (mul_le_one₀ hp (len_nn _) (h _))

theorem Thin.restrict {M : Matrix A B ℂ} (h : Thin M r δ)
    {P : Matrix A C ℂ} {Q : Matrix B D ℂ} (hp : opNorm P ≤ 1) (hq : opNorm Q ≤ 1) :
    Thin (Pᴴ*M*Q) r δ := by
  intro I _ _ hi U V hu hv
  have he := h I hi (P*U) (Q*V) (hu.mul hp) (hv.mul hq)
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using he

omit [DecidableEq A] [DecidableEq B] in
theorem Thin.adj {M : Matrix A B ℂ} (h : Thin M r δ) : Thin Mᴴ r δ := by
  intro I _ _ hi U V hu hv
  have he := h I hi V U hv hu
  rw [show Uᴴ*Mᴴ*V = (Vᴴ*M*U)ᴴ by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc],
    det_conjTranspose,norm_star]
  exact he

omit [DecidableEq A] [DecidableEq B] in
theorem Thin.mono {M : Matrix A B ℂ} (h : Thin M r δ) {t : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t) :
    Thin M r t :=
  fun I _ _ hi U V hu hv => (h I hi U V hu hv).trans (pow_le_pow_left₀ hd ht _)

omit [DecidableEq A] in
theorem end_mass {l : A → ℝ} {u : A → ℂ} {p : ℝ} (hp : 0 ≤ p)
    (hl : ∑ a,l a^2 ≤ p^2) (hu : len u ≤ 1) : ∑ a, ‖u a‖*‖(l a:ℂ)‖ ≤ p := by
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) hp
  have he : ∑ i,‖(l i:ℂ)‖^2 ≤ p^2 := by simpa [Real.norm_eq_abs] using hl
  rw [← show len u^2 = ∑ i,‖u i‖^2 from len_sq _]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    (pow_le_one₀ (len_nn _) hu)).trans he

omit [DecidableEq A] in
theorem end_entry {l : A → ℝ} {u : A → ℂ} {p t : ℝ} (hp : 0 ≤ p)
    (hl : ∑ a,l a^2 ≤ p^2) (hu : len u ≤ 1)
    (f : A → ℂ) (hf : ∀ a,‖f a‖ ≤ t) (ht : 0 ≤ t) :
    ‖∑ a,u a * (l a:ℂ) * f a‖ ≤ p*t := by
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (end_mass hp hl hu) ht)
  rw [Finset.sum_mul]
  exact sum_le_sum fun a _ => by rw [norm_mul,norm_mul];gcongr;apply hf

omit [DecidableEq A] in
theorem len_star (u : A → ℂ) : len (star u) = len u := by
  apply (sq_eq_sq₀ (len_nn _) (len_nn _)).mp
  simp [len_sq,mass]


end JointAreaLaws.Kernel
