import JointAreaLaws.Input.Lookup
import JointAreaLaws.Perturb.Trace

/-! The rational table used by the simulator. A symmetric average enforces Hermiticity for energy terms and one scalar shrink keeps the probes contractive. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d p k : ℕ} {Λ : Box 1 d} {Z : Λ.Region} {M : Op Λ.Config}

def adj (F : ℕ → ℕ → Gaussian) (i j : ℕ) := Gaussian.conj (F j i)
def symmetric (F : ℕ → ℕ → Gaussian) (i j : ℕ) :=
  Gaussian.times (Gaussian.real (1/2)) (F i j + adj F i j)
def allowance (d k p : ℕ) := (d:ℝ)^k*(2*Rates.tiny p)
def shrink (d k p : ℕ) := 1/(1+(d:ℚ)^k*(2/(2:ℚ)^p))
def attenuate (d k p : ℕ) (F : ℕ → ℕ → Gaussian) (i j : ℕ) :=
  Gaussian.times (Gaussian.real (shrink d k p)) (F i j)

theorem shrink_eq (d k p : ℕ) : (shrink d k p:ℝ) = (1+allowance d k p)⁻¹ := by
  unfold shrink allowance Rates.tiny;push_cast;ring

theorem allowance_pos (d k p : ℕ) : 0 ≤ allowance d k p := by
  unfold allowance Rates.tiny;positivity

theorem dim (Λ : Box 1 d) : (1:ℝ) ≤ d := by
  exact_mod_cast (Nat.succ_pos _).trans_le (Λ.bound (fun _ => 0))

theorem allowance_mono (hd : (1:ℝ) ≤ d) {m : ℕ} (h : m ≤ k) :
    allowance d m p ≤ allowance d k p :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd h) (by unfold Rates.tiny;positivity)

def adjusted (p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) :=
  Λ.lift Z (blockOf Z (symmetric (Table.read d p (record p Z M))))

def fixedProbe (k p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) :=
  Λ.lift Z (blockOf Z (attenuate d k p (Table.read d p (record p Z M))))

theorem sym_eq (F : ℕ → ℕ → Gaussian) :
    blockOf Z (symmetric F) = (1/2:ℂ) • (blockOf Z F+(blockOf Z F)ᴴ) := by
  ext a b
  simp [blockOf,symmetric,adj,Code.Gaussian.value_conj]

theorem adjusted_eq (p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) :
    let L := Λ.lift Z (localRead p Z M)
    adjusted p Z M = (1/2:ℂ) • (L+Lᴴ) := by
  intro L
  let e := onFactor (Λ.split Z).symm
  rw [adjusted,sym_eq]
  change e ((1/2:ℂ) • (localRead p Z M + (localRead p Z M)ᴴ)) = _
  rw [map_smul,map_add,embed_star];rfl

theorem adjusted_h (p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) :
    (adjusted p Z M).IsHermitian := by
  rw [adjusted_eq,Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]
  norm_num

theorem adjusted_error (p : ℕ) (hm : Λ.Supported Z M) (hv : M.IsHermitian) :
    ‖adjusted p Z M-M‖ ≤ allowance d Z.card p := by
  let L := Λ.lift Z (localRead p Z M)
  have ht := lifted_error p hm
  have he : adjusted p Z M-M = (1/2:ℂ) • ((L-M)+(L-M)ᴴ) := by
    rw [adjusted_eq,conjTranspose_sub,hv.eq]
    change (1/2:ℂ) • (L+Lᴴ)-M = _
    module
  rw [he,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
  rw [l2_opNorm_conjTranspose]
  norm_num
  unfold allowance L
  linarith

theorem fixed_eq (k p : ℕ) (Z : Λ.Region) (M : Op Λ.Config) :
    fixedProbe k p Z M = (shrink d k p:ℂ) • Λ.lift Z (localRead p Z M) := by
  have he : blockOf Z (attenuate d k p (Table.read d p (record p Z M))) =
      (shrink d k p:ℂ) • localRead p Z M := by
    ext x y;simp [attenuate,blockOf,localRead]
  rw [fixedProbe,he]
  exact map_smul (onFactor (Λ.split Z).symm) _ _

theorem shrink_norm (d k p : ℕ) :
    ‖(shrink d k p:ℂ)‖ = (1+allowance d k p)⁻¹ := by
  rw [← Complex.ofReal_ratCast,Complex.norm_real,shrink_eq,Real.norm_of_nonneg]
  have := allowance_pos d k p;positivity

theorem fixed_bound (p : ℕ) (hk : Z.card ≤ k) (hm : Λ.Supported Z M) (hv : ‖M‖ ≤ 1) :
    Perturb.Change M (fixedProbe k p Z M) (2*allowance d k p) := by
  let X := Λ.lift Z (localRead p Z M)
  let t := allowance d k p
  have ht := allowance_pos d k p
  have hp : 0 < 1+t := by unfold t;positivity
  have he : ‖X-M‖ ≤ t := (lifted_error p hm).trans (allowance_mono (dim Λ) hk)
  have hx : ‖X‖ ≤ 1+t := by linarith [norm_sub_norm_le X M]
  have hy : ‖fixedProbe k p Z M‖ ≤ 1 := by
    rw [fixed_eq,norm_smul,shrink_norm,inv_mul_le_iff₀ hp,mul_one];exact hx
  refine ⟨hv,hy,?_⟩
  have hq : X = ((1+t:ℝ):ℂ) • fixedProbe k p Z M := by
    rw [fixed_eq,← Complex.ofReal_ratCast,shrink_eq,smul_smul,
      ← Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',Complex.ofReal_one,one_smul]
  have hh : ‖fixedProbe k p Z M-X‖ ≤ t := by
    rw [hq,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,sub_add_cancel_left,
      norm_neg,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans ((add_le_add hh he).trans_eq (two_mul _).symm)


end JointAreaLaws.Input
