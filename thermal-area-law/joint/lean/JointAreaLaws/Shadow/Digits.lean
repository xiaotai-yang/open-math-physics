import JointAreaLaws.Shadow.Values

/-! A common dyadic grid for a workspace of complex entries. Re-encoding a computed array loses at most two units in its last place. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Numeric Rates
variable {I : Type} {G : Gauge I} {C : Context I} {p : I → ℕ} {q : I → Gaussian} {x : I → Digit}

def encode (p : ℕ) (q : Gaussian) : Digit := (⌊q.1*2^p⌋,⌊q.2*2^p⌋)
def read (p : ℕ) (x : Digit) : Gaussian := (x.1/2^p,x.2/2^p)
def decoded (p : ℕ) (x : Digit) : ℂ := value (read p x)

theorem calc_encode (hp : Calc C p) (hs : Small C.r p) (h : Calc C q) :
    Calc C fun i => encode (p i) (q i) :=
  let ht := (Calc.const C 2).qpow hp hs
  (h.fst.qmul ht).floor.pair (h.snd.qmul ht).floor

theorem calc_read (hp : Calc C p) (hs : Small C.r p) (h : Calc C x) :
    Calc C fun i => read (p i) (x i) :=
  let ht := (Calc.const C 2).qpow hp hs
  (h.fst.ofInt.qdiv ht).pair (h.snd.ofInt.qdiv ht)

theorem times_decode (p : ℕ) (z : Digit) :
    Digit.val z = ((2:ℂ)^p) * decoded p z := by
  have h : ((2:ℂ)^p) ≠ 0 := by positivity
  unfold decoded value read
  push_cast
  rw [mul_add,mul_div_cancel₀ _ h,← mul_assoc,mul_div_cancel₀ _ h]
  apply Complex.ext <;> simp [Digit.val]

theorem scalar_round (p : ℕ) (q : ℚ) : |(⌊q*2^p⌋:ℝ)/2^p-(q:ℝ)| ≤ tiny p := by
  have he : (⌊q*2^p⌋:ℝ) ≤ (q:ℝ)*2^p := by exact_mod_cast Int.floor_le (q*2^p)
  have hf : (q:ℝ)*2^p < (⌊q*2^p⌋:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one (q*2^p)
  have hp : (0:ℝ)<2^p := by positivity
  rw [tiny,abs_le];constructor <;> field_simp <;> linarith

theorem round (p : ℕ) (q : Gaussian) :
    ‖decoded p (encode p q)-value q‖ ≤ 2*tiny p := by
  apply (norm_entry _).trans
  rw [two_mul]
  have hr (x : Gaussian) : (value x).re = (x.1:ℝ) := by simp [value]
  have hi (x : Gaussian) : (value x).im = (x.2:ℝ) := by simp [value]
  simp only [decoded,Complex.sub_re,Complex.sub_im,hr,hi,read,encode]
  push_cast
  exact add_le_add (scalar_round _ _) (scalar_round _ _)

theorem decode_length {m p : ℕ} {z : Digit} (h : ‖decoded p z‖ ≤ 2^m) :
    (bits z).length ≤ 4*(m+p)+8 := by
  have hv := Digit.height_le z
  rw [times_decode p z,norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num] at hv
  have hm : Digit.height z ≤ 2^(p+m) := by
    have ht : (Digit.height z:ℝ) ≤ 2^(p+m) :=
      (hv.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq (pow_add ..).symm
    exact_mod_cast ht
  have hs : (Digit.height z).size ≤ p+m+1 := Nat.size_le.mpr
    (hm.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega)))
  have ha := (Nat.size_le_size (show z.1.natAbs ≤ Digit.height z from le_max_left _ _)).trans hs
  have hb := (Nat.size_le_size (show z.2.natAbs ≤ Digit.height z from le_max_right _ _)).trans hs
  rw [pair_length,int_bits,int_bits,bit_pair,bit_pair,List.length_append,List.length_append,
    bit_bool,bit_bool,List.length_singleton,List.length_singleton,digits_count,digits_count]
  omega

variable {X : I → Type} [∀ i,Fintype (X i)] {S : Shape G X}
    {a : ∀ i,X i → ℂ} {v : ∀ i,X i → Digit}

def Held (S : Shape G X) (p : I → ℕ) (v : ∀ i,X i → Digit) :=
  Calc G.C (fun i => table (S.e i) (v i)) ∧ Calc G.C p ∧ Small G.C.r p

def accurate (p : I → ℕ) (v : ∀ i,X i → Digit) (a : ∀ i,X i → ℂ) (j : Sigma X) :=
  ‖decoded (p j.1) (v j.1 j.2)-a j.1 j.2‖

theorem Values.store (h : Values S a) (hp : Calc G.C p) (hs : Small G.C.r p)
    (ht : ∀ i,G.p i ≤ p i) :
    ∃ v : ∀ i,X i → Digit, Held S p v ∧
      Loss (fun j : Sigma X => G.w j.1) (fun j => G.p j.1) (accurate p v a) := by
  obtain ⟨y,hy,he⟩ := h.compute
  let v i x := encode (p i) (y i x)
  have hv : Calc G.C (fun i => table (S.e i) (v i)) :=
    S.write (calc_encode (S.keep.lift hp) (S.keep.small hs) (S.read hy))
  refine ⟨v,⟨hv,hp,hs⟩,(((Loss.tiny G.w G.p).scale 2 (by norm_num)).pull Sigma.fst |>.add he).mono ?_⟩
  intro j
  apply (norm_sub_le_norm_sub_add_norm_sub _ (value (y j.1 j.2)) _).trans
  exact add_le_add ((round _ _).trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (ht _))) (by norm_num))) le_rfl

theorem Held.values (hv : Held S p v)
    (hb : Moderate (fun j : Sigma X => G.w j.1) (fun j => ‖a j.1 j.2‖))
    (he : Loss (fun j : Sigma X => G.w j.1) (fun j => G.p j.1) (accurate p v a)) :
    Values S a :=
  Near.of_compute (calc_read (S.keep.lift hv.2.1) (S.keep.small hv.2.2) (S.read hv.1)) hb he


end JointAreaLaws.Shadow
