import JointAreaLaws.Shadow.Field

/-! Square roots by signed comparison and the binary integer square root. The approximation is stable away from zero. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates
variable {I : Type} {C : Context I} {G : Gauge I} {x : I → ℝ} {n p : I → ℕ} {v : I → ℚ}

theorem nat_root (n : ℕ) :
    let m := 2*(n.div2.div2.sqrt)
    (if decide ((m+1)^2 ≤ n) then m+1 else m) = n.sqrt := by
  simp only [Nat.div2_val,Nat.div_div_eq_div_mul,decide_eq_true_eq]
  have ha := Nat.sqrt_le' (n/4)
  have hb := Nat.lt_succ_sqrt' (n/4)
  have hc : n < 4*(n/4+1) := by omega
  have hd : 4*(n/4) ≤ n := by omega
  change (if (2*(n/4).sqrt+1)^2 ≤ n then 2*(n/4).sqrt+1 else 2*(n/4).sqrt) = n.sqrt
  split <;> rw [Nat.eq_sqrt'] <;> constructor <;> nlinarith

theorem calc_nat_root (h : Calc C n) : Calc C fun i => (n i).sqrt := by
  have ht : Calc C (fun i => ((n i).sqrt,(n i).div2.sqrt)) := by
    apply h.halving (fun _ k => (k.sqrt,k.div2.sqrt))
    · intro J D f u he hu hs
      exact (hs.below fun _ => Nat.sqrt_le_self _).prod (hs.below fun _ =>
        (Nat.sqrt_le_self _).trans (by rw [Nat.div2_val];exact Nat.div_le_self _ _))
    · exact (Calc.const _ (0,0)).congr fun _ => by simp
    intro J D f u he hu hn hc hv
    have hh := hv.snd.double
    exact ((((hh.succ.pow_const 2).le hc).ite hh.succ hh).congr (fun _ => nat_root _)).pair hv.fst
  exact ht.fst

def root (p : ℕ) (q : ℚ) : ℚ :=
  (Nat.sqrt ⌊max 0 q * (2:ℚ)^(2*p)⌋.toNat : ℚ)/2^p

theorem calc_root (h : Calc C v) (hp : Calc C p) (hs : Small C.r p) :
    Calc C (fun i => root (p i) (v i)) := by
  have hv : Calc C (fun i => max 0 (v i)) := by
    apply (((Calc.const _ 0).qle h).ite h (Calc.const _ 0)).congr
    intro i;simp [max_def]
  have he := hv.qmul ((Calc.const C 2).qpow hp.double (hs.scale 2))
  exact (calc_nat_root he.floor.positivePart).toRat.qdiv ((Calc.const C 2).qpow hp hs)

theorem root_error (p : ℕ) (q : ℚ) : |(root p q:ℝ)-√(max 0 (q:ℝ))| ≤ tiny p := by
  let z := max 0 q * (2:ℚ)^(2*p)
  let m := ⌊z⌋.toNat
  have hm : (m:ℤ) = ⌊z⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by unfold z;positivity))
  have ha : (m:ℚ) ≤ z := by exact_mod_cast (show ((m:ℤ):ℚ) ≤ z by rw [hm];exact Int.floor_le _)
  have hb : z < (m:ℚ)+1 := by
    exact_mod_cast (show z < ((m:ℤ):ℚ)+1 by rw [hm];exact Int.lt_floor_add_one _)
  have hc : (m:ℝ) ≤ max 0 (q:ℝ) * (2^p)^2 := by
    have he : (m:ℝ) ≤ (z:ℝ) := by exact_mod_cast ha
    unfold z at he
    push_cast at he;rw [← pow_mul,mul_comm p];exact he
  have hd : max 0 (q:ℝ) * (2^p)^2 < (m:ℝ)+1 := by
    have he : (z:ℝ) < (m:ℝ)+1 := by exact_mod_cast hb
    unfold z at he
    push_cast at he;rw [← pow_mul,mul_comm p];exact he
  have he : (m.sqrt:ℝ)^2 ≤ (m:ℝ) := by exact_mod_cast Nat.sqrt_le' _
  have hf : (m:ℝ)+1 ≤ ((m.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' m)
  have hx : (root p q:ℝ) = m.sqrt/2^p := by unfold root m z;push_cast;rfl
  have hu : (root p q:ℝ) ≤ √(max 0 (q:ℝ)) := by
    rw [hx,le_sqrt (by positivity) (by positivity),div_pow,div_le_iff₀ (by positivity)]
    exact he.trans hc
  have hl : √(max 0 (q:ℝ)) ≤ (root p q:ℝ)+tiny p := by
    rw [hx,tiny,← one_div,← add_div,sqrt_le_iff,div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr (hd.le.trans hf)⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu)];linarith

theorem Moderate.sqrt {w : I → ℕ} (h : Moderate w (fun i => |x i|)) :
    Moderate w fun i => |√(x i)| := by
  apply (h.add (Moderate.const _ 1)).mono
  intro i
  rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [le_abs_self (x i),abs_nonneg (x i)]⟩

theorem sqrt_lipschitz {x : ℝ} (hx : 0 < x) (y : ℝ) :
    |√(max 0 y)-√x| ≤ |y-x| * |(√x)⁻¹| := by
  rw [abs_inv,← div_eq_mul_inv,le_div_iff₀ (abs_pos.mpr (sqrt_pos.mpr hx).ne'),abs_of_pos
    (sqrt_pos.mpr hx)]
  apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg (max 0 y)))
    (abs_nonneg (√(max 0 y)-√x)))
  rw [← abs_of_nonneg (by positivity : 0 ≤ √(max 0 y)+√x),← abs_mul,mul_comm (_-_),← sq_sub_sq,
    sq_sqrt (by positivity),sq_sqrt hx.le]
  rcases le_total 0 y with hh|hh
  · rw [max_eq_right hh]
  rw [max_eq_left hh,abs_of_nonpos (by linarith : 0-x ≤ 0),abs_of_nonpos (by linarith : y-x ≤ 0)]
  linarith

theorem Acc.sqrt (h : Acc G x) (hx : ∀ i,0 < x i)
    (hb : Moderate G.w (fun i => |(x i)⁻¹|)) : Acc G fun i => √(x i) := by
  obtain ⟨v,hv,he⟩ := h.compute
  have hm : Moderate G.w (fun i => |(√(x i))⁻¹|) := hb.sqrt.mono (fun i => by simp [Real.sqrt_inv])
  refine ⟨h.bound.sqrt,_,calc_root hv G.precision G.digits,((Loss.tiny G.w G.p).add
    (he.mul hm (fun _ => abs_nonneg _))).mono ?_⟩
  intro i
  exact (abs_sub_le _ _ _).trans (add_le_add (root_error _ _) (sqrt_lipschitz (hx _) _))


end JointAreaLaws.Shadow
