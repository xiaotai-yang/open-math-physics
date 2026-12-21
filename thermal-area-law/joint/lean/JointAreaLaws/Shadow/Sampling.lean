import JointAreaLaws.Shadow.Polynomial
import JointAreaLaws.Channel.Filter

/-! Uniform generation of the real grid and the complex filter weights. All divisor bounds are independent of the working precision. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I : Type} {G : Gauge I} {n i j : I → ℕ} {D : I → ℝ} {z : I → ℂ}

open Sampling

theorem Acc.samplingRadius (G : Gauge I) : Acc G (fun _ => Sampling.radius) :=
  (Acc.const G 65536).congr fun _ => by norm_num [Sampling.radius]

theorem Acc.inv_of_lower {x : I → ℝ} {c : ℝ} (h : Acc G x)
    (hc : 0 < c) (hl : ∀ i,c ≤ x i) :
    Acc G fun i => (x i)⁻¹ := by
  refine h.inv (fun i => (hc.trans_le (hl i)).ne') ((Moderate.const _ c⁻¹).mono ?_)
  intro i
  rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hl i)))]
  exact inv_anti₀ hc (hl i)

theorem Near.inv_of_lower {c : ℝ} (h : Near G z)
    (hc : 0 < c) (hl : ∀ i,c ≤ ‖z i‖) :
    Near G fun i => (z i)⁻¹ := by
  refine h.inv (fun i => norm_pos_iff.mp (hc.trans_le (hl i))) ((Moderate.const _ c⁻¹).mono ?_)
  intro i
  rw [norm_inv];exact inv_anti₀ hc (hl i)

theorem Acc.node (hD : Acc G D) (hn : Calc G.C n) (hs : Small G.w n)
    (hi : Calc G.C i) (hp : ∀ l,0 < n l) (ht : ∀ l,i l ≤ n l) :
    Acc G fun l => Sampling.node (D l) (n l) (i l) := by
  have hr : ∀ l,1 ≤ radius*(n l:ℝ) := fun l =>
    one_le_mul_of_one_le_of_one_le (by linarith [radius_ge]) (by exact_mod_cast hp l)
  have hh : Acc G fun l => (i l:ℝ)/(radius*n l) :=
    ((Acc.nat hi (hs.mono ht)).mul (((Acc.samplingRadius G).mul (Acc.nat hn hs)).inv_of_lower
      zero_lt_one hr)).congr fun _ => (div_eq_mul_inv ..).symm
  have hv (l) : 1/2 ≤ 1-(i l:ℝ)/(radius*n l) := by
    have h₀ : (i l:ℝ) ≤ n l := by exact_mod_cast ht l
    have ha : (i l:ℝ)/(radius*n l) ≤ 1/2 :=
      (div_le_iff₀ (zero_lt_one.trans_le (hr l))).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right radius_ge (Nat.cast_nonneg (α := ℝ) (n l))])
    linarith
  exact (hD.mul (((Acc.one _).add hh).mul (((Acc.one _).sub hh).inv_of_lower
    (by norm_num : (0:ℝ)<1/2) hv))).congr fun _ => by rw [Sampling.node,div_eq_mul_inv (1+_)]

theorem Near.image (hz : Near G z) (hD : Acc G D) (hd : ∀ l,0 < D l)
    (hr : ∀ l,1/4 ≤ (z l).re) :
    Near G fun l => Sampling.image (D l) (z l) := by
  have he (l) : 1/4 ≤ ‖z l+D l‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re];linarith [hd l,hr l]
  exact ((hz.sub (Near.ofReal hD)).mul ((hz.add (Near.ofReal hD)).inv_of_lower
    (by norm_num : (0:ℝ)<1/4) he)).congr fun _ => (div_eq_mul_inv ..).symm

theorem Near.factor (hz : Near G z) (hn : Calc G.C n) (hs : Small G.w n)
    (hi : Calc G.C i) (ht : Small G.w i) (hj : Calc G.C j) (hl : ∀ l,j l ≤ n l+1) :
    Near G fun l => Sampling.factor (j l) (n l) (i l) (z l) := by
  have he := prefix_coeff (G := G) hn.succ (hs.add_right 1) hi ht
  have hv := ((Near.ofReal (Acc.samplingRadius G)).mul (Near.nat hn hs)).mul hz
  have hm := (hs.add_right 1).mono hl
  apply Near.sumRange hj hm
  intro J D f k hg hk
  let t (u : J) : Fin (n (f u)+1) := ⟨(k u).val,(k u).isLt.trans_le (hl _)⟩
  have hs' : Small (G.lift hg).w (fun u => (k u).val) := (hm.reindex f).mono fun u => (k u).isLt.le
  exact (he.visit hg (x := t) hk).mul ((hv.lift hg).pow hk hs')

theorem Near.coefficient (hz : Near G z) (hD : Acc G D) (hd : ∀ l,0 < D l)
    (hr : ∀ l,1/4 ≤ (z l).re) (hj : Calc G.C j) (hs : Small G.w j)
    {a : ∀ l,Fin (2*j l+1)} (ha : Calc G.C (fun l => (a l).val)) :
    Near G fun l => Channel.coefficient (D l) (z l) (j l) (a l) :=
  (hz.image hD hd hr).factor hj.double (hs.scale 2) ha
    (((hs.scale 2).add_right 1).mono (fun l => (a l).isLt.le)) hj fun _ => by omega


end JointAreaLaws.Shadow
