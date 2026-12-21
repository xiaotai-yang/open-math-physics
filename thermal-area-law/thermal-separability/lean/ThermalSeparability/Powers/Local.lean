import ThermalSeparability.Powers.Minimum

/-! The first variation of one factor. The tail is frozen. On a support
where the tail preserves expectations, the residual term differentiates
to a pairing with a single marginal. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {P : Site A} {C D : Op P.L} {T Z : Op A} {u t : ℝ}

def changeOf (P : Site A) (T : Op A) (C B : Op P.L) : Op A :=
  T⁻¹ * P.inc (B⁻¹*C) * T

def stable (P : Site A) (T : Op A) (ρ : State A) :=
  ∀ D, ρ.mean (T⁻¹ * P.inc D * T) = (P.red ρ).mean D

def LocallyBest (P : Site A) (T Z : Op A) (C : Op P.L) (u t : ℝ) :=
  ∀ B : Op P.L, B.PosDef → fee u C + fee (2*t) Z / 2 ≤
    fee u B + fee (2*t) (push (changeOf P T C B) Z) / 2

theorem change_unit (hc : C.PosDef) (hd : D.PosDef) (ht : IsUnit T) :
    IsUnit (changeOf P T C D) :=
  ((isUnit_nonsing_inv_iff.mpr ht).mul ((P.inc_unit _).mpr (hd.inv.isUnit.mul hc.isUnit))).mul ht

theorem change_back (hc : C.PosDef) (ht : IsUnit T) :
    changeOf P T C C = 1 := by rw [changeOf,inv_mul hc.isUnit,map_one,mul_one,inv_mul ht]

theorem change_cancel (hd : D.PosDef) (ht : IsUnit T) (C : Op P.L) :
    P.inc D * T * changeOf P T C D = P.inc C * T := by
  rw [changeOf,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ T T⁻¹,mul_inv ht,mul_one,
    ←map_mul,←Matrix.mul_assoc,mul_inv hd.isUnit,one_mul]

theorem Best.local {S : Plan A} {G L : Word A} {f : Factor A}
    (h : Best S X t (L ++ f::G) Z) :
    LocallyBest f.tag.D (product G) Z f.C (f.tag.u t) t := by
  intro B hb
  let b : Factor A := ⟨f.tag,B⟩
  let T := product G
  let W := changeOf f.tag.D T f.C B
  have g := h.1.2.1
  rw [good_append,good_cons] at g
  have ht : IsUnit T := g.2.2.unit
  have e : product (L ++ b::G) * W = product (L ++ f::G) := by
    rw [product_append,product_cons,product_append,product_cons,Matrix.mul_assoc]
    exact congrArg (product L * ·) (change_cancel hb ht _)
  have k := h.2.2 (L ++ b::G) (push W Z) ⟨by rw [←h.1.1,shape_append,shape_cons,shape_append,shape_cons],
    (good_append ..).mpr ⟨g.1,(good_cons ..).mpr ⟨hb,g.2.2⟩⟩,
    push_pd h.1.2.2.1 (change_unit g.2.1 hb ht),by rw [←push_mul,e,h.1.2.2.2]⟩
  simp only [total,levy_append,levy_cons] at k
  change f.amount t + _ ≤ b.amount t + fee (2*t) (push W Z) / 2
  linarith only [k]

theorem change_deriv {B : ℝ → Op P.L} (h : HasDerivAt B D 0) (e : B 0 = C)
    (hc : C.PosDef) (T : Op A) :
    HasDerivAt (fun s => changeOf P T C (B s)) (-(T⁻¹ * P.inc (C⁻¹ * D) * T)) 0 := by
  have d := (inv_deriv h (e.symm ▸ hc.isUnit)).mul_const C
  rw [e,Matrix.neg_mul,Matrix.mul_assoc _ C⁻¹ C,inv_mul hc.isUnit,mul_one] at d
  have k := ((P.inc_deriv d).const_mul T⁻¹).mul_const T
  rw [map_neg,Matrix.mul_neg,Matrix.neg_mul] at k
  exact k

variable [Nonempty A]

theorem residual_deriv {B : ℝ → Op P.L} (h : HasDerivAt B D 0) (e : B 0 = C)
    (hc : C.PosDef) (ht : IsUnit T) (hz : Z.PosDef) (hp : 0 < t)
    (hs : stable P T (soft hz (2*t))) :
    HasDerivAt (fun s => fee (2*t) (push (changeOf P T C (B s)) Z) / 2)
      (-((P.red (soft hz (2*t))).mean (C⁻¹ * D)).re) 0 := by
  have d := change_deriv h e hc T
  have q := (push_fee hz d (by rw [e,change_back hc ht])
    (hasDerivAt_const (0:ℝ) (2*t)) (by positivity)).div_const 2
  rw [State.mean_neg,hs,Complex.neg_re,zero_mul,add_zero,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at q
  exact q

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem trace_cycle_density (hc : C.PosDef) (D : Op P.L) (u : ℝ) :
    trace (density u C * D * C⁻¹) = trace (density u C * (C⁻¹ * D)) := by
  have k := density_commutes hc u
  have e : C⁻¹ * density u C = density u C * C⁻¹ := by
    apply hc.isUnit.mul_left_cancel
    rw [←Matrix.mul_assoc,mul_inv hc.isUnit,one_mul,←Matrix.mul_assoc,k,
      Matrix.mul_assoc,mul_inv hc.isUnit,mul_one]
  rw [trace_mul_cycle,e,Matrix.mul_assoc]

theorem LocallyBest.positive (h : LocallyBest P T Z C u t)
    (hc : C.PosDef) (ht : IsUnit T) (hz : Z.PosDef) (hp : 0 < t) (hu : 0 < u)
    (hs : stable P T (soft hz (2*t))) :
    density u C = (P.red (soft hz (2*t))).mat := by
  let θ := P.red (soft hz (2*t))
  let D := density u C - θ.mat
  have hg : D.IsHermitian := (show (density u C).IsHermitian from density_star hc u).sub
    (pd_state (P.faithful (soft_faithful hz _))).1
  obtain ⟨B,e,hd,hb⟩ := push_direction hc hg
  have d := fee_deriv (show (B 0).PosDef by rw [e];exact hc) hb hd
    (hasDerivAt_const (0:ℝ) u) hu
  rw [e,zero_mul,add_zero,trace_cycle_density (P := P) hc] at d
  have k := d.fun_add (residual_deriv hd e hc ht hz hp hs)
  have he : (trace (density u C * (C⁻¹*D))).re + -(θ.mean (C⁻¹ * D)).re = 0 := by
    apply IsLocalMin.hasDerivAt_eq_zero _ k
    filter_upwards [hb] with s ht'
    rw [e,change_back hc ht,push_one]
    exact h _ ht'
  apply sub_eq_zero.mp
  refine quadratic_vanish hc.inv hg ?_
  rw [Matrix.mul_assoc]
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re]
  rw [State.mean] at he
  unfold D at he
  linarith only [he]



theorem LocallyBest.zero (h : LocallyBest P T Z C 0 t)
    (hc : C.PosDef) (hn : ‖C‖ = 1) (ht : IsUnit T) (hz : Z.PosDef) (hp : 0 < t)
    (hs : stable P T (soft hz (2*t))) : C = 1 := by
  let B := fun s : ℝ => C + s • (1-C)
  have e : B 0 = C := by unfold B;erw [zero_smul,add_zero]
  have d : HasDerivAt B (1-C) 0 := linear_path _ _
  have hr := residual_deriv d e hc ht hz hp hs
  apply force_identity hc hn.le (pd_state (P.faithful (soft_faithful hz _)))
  apply neg_nonneg.mp
  refine right_min hr ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs' g
  have e1 : B s = (((1-s:ℝ):ℂ) • C) + ((s:ℂ) • (1:Op P.L)) := by
    unfold B
    erw [←Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,
      one_smul,smul_sub]
    abel
  have hb : (B s).PosDef := by
    rw [e1]
    exact (posDef_smul_real hc (sub_pos.mpr g.2)).add (posDef_smul_real PosDef.one g.1)
  have b : fee 0 (B s) ≤ 0 := by
    rw [fee_zero]
    apply log_nonpos (norm_nonneg _)
    rw [e1]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,norm_of_nonneg g.1.le,
      norm_of_nonneg (sub_nonneg.mpr g.2.le),hn,norm_one]
    linarith
  have k := h (B s) hb
  rw [fee_zero C,hn,log_one,zero_add] at k
  rw [e,change_back hc ht,push_one]
  exact k.trans (add_le_of_nonpos_left b)

end ThermalSeparability.Powers
