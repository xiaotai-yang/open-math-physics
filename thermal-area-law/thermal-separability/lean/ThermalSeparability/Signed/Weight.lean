import ThermalSeparability.Signed.Map

/-!
# A common reference weight

We need a single positive matrix dominating the two partial traces of
absolute values. It can be chosen strictly positive by adding a small
multiple of the identity. The signed and transposed matrices need not
be positive.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

/-- The reference marginal is normalized. A small trace error suffices. -/
def Comparison (η : Op (B × C)) (ε : ℝ) : Prop :=
  ∃ D : Op (B × C), D.IsHermitian ∧ trNorm (η-D) ≤ ε ∧
    trNorm D ≤ 1 ∧ trNorm (ptRight D) ≤ 1

omit [Fintype B] [DecidableEq C] [DecidableEq B] in
theorem ptr2_pt (M : Op (B × C)) : matPtrace2 (ptRight M) = matPtrace2 M := by
  ext i j : 1
  rfl

omit [DecidableEq B] in
theorem ptr2_mono {X Y : Op (B × C)} (h : X ≤ Y) : matPtrace2 X ≤ matPtrace2 Y := by
  have e : matPtrace2 (Y-X) = matPtrace2 Y - matPtrace2 X := by
    ext i j : 1
    simp [matPtrace2,sum_sub_distrib]
  rw [Matrix.le_iff,← e]
  exact posSemidef_matPtrace2 (Matrix.le_iff.mp h)

theorem common_weight [Nonempty B] {D η : Op (B × C)} {ε : ℝ} (he : 0 < ε)
    (hp : η.PosSemidef) (ht : η.trace = 1) (hd : D.IsHermitian)
    (herr : trNorm (η-D) ≤ ε) (h₁ : trNorm D ≤ 1) (h₂ : trNorm (ptRight D) ≤ 1) :
    ∃ W : Op B, W.PosDef ∧ matPtrace2 η ≤ W ∧
      matPtrace2 (matAbs D) ≤ W ∧ matPtrace2 (matAbs (ptRight D)) ≤ W ∧
      (W-matPtrace2 η).trace.re ≤ 4*ε := by
  obtain ⟨P,hP,hP'⟩ := pad B he
  let S := matPtrace2 η
  let V := matPtrace2 D
  let X := matPtrace2 (matAbs D)
  let Y := matPtrace2 (matAbs (ptRight D))
  let Z := matAbs (V-S)
  have hs : S.PosSemidef := posSemidef_matPtrace2 hp
  have hv : V.IsHermitian := by
    change (matPtrace2 D)ᴴ = matPtrace2 D
    conv_rhs => rw [←hd.eq]
    ext i j : 1
    simp [matPtrace2,conjTranspose_apply]
  have hx : V ≤ X := ptr2_mono (abs_dominates hd).1
  have hy : V ≤ Y := (ptr2_pt D).symm.trans_le (ptr2_mono (abs_dominates (ptRight_herm hd)).1)
  have hz : V ≤ S + Z := by
    rw [add_comm,←sub_le_iff_le_add]
    exact (abs_dominates (hv.sub hs.1)).1
  have hm : trNorm (V-S) ≤ ε := by
    have e : V-S = matPtrace2 (D-η) := by
      ext i j : 1
      simp [V,S,matPtrace2,sum_sub_distrib]
    rw [e]
    exact (ptr2_trace_bound (hd.sub hp.1)).trans ((tr_reverse D η).trans_le herr)
  have hu : Z.trace.re ≤ ε := by
    unfold Z
    rwa [←trNorm_eq_trace_matAbs,Complex.ofReal_re]
  have htD : 1 - ε ≤ V.trace.re := by
    have h : (S-V).trace.re ≤ ε := (Complex.re_le_norm _).trans
      ((trace_le_sx _).trans ((sx_one _).trans_le ((tr_reverse _ _).trans_le hm)))
    rw [trace_sub,Complex.sub_re,show S.trace = 1 from (trace_matPtrace2 _).trans ht,Complex.one_re] at h
    linarith
  have htX : X.trace.re ≤ 1 := by
    unfold X
    rwa [trace_matPtrace2,←trNorm_eq_trace_matAbs,Complex.ofReal_re]
  have htY : Y.trace.re ≤ 1 := by
    unfold Y
    rwa [trace_matPtrace2,←trNorm_eq_trace_matAbs,Complex.ofReal_re]
  have hn : 0 ≤ Z := (matAbs_posSemidef _).nonneg
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  let W := S + Z + (X-V) + (Y-V) + P
  have hw : W.PosDef := by
    unfold W
    rw [add_comm _ P]
    exact hP.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp
      (add_nonneg (add_nonneg (add_nonneg hs.nonneg hn) ha) hb))
  refine ⟨W,hw,?_,?_,?_,?_⟩
  · exact (((le_add_of_nonneg_right hn).trans (le_add_of_nonneg_right ha)).trans
      (le_add_of_nonneg_right hb)).trans (le_add_of_nonneg_right hP.posSemidef.nonneg)
  · have e : X ≤ S+Z+(X-V) := (show X = V+(X-V) by abel).trans_le (add_le_add_left hz _)
    exact (e.trans (le_add_of_nonneg_right hb)).trans (le_add_of_nonneg_right hP.posSemidef.nonneg)
  · have e : Y ≤ S+Z+(X-V)+(Y-V) := (show Y = V+(Y-V) by abel).trans_le
      (add_le_add_left (hz.trans (le_add_of_nonneg_right ha)) _)
    exact e.trans (le_add_of_nonneg_right hP.posSemidef.nonneg)
  · change (W-S).trace.re ≤ _
    unfold W
    simp only [trace_sub,trace_add,Complex.sub_re,Complex.add_re]
    linarith only [hu,htD,htX,htY,hP']

end ThermalSeparability
