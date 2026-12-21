import JointAreaLaws.BlockGrams

/-!
A one-sided reference for a complex thermal power. The two exterior
fields need no separate operator-norm bound. Logarithmic domination
controls the ordering, and the real half power controls the pressure.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Real Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def offset (E : Energy ι) (c : ℝ) : Energy ι := ⟨E.U,E.unit,fun i => E.E i - c⟩

omit [Nonempty ι] in
theorem offset_mat (E : Energy ι) (c : ℝ) : (offset E c).mat = E.mat - (c:ℂ) • (1:Op ι) := by
  have h : diagonal (fun _ : ι => (c:ℂ)) = (c:ℂ) • (1 : Op ι) := by
    rw [← diagonal_one,← diagonal_smul]
    congr 1; funext i; rw [Pi.smul_apply,smul_eq_mul,mul_one]
  unfold offset Energy.mat
  simp only [Complex.ofReal_sub,← diagonal_sub,h,Matrix.mul_sub,Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,E.U_mul_star]

omit [Nonempty ι] in
theorem offset_Z (E : Energy ι) (c : ℝ) : (offset E c).Z = E.Z * exp c := by
  simp only [Energy.Z,offset,Finset.sum_mul,neg_sub]
  apply sum_congr rfl; intro i _; rw [← exp_add]; congr 1; ring

omit [Nonempty ι] in
theorem field_of_positive {P : Op ι} (hp : P.PosDef) :
    ∃ F : Energy ι, F.mat = -hermFn hp.1 log ∧ F.Z = P.trace.re := by
  let E := Energy.ofHermitian (-(hermFn hp.1 log)) (hermFn_isHermitian hp.1 log).neg
  have em : E.mat = -hermFn hp.1 log := Energy.ofHermitian_mat _ _
  have hz := E.partition_mat
  have en : -E.mat = hermFn hp.1 log := by rw [em]; exact neg_neg _
  rw [Gibbs.partition,en,hermFn_exp_eq_normedExp (hermFn_isHermitian hp.1 log),
    hermFn_exp_log hp] at hz
  exact ⟨E,em,by rw [hz,Complex.ofReal_re]⟩

namespace Net
variable {k : ℕ} {W : Fin k → Type} [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]

def Reference (E : Energy (Space ι κ W)) (Δ : ℝ) : Prop :=
  ∃ (D : Energy ι) (G : Energy κ), (exterior W D G).mat ≤ E.mat ∧
    log (exterior W D G).Z ≤ log E.Z + Δ

theorem reference_exact (E : Energy (Space ι κ W)) :
    ∃ (D : Energy ι) (G : Energy κ), (exterior W D G).mat ≤ E.mat ∧
      (exterior W D G).Z = E.Z * sectionCost (E.gibbs.eval sqrt)^2 * Fintype.card (Layer W) := by
  obtain ⟨P,Q,hp,hq,hle,hP,hQ⟩ := log_unlayered E.gibbs E.faithful
  obtain ⟨F,hf,hz⟩ := field_of_positive hp
  obtain ⟨G,hg,hz'⟩ := field_of_positive hq
  refine ⟨offset F (log E.Z),G,?_,?_⟩
  · rw [E.log_matrix] at hle
    rw [exterior_mat,offset_mat,hf,hg]
    have he (A : Op ι) (B : Op κ) (c : ℂ) :
        matKron (matKron (-A-c • 1) (1:Op κ) + matKron (1:Op ι) (-B)) (1:Op (Layer W)) =
          -matKron (matKron A (1:Op κ) + matKron (1:Op ι) B) (1:Op (Layer W)) -
          c • (1:Op (Space ι κ W)) := by
      conv_rhs => rw [← matKron_one (n := ι × κ) (m := Layer W),
        ← matKron_one (n := ι) (m := κ)]
      ext i j
      simp only [matKron,Matrix.neg_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [he,sub_le_iff_le_add]
    exact neg_le.mp (by rwa [neg_add,← sub_eq_add_neg])
  · rw [exterior,Energy.pair_Z,Energy.pair_Z,zeroEnergy_Z,offset_Z,exp_log E.Z_pos,
      hz,hz',hP,hQ]
    ring

theorem LayerCost.reference {E : Energy (Space ι κ W)} {B : ℝ} (h : LayerCost E B)
    {u : ℕ} (hu : 0 < u) (hk : k = 8*u) :
    Reference E (5 * log (Fintype.card (Layer W)) + 2 * log 16 + 4*B/u/u) := by
  let n := (Fintype.card (Layer W):ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let Y := E.gibbs.eval sqrt
  have hs (a d : Layer W) : schmidtSum (sectionAt Y a d) ≤
      16 * exp (2*B/u/u) := by
    have hb := (h.block_cheap hu hk a d (by norm_num : (0:ℝ)<1/2) le_rfl).bound
    rw [show (1:ℝ)/(1/2) = 2 by norm_num, projective_two,
      show (fun x : ℝ => x^(1/2:ℝ)) = sqrt from funext fun x => (sqrt_eq_rpow x).symm,
      show 4*B*(1/2) = 2*B by ring] at hb
    exact hb
  have he : sectionCost Y ≤ n^2 * (16*exp (2*B/u/u)) := by
    apply (sum_le_sum (fun a _ => sum_le_sum (fun d _ => hs a d))).trans_eq
    simp only [sum_const,card_univ,nsmul_eq_mul,n,sq,mul_assoc]
  have hp : 0 ≤ sectionCost Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => trNorm_nonneg _
  obtain ⟨F,G,hfg,hz⟩ := reference_exact E
  refine ⟨F,G,hfg,?_⟩
  have ht := (exterior W F G).Z_pos
  apply (Real.log_le_iff_le_exp ht).mpr
  rw [hz,exp_add,exp_log E.Z_pos]
  change E.Z * sectionCost Y ^ 2 * n ≤ E.Z * exp (5*log n + _ + _)
  calc
    _ ≤ E.Z * (n^2*(16*exp (2*B/u/u)))^2 * n := by have := E.Z_pos; gcongr
    _ = _ := by
      rw [show 4*B/(u:ℝ)/u = 2*(2*B/u/u) by ring,exp_add,exp_add,
        show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num, exp_nat_mul,exp_log hn,
        two_mul (log 16),exp_add,exp_log (by norm_num : (0:ℝ)<16),two_mul (2*B/u/u),exp_add]
      ring

end Net
end JointAreaLaws
