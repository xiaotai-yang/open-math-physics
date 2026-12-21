import JointAreaLaws.Rates.Physical

/-! Controlling the trace of two inserted words at the partition scale, allowing distinct probes in all four positions. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port Process
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {E : Energy X} {z y : ℂ} {M N V W R S : Op X} {δ : ℝ}

def front (M V W : Op X) := V*(M*W*Mᴴ)
def side (E : Energy X) (z : ℂ) (V W : Op X) := V*exactWord E z W
def target (E : Energy X) (z y : ℂ) (V W R S : Op X) :=
  trace (side E z V W * side E y R S)

theorem normed_trace (E : Energy X) (M N : Op X) :
    trace (M*N) = (E.Z:ℂ) * trace (normed E M * normed E N) := by
  have hs : (E.Z:ℂ)*((scalar E:ℂ)*scalar E) = 1 := by
    rw [mul_comm];exact_mod_cast scalar_identity E
  rw [normed,normed,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,
    ← mul_assoc,hs,one_mul]

theorem side_norm (E : Energy X) (hz : z.re = 1/4) (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) :
    matHsNorm (side E z V W) ≤ 1 :=
  (hs_left V _ hv).trans (word_bound E hz hw)

theorem side_error (h : Estimate E z M δ) (hz : z.re = 1/4) (hδ : δ ≤ 1)
    (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) :
    matHsNorm (normed E (front M V W) - side E z V W) ≤ 3*δ := by
  rw [side,front,normed,← Matrix.mul_smul,← Matrix.mul_sub]
  exact (hs_left V _ hv).trans (estimate_probe h hz hδ hw)

theorem target_norm (E : Energy X) (hz : z.re = 1/4) (hy : y.re = 1/4)
    (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) (hr : ‖R‖ ≤ 1) (hs : ‖S‖ ≤ 1) :
    ‖target E z y V W R S‖ ≤ 1 :=
  (norm_trace_mul_le_hsNorm _ _).trans
    (mul_le_one₀ (side_norm E hz hv hw) (matHsNorm_nonneg _) (side_norm E hy hr hs))

theorem trace_words (h : Estimate E z M δ) (g : Estimate E y N δ)
    (hz : z.re = 1/4) (hy : y.re = 1/4) (hd : 0 ≤ δ) (hδ : δ ≤ 1)
    (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) (hr : ‖R‖ ≤ 1) (hs : ‖S‖ ≤ 1) :
    ‖trace (front M V W * front N R S) - (E.Z:ℂ)*target E z y V W R S‖ ≤ 15*δ*E.Z := by
  rw [normed_trace E,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg E.Z_pos.le,
    mul_comm _ E.Z]
  exact mul_le_mul_of_nonneg_left ((trace_stability _ _ _ _ (by positivity : 0 ≤ 3*δ)
    (side_norm E hz hv hw) (side_norm E hy hr hs)
    (side_error h hz hδ hv hw) (side_error g hy hδ hr hs)).trans (by nlinarith)) E.Z_pos.le

variable {I : Type} [Fintype I] [DecidableEq I] {p : Perm I}
def relocate (p : Perm I) (V : I → Op (X × X × X)) :=
  renameOp (Loop.order p X X X) (tensor V)

theorem relocate_norm (p : Perm I) {V : I → Op (X × X × X)} (h : ∀ i,‖V i‖ ≤ 1) :
    ‖relocate p V‖ ≤ 1 := by
  apply (embed_norm _ _).trans
  simpa using Emit.tensor_norm (fun _ => 1) (fun _ => zero_lt_one) h

omit [Nonempty X] in
theorem relocate_identity (p : Perm I) : relocate p (fun _ => (1:Op (X × X × X))) = 1 := by
  rw [relocate,tensor_one,map_one]


end JointAreaLaws.Rates
