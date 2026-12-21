import JointAreaLaws.Wire.Response
import JointAreaLaws.Wire.Commutators

/-! Linear response to perturbations at the two ends of a wire. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix CkgGap Finset Real Lower
open scoped Matrix.Norms.L2Operator

structure Line (n : ℕ) extends Pair (Fin (n+1)) (PathBits n) where
  P : Op (PathBits n)
  adj : Pᴴ = P
  invol : P * P = 1
  oddL : ∀ i, Anti P (L.op i)
  oddR : ∀ i, Anti P (R.op i)

namespace Line
variable {n : ℕ} (G : Line n)

abbrev D := energy G.toPair
def inlet := G.L.op 0
def outlet := -Complex.I • (G.R.op (Fin.last n) * G.P)

def source := (-Complex.I/2) • lin G.R.op (fun j => primitive n j 0)
def sink := (1/2:ℂ) • (lin G.L.op (primitive n (Fin.last n)) * G.P)
def u := G.source *ᵥ G.D.Ω
def v := G.sink *ᵥ G.D.Ω

theorem inlet_norm : ‖G.inlet‖ = 1 := opNorm_unitary (G.L.unit _)

theorem outlet_norm : ‖G.outlet‖ = 1 := by
  have hp : G.P ∈ unitary _ := by constructor <;> rw [star_eq_conjTranspose,G.adj,G.invol]
  have ht : ‖G.R.op (Fin.last n) * G.P‖ = 1 := opNorm_unitary (mul_mem (G.R.unit _) hp)
  rw [outlet,norm_smul,ht,norm_neg,Complex.norm_I,one_mul]

theorem commute : Commute G.P G.D.H.mat := by
  rw [D,energy_eq]
  apply Commute.add_right ((Commute.one_right G.P).smul_right _)
  unfold Pair.bilinear
  exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((G.oddL i).mul (G.oddR j)).smul_right _

theorem commutator (X : Op (PathBits n)) :
    G.D.H.mat * X - X * G.D.H.mat =
      G.bilinear (link n) * X - X * G.bilinear (link n) := by
  rw [D,energy_eq,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul]
  abel

theorem source_eq : G.D.H.mat * G.source - G.source * G.D.H.mat = G.inlet := by
  rw [source,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,commutator,
    G.bilinear_lin_R (link_mul n),smul_smul]
  rw [show -Complex.I / 2 * (2*Complex.I) = 1 by linear_combination -Complex.I_sq,one_smul];rfl

theorem sink_eq : G.D.H.mat * G.sink - G.sink * G.D.H.mat = G.outlet := by
  let L := lin G.L.op (primitive n (Fin.last n))
  have he : G.D.H.mat*(L*G.P)-(L*G.P)*G.D.H.mat = (G.D.H.mat*L-L*G.D.H.mat)*G.P := by
    rw [Matrix.sub_mul];simp only [Matrix.mul_assoc,G.commute.eq]
  rw [sink,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,he,commutator]
  unfold L
  rw [G.bilinear_lin_L (primitive_mul n),Matrix.smul_mul,smul_smul,outlet]
  congr 1;ring

theorem sink_star : G.sinkᴴ = -G.sink := by
  have ht : Anti G.P (lin G.L.op (primitive n (Fin.last n))) :=
    Anti.sum fun i => (G.oddL i).smul _
  rw [sink,conjTranspose_smul,conjTranspose_mul,G.adj,G.L.lin_star,ht,smul_neg,
    Complex.star_def,map_div₀,map_one,map_ofNat]

theorem response_left : Response G.D G.inlet G.u :=
  Response.of_commutator G.commute G.invol G.adj G.source
    ((Anti.sum fun i => (G.oddR i).smul _).smul _) G.source_eq (G.L.star _)

theorem response_right : Response G.D G.outlet G.v := by
  apply Response.of_commutator G.commute G.invol G.adj G.sink _ G.sink_eq
  · rw [IsHermitian,outlet,conjTranspose_smul,conjTranspose_mul,G.adj,G.R.star,G.oddR,
      smul_neg,Complex.star_def,map_neg,Complex.conj_I,neg_neg,neg_smul]
  apply Anti.smul
  have ht : Anti G.P (lin G.L.op (primitive n (Fin.last n))) :=
    Anti.sum fun i => (G.oddL i).smul _
  rw [Anti,← Matrix.mul_assoc,ht,Matrix.neg_mul]

theorem endpoint_eq :
    G.inlet * G.sink - G.sink * G.inlet = ((↑n+1:ℂ)) • G.P := by
  rw [inlet,sink,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.mul_assoc _ G.P,
    G.oddL,Matrix.mul_neg,sub_neg_eq_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.add_mul,G.L.anti_lin,primitive_end,Matrix.smul_mul,one_mul,smul_smul]
  push_cast;congr 1;ring

theorem cross_term :
    ∃ p : ℝ, p^2 = 1 ∧ 2*(pair G.u (G.D.H.mat *ᵥ G.v)).re = ((n:ℝ)+1)*p := by
  obtain ⟨p,hp,he⟩ := G.D.eigen_sign G.commute G.invol
  have h₁ : (p.re:ℂ) = p := by
    have hs := Plane.star_sign hp
    rw [Complex.star_def] at hs
    apply Complex.ext
    · rfl
    rw [Complex.ofReal_im]
    have hx := congrArg Complex.im hs
    rw [Complex.conj_im] at hx;linarith
  refine ⟨p.re,?_,?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,h₁,sq,hp,Complex.ofReal_one]
  rw [← pair_selfadj G.D.H.hermitian,G.response_left.eq]
  have hh : pair G.D.Ω ((G.inlet*G.sink-G.sink*G.inlet) *ᵥ G.D.Ω) = (n+1:ℂ) * p := by
    rw [endpoint_eq,smul_mulVec,he,pair_smul',pair_smul',
      show pair G.D.Ω G.D.Ω = 1 from G.D.normal,mul_one]
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,pair_sub',
    ← pair_selfadj G.response_left.herm,pair_flip G.D.Ω (G.sink *ᵥ G.inlet *ᵥ G.D.Ω)] at hh
  rw [pair_adj G.sink,sink_star,neg_mulVec,← neg_one_smul ℂ (G.sink *ᵥ G.D.Ω),
    pair_smul',star_mul',star_neg,star_one] at hh
  unfold v
  have ht := congrArg Complex.re hh
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.neg_re,
    Complex.one_re,Complex.add_re,Complex.natCast_re,Complex.one_im,Complex.add_im,
    Complex.natCast_im,zero_mul,zero_add,sub_zero,Complex.neg_im,neg_zero] at ht
  linarith

end Line
end JointAreaLaws.Wire
