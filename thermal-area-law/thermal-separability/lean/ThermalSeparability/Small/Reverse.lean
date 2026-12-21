import ThermalSeparability.Small.Local

/-! Run the product approximation backwards. This puts the boundary
cost on the small neighborhood, even if the observable acts on a
very large region at the opposite end. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

open JointAreaLaws.Box.Window

theorem heat_back (H : Λ.Local R b) (t : ℝ) :
    (heat H.E (axis (-t)))ᴴ = heat H.E (axis t) := by
  rw [heat,heat,←Matrix.exp_conjTranspose,conjTranspose_smul,H.E.hermitian.eq]
  simp [axis]

theorem heat_norm (H : Λ.Local R b) (t : ℝ) :
    ‖heat H.E (axis t)‖ = 1 := by
  rw [heat_normalize,norm_smul,show ‖cp H.E.gibbs (axis t)‖ = 1 from
    opNorm_unitary (cp_unitary H.σ H.E.faithful t)]
  simp [Complex.norm_exp,Complex.mul_re]

theorem compare_rotation {X : Type} [Fintype X] [DecidableEq X] (U V M : Op X)
    (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (hm : ‖M‖ ≤ 1) :
    ‖U*M*Uᴴ - V*M*Vᴴ‖ ≤ 2*‖U-V‖ := by
  have e : U*M*Uᴴ - V*M*Vᴴ = (U-V)*M*Uᴴ+V*M*(U-V)ᴴ := by
    rw [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul]
    abel
  rw [e,two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_mul_le _ _).trans
    rw [l2_opNorm_conjTranspose,hu,mul_one]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hm)
  · apply (norm_mul_le _ _).trans
    rw [l2_opNorm_conjTranspose]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_one₀ hv.le (norm_nonneg _) hm)

theorem local_unit {V : Op (Λ.Basis G)} (hu : Λ.alg G V ∈ unitaryGroup _ ℂ) :
    V ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff'] at hu ⊢
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (by rw [←alg_norm,map_sub,map_mul,map_star,map_one,hu,sub_self,norm_zero])

def travel (_H : Λ.Local R b) (G : Λ.Region) (r : ℕ) :=
  2*volumeCost D R*Λ.boundary Gᶜ*(speed D d R*b)*exp (-(r:ℝ)/R)

include g in
theorem locality (H : Λ.Local R b) (hR : 0 < R) (hb : 0 < b)
    (gap : Λ.Gap Gᶜ C r) (hr : R < r) (hs : speed D d R*b*T ≤ (r:ℝ)/R) :
    LocalMotion H.σ C G T (travel H G r) := by
  intro t ht
  have v := speed_pos D R Λ.size_pos
  have hk : speed D d R*b*|-t| ≤ (r:ℝ)/R := by
    rw [abs_neg]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hs
  obtain ⟨W,hw,hu,he⟩ := physical_product H hR hb gap hr hk
  rw [abs_neg] at he
  rw [compl_compl] at hw
  obtain ⟨V,hV⟩ := hw.star
  change Wᴴ = Λ.alg G V at hV
  have h₁ := local_unit (hV ▸ unitaryGroup_conjTranspose hu : Λ.alg G V ∈ unitaryGroup _ ℂ)
  refine ⟨(motion h₁).comp (localOp g),fun Q hQ => ?_⟩
  let U := inside H Cᶜ (-t)
  have a : U ∈ unitaryGroup _ ℂ := inside_unit H _ _
  have k : Λ.Supported C (Λ.alg C Q) := ⟨Q,rfl⟩
  have a' : Λ.Supported Cᶜ U := inside_supported H _ _
  have change_op :
      Λ.alg G (((motion h₁).comp (localOp g)) Q) = (U*W)ᴴ * Λ.alg C Q * (U*W)ᴴᴴ := by
    change Λ.alg G (V * localOp g Q * Vᴴ) = _
    rw [map_mul,map_mul,embed_star,←hV,←local_eq,conjTranspose_conjTranspose,conjTranspose_mul,
      Matrix.mul_assoc _ Uᴴ,←k.comm a'.star disjoint_compl_right]
    simp only [Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [←Matrix.mul_assoc Uᴴ U,unitaryGroup_conjTranspose_mul a,one_mul]
  have e : flowed H.σ t (Λ.alg C Q) =
      heat H.E (axis t) * Λ.alg C Q * (heat H.E (axis t))ᴴ :=
    congrFun (phase_heat H t (fun _ : Unit => Λ.alg C Q)) ()
  rw [e,change_op]
  apply (compare_rotation _ _ _ (heat_norm H t)
    (opNorm_unitary (unitaryGroup_conjTranspose ((unitaryGroup _ ℂ).mul_mem a hu)))
      ((alg_norm _).trans_le hQ)).trans
  rw [←heat_back,←conjTranspose_sub,l2_opNorm_conjTranspose]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold travel;ring)

end ThermalSeparability.Small
