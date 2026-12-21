import ThermalSeparability.Locality.Factor

/-!
# A size-independent light cone

The two factors are exact unitaries. One uses precisely the physical
Hamiltonian inside the chosen cut. The second misses the source, so
its conjugation on source operators is trivial.
-/
noncomputable section
namespace ThermalSeparability.Locality
open Matrix Gibbs JointAreaLaws CkgGap Finset Real
open JointAreaLaws.Box JointAreaLaws.Box.Window
open scoped Matrix.Norms.L2Operator

def speed (D d R : ℕ) := velocity D d R * exp 3
theorem speed_pos (D R : ℕ) {d : ℕ} (hd : 1 ≤ d) : 0 < speed D d R :=
  mul_pos (velocity_pos D R hd) (exp_pos _)

variable {D d R r : ℕ} {Λ : Box D d} {b t : ℝ} {A C : Λ.Region}

theorem budget_small (_hr : 0 < R) (hd : 1 ≤ d) (hb : 0 ≤ b)
    (h : speed D d R * b * |t| ≤ (r:ℝ)/R) :
    tailBudget (steps R r) (velocity D d R) b (exp 3) t ≤
    speed D d R*b*|t| * exp (-(r:ℝ)/R) := by
  let u := speed D d R*b*|t|
  let m := (r:ℝ)/R
  have hp := speed_pos D R hd
  have hu : 0 ≤ u := by unfold u;positivity
  have h1 : u ≤ exp m := h.trans (by linarith [Real.add_one_le_exp m])
  have hstep : m ≤ steps R r := Nat.le_ceil _
  unfold tailBudget
  rw [show velocity D d R*b*exp 3*|t| = u by unfold u speed;ring,neg_div]
  apply (div_le_div_of_nonneg_right (exp_remainder u hu) (by positivity :
    0 ≤ exp 3 ^ steps R r)).trans
  rw [div_le_iff₀ (by positivity : 0 < exp 3 ^ steps R r),← exp_nat_mul,
    sq,mul_assoc u u,mul_assoc u (exp _)]
  change u*(u*exp u) ≤ u*(exp (-m)*exp _)
  apply mul_le_mul_of_nonneg_left _ hu
  apply (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  change u ≤ m at h
  linarith

def inside (H : Λ.Local R b) (S : Λ.Region) (t : ℝ) : Op Λ.Config :=
  NormedSpace.exp ((-(t*Complex.I)) • (∑ Z : Λ.Region with Z ⊆ S, H.term Z))

theorem inside_supported (H : Λ.Local R b) (S : Λ.Region) (t : ℝ) :
    Λ.Supported S (inside H S t) :=
  ((Supported.sum _ _ fun Z hz => (H.support Z).mono (mem_filter.mp hz).2).smul _).exp

theorem inside_unit (H : Λ.Local R b) (S : Λ.Region) (t : ℝ) :
    inside H S t ∈ unitaryGroup _ ℂ := by
  have h : (∑ Z : Λ.Region with Z ⊆ S, H.term Z).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun Z _ => (H.hermitian Z).eq
  let G := (-Complex.I) • (∑ Z : Λ.Region with Z ⊆ S, H.term Z)
  have he : Gᴴ = -G := by
    simp [G,conjTranspose_smul,h.eq]
  have ht : inside H S t = JointAreaLaws.flow G t := by
    rw [inside,JointAreaLaws.flow,show G = _ from rfl,smul_smul,mul_neg]
  rw [ht]
  exact flow_unit he _

theorem physical_product (H : Λ.Local R b) (hr : 0 < R) (hb : 0 < b)
    (gap : Λ.Gap A C r) (hd : R < r)
    (hc : speed D d R * b * |t| ≤ (r:ℝ)/R) :
    ∃ U : Op Λ.Config, Λ.Supported Aᶜ U ∧ U ∈ unitaryGroup _ ℂ ∧
      ‖heat H.E (t*Complex.I) - inside H Cᶜ t * U‖ ≤
        volumeCost D R * Λ.boundary A * (speed D d R*b*|t| * exp (-(r:ℝ)/R)) := by
  let W := window H A C gap hd t
  let U := JointAreaLaws.flow W.O (-|t|) * JointAreaLaws.flow W.T |t|
  have hu : W.Post U :=
    (show W.Post (JointAreaLaws.flow W.O (-|t|)) from
      ⟨(W.flow_local _ _).mono inter_subset_right,norm_flow (W.gen_star _) _⟩).mul (Post.flow W _)
  have hp : U ∈ unitaryGroup _ ℂ := (unitaryGroup _ ℂ).mul_mem
    (flow_unit (W.gen_star _) _) (flow_unit (W.gen_star _) _)
  refine ⟨U,hu.1,hp,?_⟩
  have he : JointAreaLaws.flow W.K |t| = heat H.E (t*Complex.I) := by
    change NormedSpace.exp ((↑|t|:ℂ) • signedPhase t • H.E.mat) = _
    rw [smul_smul,phase_time,heat]
  have hj : JointAreaLaws.flow W.J |t| = inside H Cᶜ t := by
    rw [JointAreaLaws.flow,J,gen,inside]
    simp only [Window.term,← Finset.smul_sum,smul_smul]
    rw [show W.phase = signedPhase t from rfl,phase_time]
    rfl
  have h := factor W hr hb (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 3)) gap (abs_nonneg t)
  rw [he,pieces,hj] at h
  apply h.trans
  have hv := volume_one D R
  have hk := budget_small hr Λ.size_pos hb.le hc
  have he' : tailBudget (steps R r) (velocity D d R) b (exp 3) |t| ≤
      speed D d R*b*|t| * exp (-(r:ℝ)/R) := by
    simpa only [tailBudget,abs_abs] using hk
  exact mul_le_mul_of_nonneg_left he' (mul_nonneg (zero_le_one.trans hv) (Nat.cast_nonneg _))

end ThermalSeparability.Locality
