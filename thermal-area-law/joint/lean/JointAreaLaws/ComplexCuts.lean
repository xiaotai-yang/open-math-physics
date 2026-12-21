import JointAreaLaws.ComplexStrip

/-! Complex-time estimates in the physical cut, before optimizing u. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs Real Filter CkgGap Finset
open scoped Topology Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem cp_relabel (σ : State ι) (e : κ ≃ ι) (z : ℂ) :
    cp (σ.relabel e) z = (cp σ z).submatrix e e := by
  rw [cp,cp,curve,curve, ← submatrix_mul_equiv _ _ _ e,← submatrix_mul_equiv _ _ _ e,
    submatrix_diagonal_equiv,← conjTranspose_submatrix]
  rfl

theorem cp_relabel_inv (σ : State ι) (e : κ ≃ ι) (z : ℂ) :
    (cp (σ.relabel e) z).submatrix e.symm e.symm = cp σ z := by
  rw [cp_relabel]
  ext i j; simp

theorem Net.LayerCost.linear_complex [Nonempty ι] [Nonempty κ]
    {W : Fin 0 → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
    {E : Energy (Space ι κ W)} {B : ℝ} (h : Net.LayerCost E B) {z : ℂ}
    (hx : 0 < z.re) (hx' : z.re ≤ 1) (a d : Layer W) (δ : ℝ) (hδ : 0 < δ) :
    Cheap (1/z.re) (Net.block (cp E.gibbs z) a d) (exp (2*B*‖z‖)+δ) := by
  obtain ⟨F,h0,hd,hf⟩ := h.step z hx.le hx'
  let c := Complex.exp (-(log E.Z*z))
  let Y := fun n : ℕ => c • block ((F (n:ℝ)⁻¹)^n) a d
  have hc : Continuous (fun T : Op (Space ι κ W) => c • block T a d) :=
    continuous_const.smul (continuous_matrix fun i j => continuous_id.matrix_elem (i,a) (j,d))
  have ht : Tendsto Y atTop (𝓝 (block (cp E.gibbs z) a d)) := by
    rw [cp_from_heat]
    exact (hc.tendsto _).comp (product_formula h0 hd)
  refine cheap_limit hx Y ht ?_ δ hδ
  intro n hn
  have hi := ((Bound.iterate n hn hx.le hx' (hf n hn)).noSlabs hx a d).smul (by positivity) c
  have he : ‖c‖ * exp (log E.Z * z.re + 2*B*‖z‖) = exp (2*B*‖z‖) := by
    rw [show c = Complex.exp _ from rfl,Complex.norm_exp,← exp_add,Complex.neg_re,
      Complex.mul_re]
    simp
  rw [he] at hi
  exact hi

namespace Box
variable {D d R k u : ℕ} {Λ : Box D d} {b : ℝ} {z : ℂ}

theorem Zones.layer_card (P : Λ.Zones k) (A : Λ.Region) :
    Fintype.card (Layer P.slabs) ≤ d ^ (P.mistakes A) := by
  let f (x : Layer P.slabs) : Λ.Basis (P.errors A) :=
    fun i => P.pack ((fun _ => 0,fun _ => 0),x) i.val
  have hi : Function.Injective f := by
    intro x y h
    funext r i
    have he : P.level i.val = r.val+1 := P.mem.mp i.property
    have hl : i.val ∉ P.L := by rw [Zones.L,Zones.mem];omega
    have hr : i.val ∉ P.R := by rw [Zones.R,Zones.mem];omega
    have hs : i.val ∈ P.errors A := by
      by_cases ha : i.val ∈ A <;> simp [Zones.errors,ha,hl,hr]
    have e := congrFun h ⟨i.val,hs⟩
    change P.pack ((fun _ => 0,fun _ => 0),x) i.val =
      P.pack ((fun _ => 0,fun _ => 0),y) i.val at e
    rwa [P.pack_M _ r i,P.pack_M _ r i] at e
  rw [← P.errors_card]
  exact (Fintype.card_le_of_injective f hi).trans (Λ.basis_card _)

theorem Local.linear_complex (H : Λ.Local R b) (A : Λ.Region) (hb : 0 < b)
    (hx : 0 < z.re) (hx' : z.re ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    Cheap (1/z.re) (Λ.across A (cp H.σ z))
      (exp (linearCost D d R * Λ.boundary A * (b*‖z‖)) + δ) := by
  let P := Λ.rawCut A
  have hl : P.Locality R := fun i j _ => (P.upper i).trans (by omega)
  have hc := P.layer_cost H Λ.size_pos hb.le hl (Λ.collar A R) (by
    intro Z h hl hr
    rw [show P.L = A from rawCut_L A] at hl
    rw [show P.R = Aᶜ from rawCut_R A] at hr
    exact Λ.crossing_hits_collar h hl hr)
  have hm : P.mistakes A = 0 := by simp [Zones.mistakes,P,rawCut_L,rawCut_R]
  have ht := P.bad_card A
  rw [hm,pow_zero] at ht
  have he : Fintype.card (P.Bad A) = 1 := Nat.le_antisymm ht Fintype.card_pos
  have he' : 2 * (siteCost D d R * ((Λ.collar A R).card*b)) * ‖z‖ ≤
      linearCost D d R * Λ.boundary A * (b*‖z‖) := by
    have ha : ((Λ.collar A R).card:ℝ) ≤ (Λ.boundary A:ℝ) * ((2*R+1:ℕ)^D:ℕ) := by
      exact_mod_cast Λ.collar_card A R
    unfold linearCost
    have hs : 0 ≤ siteCost D d R := by unfold siteCost; positivity
    calc
      _ ≤ 2 * (siteCost D d R * ((Λ.boundary A * ((2*R+1:ℕ)^D:ℕ):ℝ)*b)) * ‖z‖ := by
        push_cast at ha ⊢
        gcongr
      _ = _ := by push_cast; ring
  have hf (a d' : Layer P.slabs) := hc.linear_complex hx hx' a d' δ hδ
  simp only [Energy.relabel_gibbs,cp_relabel] at hf
  have heq := P.restore A _ hx hx' hf
  rw [he,Nat.cast_one,one_pow,one_mul] at heq
  exact heq.mono (add_le_add (exp_le_exp.mpr he') le_rfl)

def complexBudget (D d R : ℕ) (a u : ℕ) (b : ℝ) (z : ℂ) :=
  let G := geometryCost D R
  let B := siteCost D d R * (G*u*a*b)
  2*(G*u*a)*log d + log 16 +
    z.re*(5*(G*u*a*log d) + 2*log 16 + 4*B/u/u) + 4*B*‖z‖^2/(z.re*u)/u

theorem Local.complex_at_width (H : Λ.Local R b) (A : Λ.Region) (hr : 1 ≤ R)
    (hb : 0 < b) (hu : 0 < u) (hz : 0 < z.re) (hz' : z.re < 1) :
    Cheap (1/z.re) (Λ.across A (cp H.σ z)) (exp (complexBudget D d R (Λ.boundary A) u b z)) := by
  obtain ⟨P,hl,hm⟩ := Λ.smooth_zones A hu hr
  have hc := P.layer_cost H Λ.size_pos hb.le hl (P.errors A)
    (P.touches A (by positivity) hl)
  rw [P.errors_card] at hc
  have hf (a d' : Layer P.slabs) := hc.complex_block hu rfl hz hz' a d'
  simp only [Energy.relabel_gibbs,cp_relabel] at hf
  apply (P.restore A _ hz hz'.le hf).mono
  have hd : (1:ℝ) ≤ d := by exact_mod_cast Λ.size_pos
  have hp : (0:ℝ) < d := by linarith
  have hs := log_nonneg hd
  have hdim : log (Fintype.card (Layer P.slabs)) ≤
      geometryCost D R*u*Λ.boundary A*log d := by
    have hk : (Fintype.card (Layer P.slabs):ℝ) ≤ (d:ℝ)^P.mistakes A :=
      by exact_mod_cast P.layer_card A
    apply (log_le_log (by positivity) hk).trans
    rw [log_pow]
    exact mul_le_mul_of_nonneg_right hm hs
  have hb' : (Fintype.card (P.Bad A) : ℝ) ≤ exp (geometryCost D R*u*Λ.boundary A*log d) := by
    have e : (Fintype.card (P.Bad A):ℝ) ≤ (d:ℝ)^P.mistakes A :=
      by exact_mod_cast P.bad_card A
    apply e.trans
    rw [← exp_log (pow_pos hp (P.mistakes A)),exp_le_exp,log_pow]
    exact mul_le_mul_of_nonneg_right hm hs
  have hc' : 0 ≤ siteCost D d R := by unfold siteCost; positivity
  let B := siteCost D d R * (geometryCost D R*u*Λ.boundary A*b)
  have hw : siteCost D d R * (P.mistakes A * b) ≤ B :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hb.le) hc'
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb' 2)
    (by positivity : 0 ≤ (16:ℝ)*exp _)).trans
  rw [sq,← exp_add, ← exp_log (by norm_num : (0:ℝ)<16), ← exp_add,← exp_add,exp_le_exp]
  unfold complexBudget
  dsimp only
  have h16 := exp_log (by norm_num : (0:ℝ)<16)
  simp only [h16]
  rw [← two_mul,← mul_assoc 2,← add_assoc,← add_assoc]
  gcongr

end Box
end JointAreaLaws
