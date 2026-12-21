import JointAreaLaws.PathsTime

/-! Backward propagation through a single continuous interval. -/
noncomputable section
namespace JointAreaLaws.Box.Window
open Matrix Gibbs CkgGap Real
open scoped Matrix.Norms.L2Operator

variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (W : Λ.Window R b)

def bracket (U X : Op Λ.Config) := U*X-X*U

def advance (V : Op Λ.Config) (t : ℝ) := flow W.K t * V * flow W.T (-t)

@[simp] theorem advance_zero (V : Op Λ.Config) : W.advance V 0 = V := by simp [advance]

theorem back_deriv (K : Op Λ.Config) (h t : ℝ) :
    HasDerivAt (fun r : ℝ => flow K (h-r)) (-(flow K (h-t)*K)) t := by
  simpa using (flow_deriv' K (h-t)).scomp t ((hasDerivAt_id' t).const_sub h)

theorem advance_deriv (V : Op Λ.Config) (t : ℝ) :
    HasDerivAt (W.advance V) (W.K * W.advance V t - W.advance V t * W.T) t := by
  have e := ((flow_deriv W.K t).mul_const V).mul
    ((flow_deriv' W.T (-t)).scomp t (hasDerivAt_id' t).neg)
  simpa only [advance, Pi.mul_apply, Function.comp_apply, neg_smul,one_smul,
    Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg] using e

/-- Differentiate the sandwich after moving the exterior dynamics
onto its two ends. -/
theorem sandwich_deriv (f : TestFn Λ) (L M A B : Op Λ.Config)
    (F : ℝ → Op Λ.Config) (h t : ℝ) {Y : Op Λ.Config} (dF : HasDerivAt F Y t) :
    HasDerivAt (fun r => f (L*flow A (h-r)*F r*(flow B (r-h)*M)))
      (f (L*flow A (h-t)*(Y - A*F t + F t*B)*(flow B (t-h)*M))) t := by
  have dl := (back_deriv A h t).const_mul L
  have dr := ((flow_deriv B (t-h)).scomp t ((hasDerivAt_id' t).sub_const h)).mul_const M
  let g : Op Λ.Config →L[ℝ] ℂ :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r a => by
        change f (r • a) = r • f a
        simpa only [Complex.coe_smul] using map_smul f (r:ℂ) a
      cont := f.continuous }
  have he := g.hasFDerivAt.comp_hasDerivAt t ((dl.mul dF).mul dr)
  simp only [Function.comp_apply, Pi.mul_apply,one_smul] at he
  have e : L * (-(flow A (h-t)*A)) * F t + L*flow A (h-t)*Y =
      L*flow A (h-t)*(Y-A*F t) := by noncomm_ring
  rw [e] at he
  have e' : L*flow A (h-t)*(Y-A*F t)*(flow B (t-h)*M) +
      L*flow A (h-t)*F t*(B*flow B (t-h)*M) =
      L*flow A (h-t)*(Y-A*F t+F t*B)*(flow B (t-h)*M) := by noncomm_ring
  rw [e'] at he
  exact he

theorem factor_deriv (f : TestFn Λ) (L M V : Op Λ.Config) (h t : ℝ) :
    HasDerivAt (fun r => f (L*flow W.J (h-r)*W.advance V r*(flow W.O (r-h)*M)))
      (f (L*flow W.J (h-t)*bracket (W.K-W.J) (W.advance V t)*(flow W.O (t-h)*M))) t := by
  have e := sandwich_deriv f L M W.J W.O _ h t (W.advance_deriv V t)
  have he : W.K*W.advance V t - W.advance V t*W.T - W.J*W.advance V t + W.advance V t*W.O =
      bracket (W.K - W.J) (W.advance V t) := by
    rw [bracket,← W.cancel]
    have hj : W.T = W.K-W.J+W.O := by rw [← W.cancel,sub_add_cancel]
    rw [hj]
    noncomm_ring
  rwa [he] at e

theorem comm_deriv (f : TestFn Λ) (L M U V : Op Λ.Config) (h t : ℝ) :
    HasDerivAt (fun r => f (L*flow W.K (h-r)*bracket U (W.advance V r)*(flow W.T (r-h)*M)))
      (f (L*flow W.K (h-t)*
        (bracket U W.K * W.advance V t - W.advance V t * bracket U W.T)*
        (flow W.T (t-h)*M))) t := by
  let Y := W.K * W.advance V t - W.advance V t * W.T
  have hd : HasDerivAt (fun r => bracket U (W.advance V r)) (bracket U Y) t :=
    ((W.advance_deriv V t).const_mul U).sub ((W.advance_deriv V t).mul_const U)
  have e := sandwich_deriv f L M W.K W.T _ h t hd
  have he : bracket U Y - W.K * bracket U (W.advance V t) + bracket U (W.advance V t) * W.T =
      bracket U W.K * W.advance V t - W.advance V t * bracket U W.T := by
    unfold bracket Y; noncomm_ring
  rwa [he] at e

theorem compare {h : ℝ} (hh : 0 ≤ h) {F F' : ℝ → ℂ} {g g' : ℝ → ℝ}
    (he : ∀ t, HasDerivAt F (F' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h₀ : ‖F 0‖ ≤ g 0) (hd : ∀ t, 0 ≤ t → t ≤ h → ‖F' t‖ ≤ g' t) :
    ‖F h‖ ≤ g h :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (he t).continuousAt.continuousWithinAt)
    (fun t _ => (he t).hasDerivWithinAt) h₀ hg (fun t ht => hd t ht.1 ht.2.le) ⟨hh,le_rfl⟩

end JointAreaLaws.Box.Window
