import ThermalSeparability.Rotation.Nested

/-! Reading a squared error off each boundary. At the imaginary
boundary the right unitary can be removed since the difference is
supported in the prefix carrying that marginal. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

variable {L : List (Powers.Site B)}

omit [Nonempty A] in
theorem lp_isometry {ρ : State B} (hp : ρ.Faithful) (P : Powers.Site B)
    (t : ℝ) : liftPower P ρ (axis t) ∈ unitaryGroup B ℂ :=
  embed_unitary _ (cp_unitary _ (P.faithful hp) _)

omit [Nonempty A] in
theorem supports_adj {X : Op B} (k : P.Contains X) : P.Contains Xᴴ := by
  obtain ⟨M,rfl⟩ := k
  exact ⟨_,embed_star _ _⟩

omit [Nonempty A] in
theorem supports_sub {X Y : Op B} (k : P.Contains X) (l : P.Contains Y) :
    P.Contains (X-Y) := by
  obtain ⟨M,rfl⟩ := k
  obtain ⟨N,rfl⟩ := l
  exact ⟨_,map_sub _ _ _⟩

omit [Nonempty A] in
theorem right_invariant {ρ : State B} {X : Op B} (hp : ρ.Faithful) (k : P.Contains X) (t : ℝ) :
    matHsNorm (X * liftPower P ρ (axis t) * ρ.eval sqrt) = matHsNorm (X * ρ.eval sqrt) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [state_norm,state_norm,conjTranspose_mul,lp_star,
    show star (axis t) = -axis t by simp [axis],← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ X,
    ← Powers.turn,turn_mean hp ((supports_adj k).mul k)]

def takeOut (ρ : State (A × B)) (P : Powers.Site B) (u : ℝ) :=
  β ρ P (axis u) * α ρ P (-axis u)

def putBack (ρ : State (A × B)) (P : Powers.Site B) (u : ℝ) :=
  α ρ P (edge u) * β ρ P (-edge u)

theorem α_support (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) :
    (P.add A).Contains (α ρ P z) := ⟨_,rfl⟩

theorem β_support (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) :
    (P.add A).Contains (β ρ P z) := P.skip_before _

theorem put_support (ρ : State (A × B)) (P : Powers.Site B) (t : ℝ) :
    (P.add A).Contains (putBack ρ P t) := (α_support ..).mul (β_support ..)

theorem take_support (ρ : State (A × B)) (P : Powers.Site B) (t : ℝ) :
    (P.add A).Contains (takeOut ρ P t) := (β_support ..).mul (α_support ..)

theorem alpha_unit (h : ρ.Faithful) (P : Powers.Site B) (u : ℝ) :
    α ρ P (-axis u) ∈ unitaryGroup _ ℂ := by
  rw [show -axis u = axis (-u) by simp [axis]]
  exact lp_isometry h _ _

theorem take_unit (h : ρ.Faithful) (P : Powers.Site B) (u : ℝ) :
    takeOut ρ P u ∈ unitaryGroup _ ℂ :=
  (unitaryGroup _ ℂ).mul_mem (lp_isometry h _ _) (alpha_unit h P _)

theorem take_error (h : ρ.Faithful) (hn : nested L) (hl : L ≠ [])
    (hq : ∀ P ∈ L, P.Before Q) (u : ℝ) :
    matHsNorm ((takeOut ρ Q u - chain ρ L (axis (-u)/L.length))*ρ.eval sqrt)^2 ≤
      2*(1-(score ρ Q L (axis (-u))).re) := by
  have k := norm_error h hn hl hq (z:=axis (-u)) (by simp) (by simp)
  let T := chain ρ L (axis (-u)/L.length)
  have localT := chain_supported ρ hq (axis (-u)/L.length)
  have hu : β ρ Q (-axis u) ∈ unitaryGroup _ ℂ := by
    rw [show -axis u = axis (-u) by simp [axis]]
    exact lp_isometry h _ _
  rw [←right_invariant h (supports_sub (take_support ρ Q u) localT) u,
      ←matHsNorm_mul_unitary_left hu _,←Matrix.mul_assoc,←Matrix.mul_assoc,
      Matrix.mul_sub,takeOut,←Matrix.mul_assoc,Matrix.sub_mul,Matrix.sub_mul]
  have ha : α ρ Q (-axis u)*α ρ Q (axis u) = 1 := by rw [α,α,lp_mul,neg_add_cancel,lp_zero h]
  have hb : β ρ Q (-axis u)*β ρ Q (axis u) = 1 := by rw [β,β,lp_mul,neg_add_cancel,lp_zero h]
  rw [hb,one_mul,show liftPower (Q.add A) ρ (axis u) = α ρ Q (axis u) from rfl,ha,one_mul]
  rw [combined,balance,show axis (-u) = -axis u by simp [axis],neg_neg] at k
  rw [show axis (-u) = -axis u by simp [axis]]
  exact k

theorem one_chain (ρ : State (A × B)) (P : Powers.Site B) (z : ℂ) :
    chain ρ [P] (z/([P].length:ℂ)) = β ρ P (-z) * α ρ P z := by
  simp [chain,buffers,physical]

theorem put_star (ρ : State (A × B)) (P : Powers.Site B) (t : ℝ) :
    (putBack ρ P t)ᴴ = β ρ P (-edge (-t)) * α ρ P (edge (-t)) := by
  rw [putBack,conjTranspose_mul,α,β,lp_star,lp_star,star_neg,
    show star (edge t) = edge (-t) by simp [edge,line]]
  rfl

theorem put_error (h : ρ.Faithful) (hp : P.Before Q) (u : ℝ) :
    ((right ρ).mean (matPtrace1
      ((putBack ρ P u - putBack ρ Q u)ᴴ * (putBack ρ P u - putBack ρ Q u)))).re ≤
      2*(1-(score ρ Q [P] (edge (-u))).re) := by
  have hn : nested [P] := by simp [nested]
  have hq : ∀ R ∈ [P], R.Before Q := by simpa
  have he := norm_error h hn (by simp) hq (z:=edge (-u)) (by simp) (by simp)
  let D := putBack ρ Q u - putBack ρ P u
  have hd : (Q.add A).Contains D :=
    supports_sub (put_support ..) ((put_support ..).mono hp.add)
  have e := beta_norm h (edge_re (-u)) (supports_adj hd)
  rw [conjTranspose_conjTranspose] at e
  have k : balance ρ Q (edge (-u)) Dᴴ = 1 - combined ρ Q [P] (edge (-u)) := by
    unfold D
    rw [conjTranspose_sub,put_star,put_star,combined,one_chain,balance,Matrix.mul_sub,
      Matrix.sub_mul,balance]
    simp only [β,α]
    rw [← Matrix.mul_assoc,lp_mul,add_neg_cancel,lp_zero h,one_mul,
      lp_mul,add_neg_cancel,lp_zero h]
  rw [k,Matrix.sub_mul,one_mul] at e
  rw [show putBack ρ P u - putBack ρ Q u = -D by unfold D;abel,conjTranspose_neg,neg_mul_neg]
  exact e.symm.le.trans he

end ThermalSeparability.Rotation
