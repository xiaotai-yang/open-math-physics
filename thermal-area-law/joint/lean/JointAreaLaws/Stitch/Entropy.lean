import JointAreaLaws.Stitch.Exterior

/-! A variational inequality for a pair of states with matching overlap. It avoids requiring a tripartite state with prescribed overlapping marginals. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y T : Type} {k u : ℕ} {W : Fin k → Type}
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)] {b : ℝ}

theorem entropy_end (e : T ≃ X × Y) (ρ : State (A × T)) (D : Energy (A × X)) :
    S ρ ≤ (ρ.mean (extend A e D.mat)).re + log D.Z + log (Fintype.card Y) := by
  let f := (prodCongr (Equiv.refl A) e).trans (prodAssoc _ _ _).symm
  let F := (D.pair (zeroEnergy Y)).relabel f
  have he : F.mat = extend A e D.mat := by
    rw [show F = _ from rfl,Energy.relabel_mat,Energy.pair_mat,zeroEnergy_mat,kronecker_zero,add_zero]
    rfl
  have hz : log F.Z = log D.Z + log (Fintype.card Y) := by
    rw [show F = _ from rfl,Energy.relabel_Z,Energy.pair_Z,zeroEnergy_Z,log_mul D.Z_pos.ne' (by positivity)]
  have h := Decode.entropy_upper ρ F
  rwa [he,hz,← add_assoc] at h

def allowance (T : Type) [Fintype T] (b : ℝ) (u : ℕ) :=
  64 + 13 * log (Fintype.card T) + 12*b/u/u

theorem charges (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : Fin k → Type) [∀ i,Fintype (W i)] [∀ i,Nonempty (W i)]
    (b : ℝ) (hb : 0 ≤ b) (u : ℕ) :
    log (Fintype.card (Y × Layer W)) + log (Fintype.card (X × Layer W)) +
      Replica.tax (Double X Y W) b u +
      (5*log (Fintype.card (Layer W)) + 2*log 16 + 4*b/((↑(2*u:ℕ):ℝ))/((↑(2*u:ℕ):ℝ))) ≤
      allowance (Space X Y W) b u := by
  have hl (Z : Type) [Fintype Z] [Nonempty Z] : 0 ≤ log (Fintype.card Z) :=
    log_nonneg (by exact_mod_cast Fintype.card_pos (α := Z))
  rw [Replica.tax,double_card,log_pow,allowance]
  have hp (J K : Type) [Fintype J] [Fintype K] [Nonempty J] [Nonempty K] :
      log (Fintype.card (J × K)) = log (Fintype.card J) + log (Fintype.card K) := by
    rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  simp only [Space,hp]
  push_cast
  have ht : 0 ≤ b/u/u := by positivity
  simp only [div_eq_mul_inv,_root_.mul_inv_rev] at ht ⊢
  linarith [hl X,hl Y,hl (Layer W),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

theorem join {L : Op (A × X)} {R : Op (B × Y)} {M : Op (Space X Y W)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hm : M.IsHermitian)
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : k = 8*(2*u))
    (E : Energy ((A × B) × Space X Y W)) (hE : E.mat = whole L R M)
    (ρ : State (A × Space X Y W)) (σ : State (B × Space X Y W))
    (τ : State (Space X Y W)) (ht : τ.Faithful)
    (hρ : (right ρ).mat = τ.mat) (hσ : (right σ).mat = τ.mat) :
    S ρ + S σ - ((ρ.mean (extend A (fstView X Y W) L)).re +
      (σ.mean (extend B (sndView X Y W) R)).re + (τ.mean M).re) ≤
    log E.Z + allowance (Space X Y W) b u := by
  obtain ⟨D,G,h,hz⟩ := reference L R M E hE hl hr hs hc (by omega : 0 < 2*u) hk
  have hj := compatible (hl.sub D.hermitian) (hr.sub G.hermitian) hm hs hc hu (by omega)
    h ρ σ τ ht hρ hσ
  rw [map_sub,map_sub,State.mean_diff,State.mean_diff,Complex.sub_re,Complex.sub_re] at hj
  have h₁ := entropy_end (fstView X Y W) ρ D
  have h₂ := entropy_end (sndView X Y W) σ G
  linarith [charges X Y W b hs.nonneg u]


end JointAreaLaws.Stitch
