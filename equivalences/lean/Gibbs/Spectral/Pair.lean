import Gibbs.Conditioning.Exterior
import Gibbs.Static.Covariance
import Gibbs.Spectral.Center

/-! # Removing the square roots via a real-time commutator bound -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def Energy.discrepancy (D : Energy ι) (A B : Op ι) :=
  D.gibbs.mean (A*B) - D.symmetric B A

lemma Energy.discrepancy_smul (D : Energy ι) (A B : Op ι) (z : ℂ) :
    D.discrepancy A (z • B) = z * D.discrepancy A B := by
  simp only [discrepancy,symmetric,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    State.mean_smul,smul_eq_mul,mul_div_assoc,mul_sub]

lemma Energy.discrepancy_bound (D : Energy ι) (A B : Op ι) :
    ‖D.discrepancy A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [discrepancy,← D.form_symmetric,mul_assoc,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((D.gibbs.mean_bound _).trans (norm_mul_le _ _))
    ((D.form_bound _ _).trans ?_))
  rw [Matrix.l2_opNorm_conjTranspose,mul_comm]

lemma homogeneous_test {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : Op κ → ℂ) (m : ∀ z : ℂ, ∀ B, f (z • B) = z * f B)
    (c : ℝ) (h : ∀ B : Op κ, ‖B‖ ≤ 1 → ‖f B‖ ≤ c) (B : Op κ) :
    ‖f B‖ ≤ c * ‖B‖ := by
  by_cases u : B = 0
  · have v := m 0 0
    simp only [zero_smul,zero_mul] at v
    simp only [u,v,norm_zero,mul_zero,le_refl]
  let z := (‖B‖:ℂ)
  let A := z⁻¹ • B
  have e : ‖A‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℂ) u).le
  have z0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u)
  have r : f B = z * f A := by unfold A; rw [← m,smul_inv_smul₀ z0]
  rw [r,norm_mul,show ‖z‖ = ‖B‖ from Complex.norm_real _ |>.trans
    (Real.norm_of_nonneg (norm_nonneg B)),mul_comm]
  exact mul_le_mul_of_nonneg_right (h A e) (norm_nonneg _)

variable {d R r s : ℕ} {J : ℝ} {F : Family d} {S : Sample d} {X Y : Region d}

lemma Sample.self_agrees (S : Sample d) {Q : Region d} (u : Q ⊆ S.sites) :
    Agrees u (total S.sites S.D) (StarAlgHom.id ℂ _) S.energy.mat := by
  rw [S.energy_mat]
  exact Agrees.refl _ _

lemma Bounds.discrepancy_at (b : Bounds F R J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ F, ∀ (X Y : Region d)
      (x : X ⊆ S.sites) (y : Y ⊆ S.sites), X.Nonempty → ∀ r s : ℕ, s+2*R ≤ r →
      Apart r X Y → ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
      ‖S.energy.discrepancy (localOp x A) (localOp y B)‖ ≤
        C * ((hood S.sites X r).card:ℝ)^3 * exp (-c*s) * ‖A‖ * ‖B‖ := by
  obtain ⟨K,hK,k⟩ := distant_region d
  obtain ⟨C,c,hC,hc,v⟩ := buffer_decay d R b.nonneg hK.le
  refine ⟨C,c,hC,hc,?_⟩
  intro S hS X Y x y n r s u e A
  apply homogeneous_test (fun B => S.energy.discrepancy (localOp x A) (localOp y B))
    (fun z B => by dsimp only; rw [map_smul,S.energy.discrepancy_smul])
  intro B hB
  let Q := hood S.sites X r
  let Z := hood S.sites X R
  have j : Z ⊆ Q := hood_mono (by omega)
  have i : X ⊆ Z := sub_hood x
  have w : Q ⊆ S.sites := hood_sub
  have f : Disjoint Y Q :=
    Finset.disjoint_left.mpr fun _ hy => (mem_sdiff.mp (right_outside y e le_rfl hy)).2
  have a := S.self_agrees w
  have p := (localOp_norm y B).trans hB
  have q := k (D := S.energy) (E := localOp y B) b.nonneg S.herm (b.range S hS)
    (b.incident S hS) w a (localOp_disjoint y w f B) p
    (double_hood (by omega : R+(s+R) ≤ r)) (n.mono i) j
  let G := brack (total Z S.D) (localOp i A)
  have hJ := b.nonneg
  have h0 : 0 ≤ K * J * (Q.card:ℝ)^2 := by positivity
  have hq : (1:ℝ) ≤ Q.card := Nat.one_le_cast.mpr (n.mono (i.trans j)).card_pos
  have l := q.slow p h0 (hamSpeed_pos d R J).le (Nat.cast_nonneg _) G
  have g := (a.restrict j).bracket (b.range S hS) (Subset.refl Z) i A
  rw [StarAlgHom.comp_apply,← g,id_embed] at l
  have z := S.energy.pairing_estimate l (by positivity)
    (localOp_disjoint y x (f.mono_right (i.trans j)) B A)
  have m : ‖G‖ ≤ 2*(J*Q.card)*‖A‖ := by
    have d' := ((b.incident S hS).restrict (j.trans w)).norm_total.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card j)) hJ)
    exact (commutator_cost _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left d' zero_le_two)
      (localOp_norm i A) (norm_nonneg _) (by positivity))
  refine z.trans ?_
  have a' := pairingError_nonneg h0 (hamSpeed d R J) s
  have b' := conditionError_nonneg h0 (hamSpeed d R J) s
  calc
    _ = pairingError (K*J*Q.card^2) (hamSpeed d R J) s * ‖G‖ := by unfold pairingError;ring
    _ ≤ bufferError d R J K Q.card s * ‖A‖ := by
      rw [bufferError,add_mul,mul_assoc (pairingError _ _ _)]
      exact (mul_le_mul_of_nonneg_left m a').trans
        (le_add_of_nonneg_right (mul_nonneg b' (norm_nonneg A)))
    _ ≤ _ := mul_le_mul_of_nonneg_right (v _ _ hq (Nat.cast_nonneg _)) (norm_nonneg A)

end Gibbs
