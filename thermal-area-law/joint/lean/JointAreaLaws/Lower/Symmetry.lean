import JointAreaLaws.Lower.Partial
import JointAreaLaws.Lower.Alternating

/-! Relabeling the decoded addresses acts on the legal span. On that
span the entire Gibbs diagonal is invariant under label swaps. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Equiv Finset
open scoped Matrix.Norms.L2Operator

variable {m n : ℕ}
def recolor (u : Bits m → Bits m) (p : Good m n) : Good m n := (p.1,u ∘ p.2)

theorem recolor_invol {u : Bits m → Bits m} (h : Function.Involutive u) :
    Function.Involutive (recolor (n := n) u) :=
  fun _ => Prod.ext rfl (funext fun _ => h _)

variable [NeZero m]

theorem recolor_map (u : Bits m → Bits m) (e : Fin n) (g : Cmd m) :
    (g.rule e).Maps (g.rule e) (recolor u) := by
  intro p
  refine ⟨Prod.ext rfl ?_,rfl,rfl⟩
  change Cmd.gate e (Cmd.twist (p.1.val e) g) (u ∘ p.2) =
    u ∘ Cmd.gate e (Cmd.twist (p.1.val e) g) p.2
  cases Cmd.twist (p.1.val e) g <;> rfl

theorem check_comm (P : Good m n → Good m n) (z : Site m n) :
    Commute (partialPerm (code m n) P) (check z) := by
  change _ * _ = _ * _
  ext x y
  rw [check,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : x ∈ Set.range (code m n)
  · obtain ⟨p,rfl⟩ := h
    rw [partial_in,bad_good]
    split
    · subst y;rw [bad_good];simp
    simp
  rw [partial_out _ _ _ h];simp

abbrev symmetry (n : ℕ) (u : Bits m → Bits m) := partialPerm (code m n) (recolor u)

theorem ham_comm (n : ℕ) (u : Bits m → Bits m) (hu : Function.Involutive u) :
    Commute (symmetry n u) (ham m n) := by
  rw [ham]
  apply Commute.sum_right
  rintro (z|⟨e,g⟩) _
  · exact check_comm _ _
  exact partial_rule _ _ (recolor_invol hu) _ _ (g.device_maps e) (recolor_map _ _ _)

variable (E : Energy (Space m n)) {β : ℝ} (he : E.mat = (β:ℂ) • ham m n)
include he

theorem energy_comm (u : Bits m → Bits m) (hu : Function.Involutive u) :
    Commute (symmetry n u) E.mat := by rw [he];exact (ham_comm _ _ hu).smul_right _

theorem Gibbs_recolor (u : Bits m → Bits m) (hu : Function.Involutive u) (p : Good m n) :
    Lower.diag E.gibbs (code m n (recolor u p)) = Lower.diag E.gibbs (code m n p) := by
  have h := (energy_comm E he u hu).neg_right.exp_right
  rw [← E.boltzmann] at h
  have e := partial_diag (code m n) (recolor u) h (recolor_invol hu) p
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at e
  exact congrArg Complex.re (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr E.Z_pos.ne') e)

theorem legal_projector :
    Commute (partialPerm (code m n) id) E.mat := energy_comm E he id (fun _ => rfl)

end JointAreaLaws.Lower.Tape
