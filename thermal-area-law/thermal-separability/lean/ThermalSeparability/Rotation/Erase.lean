import ThermalSeparability.Rotation.Retain

/-! One angle suffices. Keep the old A-label, drop everything else,
and move a common ordered product to the mirror. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

variable {L : List (Powers.Site B)} {v : ℝ}

theorem undo_inside (h : ∀ p ∈ L, p.Before Q) (ρ : State (A × B)) (v : ℝ) :
    (Q.add A).Contains (undo ρ L v) := by
  have k : ∀ p ∈ L.reverse, p.Before Q := by simpa
  unfold undo buffers
  generalize angle L v = y
  generalize L.reverse = J at k ⊢
  clear h
  induction J with
  | nil => exact .one _
  | cons P J ih =>
    exact ((β_support ..).mono (k _ List.mem_cons_self).add).mul
      (ih (fun _ h => k _ (List.mem_cons_of_mem _ h)))

theorem erase (hp : ρ.Faithful) (pq : P.Before Q) (hl : ∀ R ∈ L, R.Before Q)
    (v : ℝ) :
    kms (ρ.relabel (Q.add A).split) ≤ 2 * (Columns.gap ρ (Q.add A) (reset ρ P (axis v))
    + 2*matHsNorm ((takeOut ρ P v - chain ρ L (angle L v)) * ρ.eval sqrt)
    + 2*matHsNorm (drive ρ L v * ρ.eval sqrt - ρ.eval sqrt * drive ρ L v)) := by
  let F := paired (putBack ρ P v) (undo ρ L v)
  let G := fun i => F i * drive ρ L v
  obtain ⟨M,hm,eq⟩ := undo_form hp L v
  have hF : Iso F := by
    unfold F
    rw [eq];exact paired_iso (put_iso hp _ _) (embed_unitary _ hm)
  have hE : Emits (fstOp A B) F := by
    unfold F
    rw [eq];exact paired_emits (put_iso hp _ _) hm
  have f : Within (Q.add A) F := fun i =>
    (((put_support ..).mono pq.add).mul (link_inside _ _)).mul (undo_inside hl ρ _)
  have hg : Within (Q.add A) G := f.mul (drive_inside hl _ _)
  have hr : Within (Q.add A) (reset ρ P (axis v)) := fun i =>
    (reset_inside ..).mono pq.add
  have e : G = paired (putBack ρ P v) (chain ρ L (angle L v)) := by
    funext i
    unfold G F
    rw [paired,paired,Matrix.mul_assoc]
    rfl
  have k := remove_error hp hr hg
  have he : Columns.size ρ (reset ρ P (axis v) - G) =
      matHsNorm ((takeOut ρ P v - chain ρ L (angle L v)) * ρ.eval sqrt) := by
    rw [reset_axis,e,paired_right_sub,paired_norm (put_iso hp _ _)]
  rw [he] at k
  exact (canonical_drop hE f hF hp).trans (mul_le_mul_of_nonneg_left
    ((mirror hp f hF (drive_unit hp _ _) (drive_inside hl _ _)).trans
      (add_le_add k le_rfl)) (by norm_num))

def fraction (ρ : State (A × B)) (Q : Powers.Site B) (L : List (Powers.Site B)) (v : ℝ) :=
  matHsNorm ((takeOut ρ Q v - chain ρ L (angle L v)) * ρ.eval sqrt)

theorem erase_four (hp : ρ.Faithful) (pq : P.Before Q) (hl : ∀ R ∈ L, R.Before Q) (v : ℝ) :
    kms (ρ.relabel (Q.add A).split)^2 ≤ 64 * (
      Columns.distance ρ (Q.add A) (reset ρ P) v +
      (fraction ρ Q [P] v)^2 + (fraction ρ Q L v)^2 +
      matHsNorm (drive ρ L v * ρ.eval sqrt-ρ.eval sqrt*drive ρ L v)^2) := by
  have e : chain ρ [P] (angle [P] v) = takeOut ρ P v := by
    rw [angle,one_chain,show axis (-v) = -axis v by simp [axis],neg_neg];rfl
  have k : matHsNorm ((takeOut ρ P v - chain ρ L (angle L v))*ρ.eval sqrt) ≤
      fraction ρ Q [P] v + fraction ρ Q L v := by
    unfold fraction
    rw [e,Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,hs_flip (takeOut ρ Q v * _)]
    exact hs_triangle _ _ _
  have four (a b c d e y : ℝ) (hy : 0 ≤ y) (ha : 0 ≤ a)
      (h₁ : y ≤ 2*(a+2*b+2*e)) (h₂ : b ≤ c+d) :
      y^2 ≤ 64*(a^2+c^2+d^2+e^2) := by
    have q := pow_le_pow_left₀ hy (by linarith : y ≤ 4*(a+c+d+e)) 2
    nlinarith only [q,sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
      sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]
  exact four _ _ _ _ _ _ (trNorm_nonneg _) (matHsNorm_nonneg _)
    (erase hp pq hl v) k

end ThermalSeparability.Rotation
