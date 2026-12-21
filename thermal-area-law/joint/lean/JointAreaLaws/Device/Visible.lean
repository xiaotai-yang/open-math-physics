import JointAreaLaws.Device.LocalRead

/-! Transport through a partition of the memory. Only the square is
needed for the readout. Everything in the exterior is determined by
the auxiliary record. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Clock Tree Lower Equiv
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

structure Cut (R : Type) (m n : ℕ) (A B : Type) where
  place : A × B ≃ Raw R m n
  visible : ∀ a b c,Sees (place (a,b)) (place (a,c))
  auxiliary : ∀ z w,(separate R m n z).2 = (separate R m n w).2 →
    (place.symm z).2 = (place.symm w).2

variable {X Y Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [DecidableEq Q]

theorem entropy_from_diag [Nonempty X] (ρ : State X) (p : X → ℝ) {t : ℝ}
    (ht : ∑ x,exp (-p x) ≤ exp t) :
    S ρ ≤ (∑ x,Lower.diag ρ x*p x) + t := by
  let D : Energy X := ⟨1,one_mem _,p⟩
  have he : D.mat = diagonal (fun i => (p i:ℂ)) := by simp [D,Energy.mat]
  have hz : log D.Z ≤ t := (log_le_iff_le_exp D.Z_pos).mpr ht
  have h := Decode.entropy_upper ρ D
  rw [he,Lower.diag_test] at h
  linarith

omit [DecidableEq Q] in
theorem forgotten_entropy [Nonempty X] [Nonempty Y] (ρ : State (X × Y)) (p : X × Y → ℝ)
    {t : ℝ} (a : Q → ℝ) (hf : ∑ q, exp (-a q) ≤ exp t) (f : X × Y → Q)
    (hp : ∀ z,a (f z) = p z) (hi : ∀ z w, f z = f w → z.2 = w.2) :
    S (right ρ) ≤ (∑ z,Lower.diag ρ z * p z)+t := by
  have ex (y : Y) : ∃ x,∀ u,p (x,y) ≤ p (u,y) := by
    obtain ⟨x,_,hx⟩ := exists_min_image univ (fun i => p (i,y)) univ_nonempty
    exact ⟨x,fun _ => hx _ (mem_univ _)⟩
  choose j hj using ex
  let g (y) := f (j y,y)
  have hg : Function.Injective g := fun _ _ e => hi _ _ e
  have hs : (∑ y, exp (-p (j y,y))) ≤ exp t :=
    (Lower.Tape.sum_embed g (fun _ => (exp_pos _).le) (fun _ _ => mem_univ _)
      hg.injOn (fun i _ => by unfold g; rw [hp])).trans hf
  apply (entropy_from_diag _ (fun y => p (j y,y)) hs).trans
  apply add_le_add _ le_rfl
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
  apply sum_le_sum
  intro y _
  have e : Lower.diag (right ρ) y = ∑ x,Lower.diag ρ (x,y) := by
    simp only [Lower.diag,right_mat,CkgGap.matPtrace1,Complex.re_sum]
  rw [e,sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hj y x) (diag_nonneg _ _)

namespace Cut
variable {R A B : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {m n : ℕ} (P : Cut R m n A B)

def label (a : A) := readRaw (P.place (a,Classical.arbitrary B))

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A] in
theorem visible_eq (a : A) (b : B) : P.label a = readRaw (P.place (a,b)) :=
  read_inside (P.visible _ _ _)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A] in
theorem label_on (z : Raw R m n) : P.label (P.place.symm z).1 = readRaw z := by
  rw [P.visible_eq _ (P.place.symm z).2,Prod.mk.eta,apply_symm_apply]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A] in
theorem onto (hn : 2^m ≤ n+1) : Function.Surjective P.label := by
  intro u
  obtain ⟨z,rfl⟩ := observe_surj hn u
  exact ⟨(P.place.symm (encode R m n z)).1, by rw [label_on,readRaw,symm_apply_apply]⟩

theorem exterior (ρ : State (Raw R m n)) (h : ℝ) :
    S (right (ρ.relabel P.place)) ≤ h * (ρ.mean (asNumber number)).re + tax R m n h := by
  have he : (∑ z,Lower.diag (ρ.relabel P.place) z * (h*number (P.place z))) =
      h * (ρ.mean (asNumber number)).re := by
    rw [asNumber,diag_test,mul_sum,← Equiv.sum_comp P.place
      (fun z => h*(Lower.diag ρ z * number z))]
    exact sum_congr rfl fun z _ => by simp only [Lower.diag,State.relabel_mat,submatrix_apply];ring
  rw [← he]
  refine forgotten_entropy _ _ (auxCharge h) (aux_total R m n h)
    (fun z => (separate R m n (P.place z)).2) (fun z => aux_eq _ _) ?_
  intro z w he
  simpa using P.auxiliary _ _ he

end Cut
end JointAreaLaws.Device
