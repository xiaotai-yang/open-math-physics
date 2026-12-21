import JointAreaLaws.Lower.Subspace

/-! Readouts need only be correct on the legal configurations. The
other outcomes are charged through the missing mass. -/
noncomputable section
namespace JointAreaLaws.Lower
open Gibbs Finset CkgGap Real
variable {X Y Ω G I : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype G] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Ω] [DecidableEq I]
  (ρ : State Ω) (s : X × Y ≃ Ω) (f : G ↪ Ω)

def observed (x : X) := ∑ g, if (s.symm (f g)).1 = x then diag ρ (f g) else 0

open Classical in
def discarded := ∑ z, if z ∈ Set.range f then 0 else diag ρ z

omit [Fintype G] in
theorem diag_relabel (z : X × Y) : diag (ρ.relabel s) z = diag ρ (s z) := by
  rw [diag,State.relabel_mat];rfl

omit [Fintype Y] [DecidableEq Y] [Fintype X] in
theorem observed_nn (x : X) : 0 ≤ observed ρ s f x :=
  sum_nonneg fun _ _ => by split;exact diag_nonneg _ _;exact le_rfl

theorem observed_le (x : X) : observed ρ s f x ≤ diag (left (ρ.relabel s)) x := by
  let g (z : Ω) := if (s.symm z).1 = x then diag ρ z else 0
  have h : ∑ z,g z = diag (left (ρ.relabel s)) x := by
    rw [← Equiv.sum_comp s g,Fintype.sum_prod_type,diag,left_mat,State.relabel_mat]
    simp [g,matPtrace2,Complex.re_sum,diag,Matrix.submatrix_apply]
  rw [← h]
  exact Tape.sum_embed f (fun z => by unfold g;split;exact diag_nonneg _ _;exact le_rfl)
    (fun _ _ => mem_univ _) f.injective.injOn (fun _ _ => le_rfl)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem total_discarded : (∑ g,diag ρ (f g)) + discarded ρ f = 1 := by
  rw [tagged_sum,discarded,← sum_add_distrib,← diag_sum ρ]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem observed_loss :
    ∑ x,(diag (left (ρ.relabel s)) x - observed ρ s f x) = discarded ρ f := by
  rw [sum_sub_distrib,diag_sum,← total_discarded ρ f]
  simp only [observed]
  rw [sum_comm (f := fun x g => if (s.symm (f g)).1 = x then diag ρ (f g) else (0:ℝ))]
  simp

omit [Fintype Y] [DecidableEq Y] [Fintype I] in
theorem observed_event (L : X → Finset I) (B : Finset I) :
    containsMass (observed ρ s f) L B =
      ∑ g, if B ⊆ L (s.symm (f g)).1 then diag ρ (f g) else 0 := by
  simp only [containsMass,observed,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single (s.symm (f g)).1]
  · simp
  · intro x _ hx;simp [Ne.symm hx]
  · simp

omit [Fintype Y] [DecidableEq Y] [Fintype I] in
theorem observed_symmetry (L : X → Finset I)
    (h : ∀ i j : I, ∃ P : Equiv.Perm G, ∀ g, diag ρ (f (P g)) = diag ρ (f g) ∧
      L (s.symm (f (P g))).1 = (L (s.symm (f g)).1).image (Equiv.swap i j)) :
    Exchangeable (observed ρ s f) L := by
  intro B i j hi hj
  rw [observed_event,observed_event]
  obtain ⟨P,hP⟩ := h i j
  rw [← Equiv.sum_comp P (fun g => if insert i B ⊆ L (s.symm (f g)).1 then diag ρ (f g) else 0)]
  refine sum_congr rfl fun g _ => ?_
  rw [(hP g).1,(hP g).2]
  apply if_congr _ rfl rfl
  rw [insert_subset_iff,insert_subset_iff]
  have ht (a : I) (S : Finset I) :
      a ∈ S.image (Equiv.swap i j) ↔ Equiv.swap i j a ∈ S := by
    rw [mem_image]
    exact ⟨fun ⟨b,hb,hb'⟩ => by rw [← hb'];simpa,
      fun he => ⟨_,he,Equiv.swap_apply_self _ _ _⟩⟩
  rw [ht,Equiv.swap_apply_left]
  apply and_congr_right
  intro _
  rw [Finset.subset_iff,Finset.subset_iff]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [ht,Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)]

theorem expected_le (L : X → Finset I) (R : Y → Finset I) :
    expectedMissing (ρ.relabel s) L R ≤
      (∑ g, diag ρ (f g) * missing (L (s.symm (f g)).1) (R (s.symm (f g)).2)) +
      discarded ρ f * Fintype.card I := by
  let M (z : Ω) := (missing (L (s.symm z).1) (R (s.symm z).2):ℝ)
  have he : expectedMissing (ρ.relabel s) L R = ∑ z, diag ρ z * M z := by
    rw [← Equiv.sum_comp s (fun z => diag ρ z * M z)]
    simp [M,expectedMissing,diag_relabel]
  rw [he,tagged_sum f (fun z => diag ρ z*M z),discarded,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  split
  · simp
  simp only [zero_add]
  exact mul_le_mul_of_nonneg_left (by unfold M missing;exact_mod_cast card_le_univ _) (diag_nonneg _ _)

end JointAreaLaws.Lower
