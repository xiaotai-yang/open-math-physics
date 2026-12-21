import JointAreaLaws.Lower.Observed
import JointAreaLaws.Lower.Cut

/-! Decoders on a half-chain map every visible string to a set of
addresses. On the code their values are uniquely determined. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Equiv Finset
variable {m n k : ℕ} [NeZero m]

theorem reader {A : (chain m n).Region} {B : Finset (Fin (n+1))}
    (h : reads A B) {X : Type} (f : Good m n → X)
    (hf : ∀ p q, f p = f q → (chain m n).Agree A (code m n p) (code m n q)) :
    ∃ L : X → Finset (Bits m), (∀ x, (L x).card ≤ B.card) ∧ ∀ p, L (f p) = B.image p.2 := by
  classical
  let L (x : X) := if he : ∃ p, f p = x then B.image he.choose.2 else ∅
  refine ⟨L,fun x => ?_,fun p => ?_⟩
  · unfold L;split
    · exact card_image_le
    simp
  have he : ∃ q, f q = f p := ⟨p,rfl⟩
  rw [show L (f p) = _ from dif_pos he]
  exact image_congr fun r hr => funext fun i => safe_read (h r hr i) (hf _ _ he.choose_spec)

abbrev splitCut (m n k : ℕ) [NeZero m] := (chain m n).split (cut m n k)
abbrev LeftHalf (m n k : ℕ) [NeZero m] := (chain m n).Basis (cut m n k)
abbrev RightHalf (m n k : ℕ) [NeZero m] := (chain m n).Basis (cut m n k)ᶜ

def WestReader (L : LeftHalf m n k → Finset (Bits m)) :=
  ∀ p, L ((splitCut m n k).symm (code m n p)).1 = (west n k).image p.2
def EastReader (R : RightHalf m n k → Finset (Bits m)) :=
  ∀ p, R ((splitCut m n k).symm (code m n p)).2 = (east n k).image p.2

theorem half_readers (hn : n+1 = 2^m) (hk : n+1 = 2*k) :
    ∃ (L : LeftHalf m n k → Finset (Bits m)) (R : RightHalf m n k → Finset (Bits m)),
      (∀ x, 2*(L x).card ≤ Fintype.card (Bits m)) ∧
      (∀ y, 2*(R y).card ≤ Fintype.card (Bits m)) ∧ WestReader L ∧ EastReader R := by
  obtain ⟨L,hl,hl'⟩ := reader (reads_west m n k)
    (fun p => ((splitCut m n k).symm (code m n p)).1)
    (fun _ _ h => Box.agree_iff.mpr h)
  obtain ⟨R,hr,hr'⟩ := reader (reads_east m n k)
    (fun p => ((splitCut m n k).symm (code m n p)).2)
    (fun _ _ h => Box.agree_out.mpr h)
  have hc : Fintype.card (Bits m) = n+1 := by simp [Bits,hn]
  refine ⟨L,R,fun x => ?_,fun y => ?_,hl',hr'⟩
  · have := hl x; rw [west_card hk] at this; omega
  · have := hr y; rw [east_card hk] at this; omega

variable {L : LeftHalf m n k → Finset (Bits m)} {R : RightHalf m n k → Finset (Bits m)}
  (E : Energy (Space m n)) (he : E.mat = (cooling m n:ℂ) • ham m n)

include he in
theorem western_symmetry (hl : WestReader L) :
    Exchangeable (observed E.gibbs (splitCut m n k) (code m n)) L := by
  apply observed_symmetry
  intro i j
  have hu : Function.Involutive (swap i j) := fun x => swap_apply_self _ _ x
  refine ⟨(recolor_invol (n := n) hu).toPerm _,fun p => ⟨Gibbs_recolor E he _ hu p,?_⟩⟩
  rw [hl,hl,image_image]
  rfl

theorem vacancy_sum (ρ : State (Space m n)) (hn : n+1 = 2^m) (hk : n+1 = 2*k) :
    (∑ p : Good m n, diag ρ (code m n p) *
      missing ((west n k).image p.2) ((east n k).image p.2)) ≤ vacancies ρ + 2 := by
  have ht : ∑ p, diag ρ (code m n p) ≤ 1 := by
    rw [← diag_sum ρ]
    exact sum_embed (code m n) (diag_nonneg ρ) (fun _ _ => mem_univ _)
      (code m n).injective.injOn (fun _ _ => le_rfl)
  have he (p : Good m n) :
      (missing ((west n k).image p.2) ((east n k).image p.2):ℝ) ≤
      (n+1:ℝ) - (labels p.2).card + 2 := by
    have hc : (labels p.2).card ≤ n+1 := card_image_le.trans_eq
      (card_univ.trans (Fintype.card_fin _))
    have h := Nat.cast_le (α := ℝ) |>.mpr (omissions hn hk p.2)
    rw [Nat.cast_add,Nat.cast_sub hc,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
    exact h
  refine (sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (he p) (diag_nonneg _ _))).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,vacancies]
  linarith

include he in
theorem expected_vacancies (hn : n+1 = 2^m) (hk : n+1 = 2*k)
    (hl : WestReader L) (hr : EastReader R) :
    expectedMissing (E.gibbs.relabel (splitCut m n k)) L R ≤ 4 + (n+1:ℝ)/1000 := by
  have h := expected_le E.gibbs (splitCut m n k) (code m n) L R
  unfold WestReader at hl
  unfold EastReader at hr
  simp only [hl,hr] at h
  apply h.trans
  have h₀ : 0 ≤ discarded E.gibbs (code m n) :=
    sum_nonneg fun _ _ => by split; exact le_rfl;exact diag_nonneg _ _
  have hi : discarded E.gibbs (code m n) * Fintype.card (Bits m) ≤ 1 := by
    rw [show Fintype.card (Bits m) = n+1 by simp [Bits,hn]]
    apply le_trans _ (thermal_illegal hn E he)
    apply mul_le_mul_of_nonneg_left _ h₀
    have hv := Nat.lt_two_pow_self (n := n+1)
    exact_mod_cast hv.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have ha := vacancy_sum E.gibbs hn hk
  have hb := thermal_vacancies hn E he
  linarith

end JointAreaLaws.Lower.Tape
