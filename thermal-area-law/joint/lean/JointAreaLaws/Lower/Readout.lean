import JointAreaLaws.Lower.Code

/-! The decoded bits of a register can be recovered on either side
whenever its incident tapes lie entirely on that side. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv
variable {m n : ℕ}

theorem wiring_fixed {x : World m n} {z : Site m n}
    (s : Finset (Fin n)) (hc : (s : Set (Fin n)).Pairwise (Function.onFun Commute (onTape x)))
    (h : ∀ e ∈ s, onTape x e z = z) : s.noncommProd (onTape x) hc z = z := by
  induction s using Finset.induction_on with
  | empty => rw [noncommProd_empty];rfl
  | @insert e s he ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ he,Perm.mul_apply,ih _
      (fun a ha => h a (mem_insert_of_mem ha)),h e (mem_insert_self _ _)]

theorem wiring_value {x : World m n} (hx : Legal x) {z : Site m n} (e : Fin n)
    (he : onTape x e z ≠ z) : wiring x z = onTape x e z := by
  have ht (j : Fin n) (hj : j ∈ univ.erase e) : onTape x j z = z := by
    by_contra h
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h'|h'
    · exact ordered_separation hx h' h he
    · exact ordered_separation hx h' he h
  rw [wiring,dif_pos hx,← univ.mul_noncommProd_erase (mem_univ e),Perm.mul_apply,
    wiring_fixed _ _ ht]

variable [NeZero m] {A : (chain m n).Region}

def safe (A : (chain m n).Region) (z : Site m n) :=
  coord m n z ∈ A ∧ ∀ (e : Fin n) (i : Fin (2*m)), place e i = z →
    ∀ j, coord m n (place e j) ∈ A

theorem tape_read {p q : Good m n} {z : Site m n}
    (hs : safe A z) (h : (chain m n).Agree A (code m n p) (code m n q)) (e : Fin n) :
    onTape p.1.val e z = onTape q.1.val e z := by
  by_cases hu : ∃ i, place e i = z
  · obtain ⟨i,hi⟩ := hu
    have he (j) : read (p.1.val e) j = read (q.1.val e) j := by
      have ht := (physical_iff (encode (logical p)) (encode (logical q)) (place e j)).mp
        (h _ (hs.2 _ _ hi j))
      exact ((atCell_iff _ _ _).mp ht).2 _ _ rfl
    have ht : p.1.val e = q.1.val e := showTape_inj (Prod.ext
      (funext fun j => congrArg Prod.fst (he j)) (funext fun j => congrArg Prod.snd (he j)))
    rw [onTape,onTape,ht]
  rw [onTape,onTape,atBond_away e _ (not_exists.mp hu),atBond_away e _ (not_exists.mp hu)]

theorem safe_wiring {p q : Good m n} {z : Site m n}
    (hs : safe A z) (h : (chain m n).Agree A (code m n p) (code m n q)) :
    wiring p.1.val z = wiring q.1.val z ∧ coord m n (wiring p.1.val z) ∈ A := by
  have he := tape_read hs h
  have hp := (legal_iff _).mp p.1.property
  have hq := (legal_iff _).mp q.1.property
  by_cases hu : ∃ e, onTape p.1.val e z ≠ z
  · obtain ⟨e,hm⟩ := hu
    obtain ⟨i,hi,_⟩ := moved hm
    rw [wiring_value hp e hm,wiring_value hq e (by rw [← he];exact hm),he]
    refine ⟨rfl,?_⟩
    rw [← hi,onTape,atBond_place]
    exact hs.2 _ _ hi _
  push Not at hu
  have hv (e) : onTape q.1.val e z = z := (he e).symm.trans (hu e)
  rw [wiring,wiring,dif_pos hp,dif_pos hq,wiring_fixed _ _ (fun i _ => hu i),
    wiring_fixed _ _ (fun i _ => hv i)]
  exact ⟨rfl,hs.1⟩

omit [NeZero m] in
theorem unact (p : Good m n) (z : Site m n) :
    (encode (logical p)).1 (wiring p.1.val z).1 (wiring p.1.val z).2 = p.2 z.1 z.2 := by
  change p.2 ((wiring p.1.val).symm (wiring p.1.val z)).1
    ((wiring p.1.val).symm (wiring p.1.val z)).2 = _
  rw [symm_apply_apply]

theorem safe_read {p q : Good m n} {z : Site m n} (hs : safe A z)
    (h : (chain m n).Agree A (code m n p) (code m n q)) : p.2 z.1 z.2 = q.2 z.1 z.2 := by
  obtain ⟨he,hz⟩ := safe_wiring hs h
  have ht := (physical_iff (encode (logical p)) (encode (logical q)) _).mp (h _ hz)
  have hh := ((atCell_iff _ _ _).mp ht).1
  rw [unact,he,unact] at hh
  exact hh

end JointAreaLaws.Lower.Tape
