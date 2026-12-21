import JointAreaLaws.Lower.Windows

/-! The intersection of the local pattern tests is exactly the legal
span. This includes all endpoint constraints and tests for collisions. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Equiv Finset Letter
variable {m n : ℕ} [NeZero m]

abbrev Good (m n : ℕ) := ↥(legal m n) × Data m n

def logical (p : Good m n) : Logical m n := (p.2,p.1.val)

omit [NeZero m] in
theorem logical_legal (p : Good m n) : Legal (logical p).2 := (legal_iff _).mp p.1.property

omit [NeZero m] in
theorem logical_inj : Function.Injective (@logical m n) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)

def code (m n : ℕ) [NeZero m] : Good m n ↪ (chain m n).Config where
  toFun p := physical m n (encode (logical p))
  inj' := (physical m n).injective.comp (encode_inj.comp logical_inj)

theorem accepts {u : Raw m n}
    (h : ∀ z : Site m n, ∃ p : Good m n, Same z u (encode (logical p))) :
    ∃ p : Good m n, encode (logical p) = u := by
  have hs (e : Fin n) (i : Fin (2*m)) :
      ∃ p : Good m n, ∀ j, near i j → (u.2 e).1 j = glyph ((logical p).2 e) j := by
    obtain ⟨p,hp⟩ := h (place e i)
    exact ⟨p,fun j hj => congrArg Prod.fst (sameSlot hp e j ((window_place _ _ _).mpr hj))⟩
  have hw (e : Fin n) : wordOK (u.2 e).1 := by
    refine ⟨fun i hi => ?_,fun i hi => ?_,fun i j hij => ?_⟩
    · obtain ⟨p,hp⟩ := hs e i
      rw [hp i (nearby _)]
      exact (picture_OK _ _).1 i hi
    · obtain ⟨p,hp⟩ := hs e i
      rw [hp i (nearby _)] at hi
      exact (picture_OK _ _).2.1 i hi
    · obtain ⟨p,hp⟩ := hs e i
      rw [hp i (nearby _),hp j (by unfold near; omega)]
      exact (picture_OK _ _).2.2 i j hij
  choose q hq using fun e => word_decode (hw e) (u.2 e).2
  let x : World m n := fun e => (q e,(u.2 e).2)
  have he : board x = u.2 := funext fun e => Prod.ext (hq e) rfl
  have hx : Legal x := by
    intro a b hab
    obtain ⟨p,hp⟩ := h (place a (seam m))
    have aux (e : Fin n) (i) (hi : place e i = place a (seam m)) :
        glyph (x e) i = glyph ((logical p).2 e) i := by
      change (board x e).1 i = _
      rw [he]
      exact congrArg Prod.fst (sameSlot hp _ _ (by rw [hi];exact window_here _))
    rw [left_test,right_test,aux a _ rfl,aux b _ (overlap _ _ hab).symm,← left_test,← right_test]
    exact logical_legal p _ _ hab
  refine ⟨(⟨x,(legal_iff _).mpr hx⟩,(actData (wiring x)).symm u.1),?_⟩
  exact Prod.ext ((actData (wiring x)).apply_symm_apply u.1) he

theorem local_code (v : (chain m n).Config)
    (h : ∀ z : Site m n, ∃ p, (chain m n).Agree (window z) v (code m n p)) :
    v ∈ Set.range (code m n) := by
  obtain ⟨u,rfl⟩ := (physical m n).surjective v
  obtain ⟨p,hp⟩ := accepts (u := u) h
  exact ⟨p,congrArg (physical m n) hp⟩

namespace Cmd

def next (e : Fin n) (g : Cmd m) (p : Good m n) : Good m n :=
  (⟨(move e g (logical p)).2,(legal_iff _).mpr (legal_move _ _ _ (logical_legal p))⟩,
    (move e g (logical p)).1)

theorem next_eq (e : Fin n) (g : Cmd m) (p : Good m n) :
    logical (next e g p) = move e g (logical p) := rfl

theorem next_twice (e : Fin n) (g : Cmd m) : Function.Involutive (next e g) :=
  fun p => logical_inj (involutive e g (logical p))

end Cmd
end JointAreaLaws.Lower.Tape
