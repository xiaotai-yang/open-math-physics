import JointAreaLaws.Code.CountPrefix
import JointAreaLaws.Code.Traverse

/-! Input-length accounting for parsing passes. A transition can consume at most one bit from a given stack. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I A B : Type} [Format A] [Format B] {r n : I → ℕ}
    {X Y W Z : I → Word} {f : I → A} {g : I → B}

theorem Script.Trace.consumed {P : Script} {i j : Option P.State} {x y : Store} {n : ℕ}
    (h : P.Trace i x n j y) (k : Fin 4) : (x k).length ≤ (y k).length + n := by
  induction h with
  | nil => simp
  | @step a x n j y _ ih =>
    have ht (A : Bits.Action) : (x k).length ≤ (A.apply (x k)).length+1 := by
      cases A <;> simp [Bits.Action.apply] <;> omega
    unfold update at ih
    have h' := ht ((P.step a (top x)).2 k)
    omega

theorem Pass.consumed (h : Pass r n X Y) (hy : Room r n Y) : Room r n X := by
  obtain ⟨P,t,ht,hp⟩ := h
  refine (Linear.add hy ht).mono ?_
  intro i
  obtain ⟨s,hs,he⟩ := hp i [] [] [] []
  have hu := Trace.consumed he 0
  change (X i++[]).length ≤ (Y i++[]).length+s at hu
  simpa using hu.trans (Nat.add_le_add_left hs _)

theorem Pass.concat (h : Pass r n X (fun i => bits (f i))) (g : Pass r n W Z)
    (hf : Room r n (fun i => bits (f i))) :
    Pass r n (fun i => X i++W i) (fun i => bits (f i) ++ Z i) :=
  (h.suffix W).trans (g.under (scanner f) hf)

theorem Executes.concat (h : Executes r X (fun i => bits (f i))) (g : Executes r W Z)
    (hf : Size r f) :
    Executes r (fun i => X i++W i) (fun i => bits (f i) ++ Z i) :=
  (h.suffix W).trans (g.under (scanner f) hf)

theorem Pass.congr (h : Pass r n X Y) (hx : ∀ i, X i = W i) (hy : ∀ i,Y i = Z i) :
    Pass r n W Z := by rw [← funext hx,← funext hy];exact h

theorem Executes.congr (h : Executes r X Y) (hx : ∀ i, X i = W i) (hy : ∀ i,Y i = Z i) :
    Executes r W Z := by rw [← funext hx,← funext hy];exact h

theorem Linear.sized {q : I → ℕ} (h : Linear r n q) (hn : Size r n) :
    Size r q := by
  obtain ⟨k,hk⟩ := h
  exact ((hn.add (Size.const _ 1)).mul
    (Small.encoded (Small.pow ((Small.bound r).add_right 2) k))).below hk



end JointAreaLaws.Code
