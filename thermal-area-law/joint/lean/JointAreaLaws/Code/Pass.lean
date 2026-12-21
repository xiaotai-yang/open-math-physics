import JointAreaLaws.Code.Spill

/-! Combining linear passes. Copying and moving an entire sequence is charged by its total bit length. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I J A B : Type} [Format A] [Format B]
    {r n t : I → ℕ} {X Y Z U : I → Word}

theorem Writes.after (h : Writes r X Y U) (g : Executes r Y Z) : Writes r X Z U := by
  obtain ⟨P,t,ht,hp⟩ := h
  obtain ⟨Q,s,hs,hq⟩ := g
  exact ⟨P ;;ₛ Q,_,ht.add hs,fun i a b c d => (hp i a b c d).seq (hq i a _ _ _)⟩

theorem Streams.before (h : Streams r n Y Z U) (g : Executes r X Y) : Streams r n X Z U := by
  obtain ⟨P,t,ht,hp⟩ := h
  obtain ⟨Q,s,hs,hq⟩ := g
  exact ⟨Q ;;ₛ P,_,(Linear.small hs).add ht,fun i a b c d => (hq i a b c d).seq (hp i a _ _ _)⟩

theorem Streams.after (h : Streams r n X Y U) (g : Executes r Y Z) : Streams r n X Z U := by
  obtain ⟨P,t,ht,hp⟩ := h
  obtain ⟨Q,s,hs,hq⟩ := g
  exact ⟨P ;;ₛ Q,_,ht.add (Linear.small hs),fun i a b c d => (hp i a b c d).seq (hq i a _ _ _)⟩

theorem Linear.reindex (h : Linear r n t) (f : J → I) :
    Linear (fun j => r (f j)) (fun j => n (f j)) (fun j => t (f j)) :=
  let ⟨k,hk⟩ := h;⟨k,fun _ => hk _⟩

theorem Linear.add_right (h : Linear r n t) (k : ℕ) :
    Linear r n (fun i => t i+k) := h.add (.small (.const _ _))
theorem Linear.scale (h : Linear r n t) (k : ℕ) :
    Linear r n (fun i => k*t i) := (h.times (.const _ k)).mono fun _ => (Nat.mul_comm ..).le
theorem Linear.bound (r n : I → ℕ) : Linear r n n := ⟨0,fun i => by simp⟩

def Room (r n : I → ℕ) (X : I → Word) := Linear r n fun i => (X i).length

theorem Room.append (h : Room r n X) (g : Room r n Y) :
    Room r n fun i => X i ++ Y i :=
  Linear.mono (Linear.add h g) fun _ => List.length_append.le

theorem Room.reindex (h : Room r n X) (f : J → I) :
    Room (fun j => r (f j)) (fun j => n (f j)) (fun j => X (f j)) := Linear.reindex h f

theorem Fits.room (h : Fits r X) (n : I → ℕ) : Room r n X := Linear.small h

namespace Pass

theorem refl (r n : I → ℕ) (X : I → Word) : Pass r n X X := (Executes.refl _ _).weaken _
theorem reindex (h : Pass r n X Y) (f : J → I) :
    Pass (fun j => r (f j)) (fun j => n (f j)) (fun j => X (f j)) (fun j => Y (f j)) := by
  obtain ⟨P,_,hp,h⟩ := h
  exact ⟨P,_,hp.reindex f,fun _ => h _⟩

theorem room (h : Pass r n X Y) (hx : Room r n X) : Room r n Y := by
  obtain ⟨P,_,hp,h⟩ := h
  exact Linear.mono (Linear.add hx hp) fun i => prefix_size (h i)

theorem suffix (h : Pass r n X Y) (Z : I → Word) :
    Pass r n (fun i => X i++Z i) (fun i => Y i++Z i) := by
  obtain ⟨P,_,hp,h⟩ := h
  exact ⟨P,_,hp,fun i => (h i).suffix _⟩

theorem erase (h : Scannable X) (hx : Room r n X) : Pass r n X (fun _ => []) := by
  obtain ⟨P,k,hp⟩ := h false false
  exact ⟨P,_,((Linear.add_right hx 1).scale k),fun i => (hp i).erase⟩

theorem dup (h : Scannable X) (hx : Room r n X) : Pass r n X (fun i => X i ++ X i) := by
  obtain ⟨P,k,hp⟩ := h true true
  exact ⟨_,_,((((Linear.add_right hx 1).scale k).add (Linear.scale hx 6)).add_right 5),
    fun i => (hp i).duplicate⟩

theorem under (h : Pass r n X Y) (g : Scannable Z) (hz : Room r n Z) :
    Pass r n (fun i => Z i++X i) (fun i => Z i++Y i) := by
  obtain ⟨Q,_,hq,h⟩ := h
  obtain ⟨P,k,hp⟩ := g true false
  exact ⟨_,_,(((((Linear.add_right hz 1).scale k).add hq).add (Linear.scale hz 3)).add_right 3),
    fun i => (hp i).under (h i)⟩

theorem pair (h : Pass r n X Y) (g : Pass r n X Z) (sx : Scannable X) (hx : Room r n X)
    (sy : Scannable Y) : Pass r n X (fun i => Y i ++ Z i) :=
  (dup sx hx).trans ((h.suffix X).trans (g.under sy (h.room hx)))

theorem swap (h : Scannable X) (g : Scannable Y) (hx : Room r n X) (hy : Room r n Y) :
    Pass r n (fun i => X i ++ Y i) (fun i => Y i ++ X i) := by
  obtain ⟨P,k,hp⟩ := h true false
  obtain ⟨Q,l,hq⟩ := g false true
  exact ⟨_,_,((((((Linear.add_right hx 1).scale k).add ((Linear.add_right hy 1).scale l)).add
    (Linear.scale hx 3)).add (Linear.scale hy 3)).add_right 5),fun i => (hp i).exchange (hq i)⟩

theorem loop (hn : Small r t) (S : I → ℕ → Word)
    (h : Pass (fun j : Time t => r (owner j)) (fun j => n (owner j))
      (fun j => S (owner j) (turn j))
      (fun j => token (turn j) (t (owner j)) :: S (owner j) (next (turn j) (t (owner j))))) :
    Pass r n (fun i => S i 0) (fun i => S i (t i)) := by
  obtain ⟨P,_,⟨k,hk⟩,hp⟩ := h
  let q i := (n i+1)*(r i+2)^k
  have ht : Linear r n q := ⟨k,fun _ => le_rfl⟩
  refine ⟨cycle P,_,(((ht.add_right 2).times (hn.add_right 1)).add_right 3),fun i => ?_⟩
  rw [Nat.mul_comm]
  exact cycle_run P (S i) (t i) (q i) fun j hj => (hp ⟨(i,j),hj⟩).mono (hk _)

end Pass

structure Tape (I : Type) where
  r : I → ℕ
  n : I → ℕ
  data : I → Word
  scan : Scannable data
  room : Room r n data

variable {C : Tape I} {x : I → A} {y : I → B}

def Tape.pull (C : Tape I) (f : J → I) : Tape J :=
  ⟨_,_,_,C.scan.reindex f,C.room.reindex f⟩

def Reads (C : Tape I) (x : I → A) := Pass C.r C.n C.data fun i => bits (x i)
def Capacity (C : Tape I) (x : I → A) := Room C.r C.n fun i => bits (x i)

theorem Reads.capacity (h : Reads C x) : Capacity C x := Pass.room h C.room

theorem Reads.pull (h : Reads C x) (f : J → I) : Reads (C.pull f) (fun j => x (f j)) :=
  Pass.reindex h f
theorem Reads.pair (h : Reads C x) (g : Reads C y) : Reads C (fun i => (x i,y i)) :=
  Pass.pair h g C.scan C.room (scanner x)
theorem Reads.const (C : Tape I) (a : A) : Reads C (fun _ => a) :=
  (Pass.erase C.scan C.room).trans ((Executes.const C.r _).weaken _)
theorem Reads.congr {z : I → A} (h : Reads C x) (e : ∀ i,x i = z i) : Reads C z := by
  rwa [← funext e]
theorem Reads.recode (h : Reads C x) (he : ∀ i,bits (x i) = bits (y i)) : Reads C y := by
  unfold Reads;rw [← funext he];exact h
theorem Reads.apply (h : Reads C x)
    (g : Pass C.r C.n (fun i => bits (x i)) (fun i => bits (y i))) : Reads C y :=
  Pass.trans h g

theorem Reads.localize (h : Reads C x) (hs : Size C.r x)
    (g : ∀ (J : Type) (D : Context J) (f : J → I),
      Small D.r (fun j => C.r (f j)) → Calc D (fun j => x (f j)) → Calc D (fun j => y (f j))) :
    Reads C y :=
  h.apply (Executes.weaken (g _ (Context.encoded C.r x hs) id (Small.bound _) (Calc.input hs)) _)


end JointAreaLaws.Code
