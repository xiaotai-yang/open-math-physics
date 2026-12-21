import JointAreaLaws.Code.Raw

/-! Sequential emission into an auxiliary stack. Each iteration spends polynomial time in the local budget and can preserve an arbitrarily long unread suffix. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I : Type} {P Q : Script} {m n : ℕ} {x y z u v : Word}
    {r c a : I → ℕ}

def Spill (P : Script) (x y u : Word) (m : ℕ) :=
  ∀ a b c d,Steps P (state (x++a) b c d) (state (y++a) (saved true u b) c d) m

theorem Spill.mono (h : Spill P x y u m) (hm : m ≤ n) : Spill P x y u n :=
  fun _ _ _ _ => (h _ _ _ _).mono hm

theorem Spill.suffix (h : Spill P x y u m) (z : Word) : Spill P (x++z) (y++z) u m := by
  intro a b c d
  rw [List.append_assoc,List.append_assoc]
  exact h _ _ _ _

theorem Spill.seq (h : Spill P x y u m) (g : Spill Q y z v n) :
    Spill (P ;;ₛ Q) x z (u++v) (m+n) := by
  intro a b c d
  rw [saved_append]
  exact (h a b c d).seq (g a _ _ _)

theorem Prefix.send (h : Prefix P x (bits u ++ y) m) :
    Spill (P ;;ₛ Code.send) x y u (m+(4*u.length+2)) := by
  intro a b c d
  have he := h a b c d
  rw [List.append_assoc] at he
  exact he.seq (send_steps u (y++a) b c d)

def collect (P : Script) := mark true false ;;ₛ P ;;ₛ loadB

theorem Spill.collect (h : Spill P x y u m) :
    Prefix (Code.collect P) x (u++y) (m+3*u.length+3) := by
  intro a b c d
  rw [List.append_assoc]
  have ht : Steps (mark true false) (state (x++a) b c d)
      (state (x++a) (false::b) c d) 1 := instruction _ _ _ _ _
  exact (ht.seq ((h a _ c d).seq (loadB_steps u (y++a) b c d))).mono (by omega)

/-- The output width may be charged to the running time. -/
theorem Spill.length (h : Spill P x y u m) : u.length ≤ m := by
  obtain ⟨t,ht,he⟩ := h [] [] [] []
  have hu := Trace.length he 1
  change (tag u.reverse ++ []).length ≤ 0+t at hu
  rw [List.append_nil,tag_length,List.length_reverse] at hu
  omega

theorem spill_loop (P : Script) (S U : ℕ → Word) (n m : ℕ)
    (h : ∀ i < n,Spill P (S i) (token (i+1) n :: S (i+1)) (U i) m) :
    Spill (loop peek (pop ;;ₛ P)) (token 0 n :: S 0) (false :: S n)
      ((List.range n).flatMap U) (n*(m+2)+1) := by
  intro a b c d
  have hv (k i : ℕ) (hi : i+k=n) (b : Word) :
      Steps (loop peek (pop ;;ₛ P)) (state (token i n::(S i++a)) b c d)
        (state (false::(S n++a)) (saved true ((List.range' i k).flatMap U) b) c d)
          (k*(m+2)+1) := by
    induction k generalizing i b with
    | zero =>
      rw [Nat.add_zero] at hi;subst i
      simp only [List.range'_zero,List.flatMap_nil,empty_save,Nat.zero_mul,token,lt_self_iff_false,decide_false]
      exact (stop _ (test := peek) rfl).bounded
    | succ k ih =>
      have hj : i < n := by omega
      rw [List.range'_succ,List.flatMap_cons,saved_append,token,decide_eq_true hj]
      have he := (Prefix.drop true (S i++a) b c d).seq (h i hj a b c d)
      exact (he.again (test := peek) rfl (ih (i+1) (by omega) _)).mono
        (by rw [Nat.succ_mul];omega)
  simpa only [List.range_eq_range'] using hv n 0 (by omega) b

def purge (P : Script) := loop peek (pop ;;ₛ P) ;;ₛ pop

theorem purge_steps (P : Script) (S U : ℕ → Word) (n m : ℕ)
    (h : ∀ i < n,Spill P (S i) (token (i+1) n :: S (i+1)) (U i) m) :
    Spill (purge P) (token 0 n :: S 0) (S n) ((List.range n).flatMap U) (n*(m+2)+2) :=
  fun a b c d => (spill_loop P S U n m h a b c d).seq (Prefix.drop false (S n++a) _ _ _)

def Writes (r : I → ℕ) (X Y U : I → Word) :=
  ∃ (P : Script) (t : I → ℕ),Small r t ∧ ∀ i, Spill P (X i) (Y i) (U i) (t i)
def Streams (r a : I → ℕ) (X Y U : I → Word) :=
  ∃ (P : Script) (t : I → ℕ),Linear r a t ∧ ∀ i, Spill P (X i) (Y i) (U i) (t i)

variable {X Y U Z : I → Word}

theorem Writes.of_exec (h : Executes r X (fun i => bits (U i) ++ Y i)) (hx : Fits r X) :
    Writes r X Y U := by
  have hu : Fits r U := Small.mono (h.fits hx) (fun i => by
    simp only [List.length_append,bool_bits,tag_length,List.length_singleton];omega)
  obtain ⟨P,t,ht,hp⟩ := h
  exact ⟨_,_,ht.add ((Small.scale hu 4).add_right 2),fun i => (hp i).send⟩

theorem Writes.suffix (h : Writes r X Y U) (Z : I → Word) :
    Writes r (fun i => X i++Z i) (fun i => Y i++Z i) U := by
  obtain ⟨P,t,ht,hp⟩ := h
  exact ⟨_,_,ht,fun i => (hp i).suffix _⟩

theorem Streams.collect (h : Streams r a X Y U) :
    Pass r a X (fun i => U i ++ Y i) := by
  obtain ⟨P,t,ht,hp⟩ := h
  have hu := ht.mono (a := fun i => (U i).length) fun i => (hp i).length
  refine ⟨Code.collect P,_,(ht.add ((hu.times (Small.const _ 3)).add (Linear.small (Small.const _ 3)))),?_⟩
  intro i
  exact (hp i).collect.mono (by rw [Nat.mul_comm 3,Nat.add_assoc])

abbrev Tick (c : I → ℕ) := (i : I) × Fin (c i)

theorem Streams.loop {S U : I → ℕ → Word} (hc : Linear r a c)
    (h : Writes (fun j : Tick c => r j.1) (fun j => S j.1 j.2)
      (fun j => token (j.2.val+1) (c j.1) :: S j.1 (j.2.val+1)) (fun j => U j.1 j.2)) :
    Streams r a (fun i => token 0 (c i) :: S i 0) (fun i => S i (c i))
      (fun i => (List.range (c i)).flatMap (U i)) := by
  obtain ⟨P,_,⟨k,hk⟩,hp⟩ := h
  have ht : Small r (fun i => (r i+2)^k) := ⟨k,fun _ => le_rfl⟩
  exact ⟨purge P,_,(hc.times (ht.add_right 2)).add (Linear.small (Small.const _ 2)),
    fun i => purge_steps P (S i) (U i) (c i) _ fun j hj =>
      (hp ⟨i,j,hj⟩).mono (hk _)⟩


end JointAreaLaws.Code
