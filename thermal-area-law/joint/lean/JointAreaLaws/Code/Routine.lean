import JointAreaLaws.Code.Cost

/-! Uniform prefix transformations in polynomial time and in nearly linear time. The latter class keeps the traversal count explicit. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I J : Type} {r n t : I → ℕ} {X Y Z : I → Word}

def Executes (r : I → ℕ) (X Y : I → Word) :=
  ∃ (P : Script) (t : I → ℕ),Small r t ∧ ∀ i, Prefix P (X i) (Y i) (t i)

def Pass (r n : I → ℕ) (X Y : I → Word) :=
  ∃ (P : Script) (t : I → ℕ),Linear r n t ∧ ∀ i, Prefix P (X i) (Y i) (t i)

def Fits (r : I → ℕ) (X : I → Word) := Small r fun i => (X i).length

theorem Fits.reindex (h : Fits r X) (f : J → I) : Fits (fun j => r (f j)) (fun j => X (f j)) :=
  Small.reindex h f

theorem Fits.append (h : Fits r X) (g : Fits r Y) : Fits r fun i => X i ++ Y i :=
  Small.mono (Small.add h g) fun _ => List.length_append.le

theorem fits_const (r : I → ℕ) (w : Word) : Fits r (fun _ => w) := Small.const _ _

theorem Script.Trace.length {P : Script} {i j : Option P.State} {x y : Store} {n : ℕ}
    (h : P.Trace i x n j y) (k : Fin 4) : (y k).length ≤ (x k).length + n := by
  induction h with
  | nil => simp
  | @step a x n j y _ ih =>
    have ht (A : Bits.Action) : (A.apply (x k)).length ≤ (x k).length+1 := by
      cases A <;> simp [Bits.Action.apply];omega
    unfold update at ih
    have h' := ht ((P.step a (top x)).2 k)
    omega

theorem prefix_size {P : Script} {a b : Word} {n : ℕ} (h : Prefix P a b n) :
    b.length ≤ a.length+n := by
  obtain ⟨t,ht,he⟩ := h [] [] [] []
  have hu := Trace.length he 0
  change (b++[]).length ≤ (a++[]).length+t at hu
  simpa using hu.trans (Nat.add_le_add_left ht _)

namespace Executes

theorem refl (r : I → ℕ) (X : I → Word) : Executes r X X :=
  ⟨nil,_,Small.const _ 1,fun _ => Prefix.identity _⟩

theorem const (r : I → ℕ) (u : Word) : Executes r (fun _ => []) (fun _ => u) :=
  ⟨print u,_,Small.const _ _,fun _ => print_correct _⟩

theorem trans (h : Executes r X Y) (g : Executes r Y Z) : Executes r X Z := by
  obtain ⟨P,_,hp,h⟩ := h;obtain ⟨Q,_,hq,g⟩ := g
  exact ⟨P ;;ₛ Q,_,hp.add hq,fun i => (h i).seq (g i)⟩

theorem reindex (h : Executes r X Y) (f : J → I) :
    Executes (fun j => r (f j)) (fun j => X (f j)) (fun j => Y (f j)) := by
  obtain ⟨P,_,hp,h⟩ := h
  exact ⟨P,_,hp.reindex f,fun _ => h _⟩

theorem change_size (h : Executes r X Y) (g : Small n r) : Executes n X Y := by
  obtain ⟨P,_,hp,h⟩ := h
  exact ⟨P,_,g.trans hp,h⟩

theorem weaken (h : Executes r X Y) (n : I → ℕ) : Pass r n X Y := by
  obtain ⟨P,_,hp,h⟩ := h
  exact ⟨P,_,Linear.small hp,h⟩

theorem fits (h : Executes r X Y) (hx : Fits r X) : Fits r Y := by
  obtain ⟨P,_,hp,h⟩ := h
  exact Small.mono (Small.add hx hp) fun i => prefix_size (h i)

theorem suffix (h : Executes r X Y) (Z : I → Word) :
    Executes r (fun i => X i++Z i) (fun i => Y i++Z i) := by
  obtain ⟨P,_,hp,h⟩ := h
  exact ⟨P,_,hp,fun i => (h i).suffix _⟩

theorem erase (h : Scannable X) (hx : Fits r X) : Executes r X (fun _ => []) := by
  obtain ⟨P,k,hp⟩ := h false false
  exact ⟨P,_,((Small.add_right hx 1).scale k),fun i => (hp i).erase⟩

theorem dup (h : Scannable X) (hx : Fits r X) : Executes r X (fun i => X i ++ X i) := by
  obtain ⟨P,k,hp⟩ := h true true
  exact ⟨_,_,((((Small.add_right hx 1).scale k).add (Small.scale hx 6)).add_right 5),
    fun i => (hp i).duplicate⟩

theorem under (h : Executes r X Y) (g : Scannable Z) (hz : Fits r Z) :
    Executes r (fun i => Z i++X i) (fun i => Z i++Y i) := by
  obtain ⟨Q,_,hq,h⟩ := h
  obtain ⟨P,k,hp⟩ := g true false
  exact ⟨_,_,(((((Small.add_right hz 1).scale k).add hq).add (Small.scale hz 3)).add_right 3),
    fun i => (hp i).under (h i)⟩

theorem pair (h : Executes r X Y) (g : Executes r X Z) (sx : Scannable X) (hx : Fits r X)
    (sy : Scannable Y) : Executes r X (fun i => Y i ++ Z i) :=
  (dup sx hx).trans ((h.suffix X).trans (g.under sy (h.fits hx)))

theorem swap (h : Scannable X) (g : Scannable Y) (hx : Fits r X) (hy : Fits r Y) :
    Executes r (fun i => X i ++ Y i) (fun i => Y i ++ X i) := by
  obtain ⟨P,k,hp⟩ := h true false
  obtain ⟨Q,l,hq⟩ := g false true
  exact ⟨_,_,((((((Small.add_right hx 1).scale k).add ((Small.add_right hy 1).scale l)).add
    (Small.scale hx 3)).add (Small.scale hy 3)).add_right 5),fun i => (hp i).exchange (hq i)⟩

end Executes

namespace Pass

theorem trans (h : Pass r n X Y) (g : Pass r n Y Z) : Pass r n X Z := by
  obtain ⟨P,_,hp,h⟩ := h;obtain ⟨Q,_,hq,g⟩ := g
  exact ⟨P ;;ₛ Q,_,hp.add hq,fun i => (h i).seq (g i)⟩

theorem machine (h : Pass r n X Y) (hx : Linear r n (fun i => (X i).length)) :
    ∃ (M : Machine) (k : ℕ),∀ i,∃ t,M.Runs (X i) (Y i) t ∧ t ≤ (n i+1)*(r i+2)^k := by
  obtain ⟨P,t,hp,h⟩ := h
  have hy : Linear r n (fun i => (Y i).length) := (hx.add hp).mono fun i => prefix_size (h i)
  obtain ⟨k,hk⟩ := hp.add ((hy.times (Small.const _ 4)).add (Linear.small (Small.const _ 2)))
  refine ⟨P.output,k,fun i => ?_⟩
  obtain ⟨v,hv,he⟩ := (h i).machine
  exact ⟨v,hv,he.trans (by rw [Nat.mul_comm 4];exact hk i)⟩

end Pass


end JointAreaLaws.Code
