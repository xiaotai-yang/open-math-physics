import JointAreaLaws.Divide.Tree

/-! Uniform time and space estimates for the finite recursion controller. The same leaf and merge scripts are used at every site and every depth. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {X : I → Type} {N : I → ℕ} {r : I → ℕ}
    {z : I → Word} {f : ∀ i,X i → Word} {Y : Out N X}

structure Node (N : I → ℕ) (X : I → Type) where
  i : I
  k : ℕ
  le : k ≤ N i
  x : Path (X i) k

def value (Y : Out N X) (j : Node N X) := Y j.i j.k j.le j.x

abbrev Floor (N : I → ℕ) := Σ i,Fin (N i)
def callIn (N : I → ℕ) (z : I → Word) (j : Floor N) := head z j.1 (j.2.val+1)
def callOut (N : I → ℕ) (z : I → Word) (j : Floor N) := head z j.1 j.2 ++ head z j.1 j.2
abbrev Depth (N : I → ℕ) := Code.Time N
def hdr (N : I → ℕ) (z : I → Word) (j : Depth N) := head z (Code.owner j) (turn j)

theorem per_item {t n : J → ℕ} {u : J → I}
    (h : Linear (fun j => r (u j)) n t) (hn : ∀ j,0 < n j) :
    ∃ b : I → ℕ,Small r b ∧ ∀ j,t j ≤ n j*b (u j) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨_,(((Small.bound r).add_right 2).pow k).scale 2,fun j => ?_⟩
  exact (hk j).trans (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by have := hn j;omega))

theorem of_programs
    (hleaf : Executes (fun j : Sigma X => r j.1) (leaves z f) (leafy Y))
    (hfork : Executes (fun j : Floor N => r j.1) (callIn N z) (callOut N z))
    (hmerge : Pass (fun j : Pair N X => r j.i) (fun j => ticks (j.k+1)) (stepInput Y) (stepOutput Y))
    (hscan : Scannable (hdr N z)) (hhead : Fits (fun j : Depth N => r (owner j)) (hdr N z))
    (hread : Scannable (value Y))
    (hspace : Room (fun j : Node N X => r j.i) (fun j => ticks j.k) (value Y)) :
    ∃ (P : Program) (b : I → ℕ),Small r b ∧ System P z f Y b := by
  obtain ⟨A,m,⟨a,ha⟩,hA⟩ := hleaf
  obtain ⟨B,n,⟨b,hb⟩,hB⟩ := hfork
  obtain ⟨E,t,ht,hE⟩ := hmerge
  obtain ⟨C,c,hC⟩ := hscan false true
  obtain ⟨D,d,hD⟩ := hread true false
  obtain ⟨e,he⟩ := Small.add hhead ((Small.add_right hhead 1).scale c)
  obtain ⟨s,hs,he'⟩ := per_item (r := r) (u := Node.i)
    (Linear.add hspace ((Linear.add_right hspace 1).scale d)) (fun _ => ticks_pos _)
  obtain ⟨w,hw,hm⟩ := per_item (r := r) (u := Pair.i) ht (fun _ => ticks_pos _)
  let R i := r i+2
  let F i := R i^a + R i^b + R i^e + s i + w i
  have hh : Small r R := (Small.bound _).add_right 2
  have hF : Small r F := ((((hh.pow a).add (hh.pow b)).add (hh.pow e)).add hs).add hw
  have hh' (i k) (hk : k ≤ N i) : (head z i k).length + c*((head z i k).length+1) ≤ F i :=
    (he ⟨(i,k),hk⟩).trans (by change R i^e ≤ F i;unfold F;omega)
  have hy (j : Node N X) :
      (value Y j).length+d*((value Y j).length+1) ≤ ticks j.k*F j.i :=
    (he' j).trans (Nat.mul_le_mul_left _ (by unfold F;omega))
  refine ⟨⟨A,B,C,D,E⟩,F,hF,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j;exact (hA j).mono ((ha j).trans (by change R j.1^a ≤ F j.1;unfold F;omega))
  · intro i k hk;let j : Floor N := ⟨i,k,hk⟩
    exact (hB j).mono ((hb j).trans (by change R i^b ≤ F i;unfold F;omega))
  · intro i k hk;exact (hC ⟨(i,k),hk⟩).mono ((Nat.le_add_left _ _).trans (hh' i k hk))
  · intro i k hk;exact (Nat.le_add_right _ _).trans (hh' i k hk)
  · intro i k hk x;let j : Node N X := ⟨i,k,hk,x⟩
    exact (hD j).mono ((Nat.le_add_left _ _).trans (hy j))
  · intro i k hk x;exact (Nat.le_add_right _ _).trans (hy ⟨i,k,hk,x⟩)
  intro j;exact (hE j).mono ((hm j).trans (Nat.mul_le_mul_left _ (by unfold F;omega)))


end JointAreaLaws.Divide
