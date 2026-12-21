import JointAreaLaws.Fold.Close
import JointAreaLaws.Code.TraverseFin

/-! Traversing in reverse order. Each item receives the complete product of the interval strictly to its right. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {A : Type} {m : ℕ}

theorem rev_list (x : Fin m → A) : (List.ofFn x).reverse = List.ofFn (fun j => x j.rev) := by
  apply List.ext_getElem
  · simp
  intro i h g
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1;apply Fin.ext;simp [Fin.val_rev];omega

theorem prefix_step (x : Fin m → A) (j : Fin m) :
    (List.ofFn x).take (j.val+1) = (List.ofFn x).take j.val ++ [x j] := by
  rw [List.take_succ_eq_append_getElem (by simp),List.getElem_ofFn]

theorem suffix_step (x : Fin m → A) (j : Fin m) :
    (List.ofFn x).drop j.val = x j :: (List.ofFn x).drop (j.val+1) := by
  rw [List.drop_eq_getElem_cons (by simp),List.getElem_ofFn]

theorem pivot (x : Fin m → A) (j : Fin m) :
    (List.ofFn x).take j.val ++ x j :: (List.ofFn x).drop (j.val+1) = List.ofFn x := by
  rw [← suffix_step,List.take_append_drop]

variable {I H : Type} [Format A] {X J : I → Type} [∀ i,Fintype (J i)]
    {C : Context I} {D : Context H} {f : H → I}
    {a : ∀ i,X i → A} {e : ∀ i,Code.Order (J i)} {p r n : I → ℕ}
    {W : ∀ i,X i → X i → Block (J i)}
variable [∀ i,Nonempty (J i)] {T : Tape I} {x : ∀ i,Fin (n i) → X i}

def inputs (a : ∀ i,X i → A) (x : ∀ i,Fin (n i) → X i) (i : I) (j : Fin (n i)) :=
  a i (x i j)

def cache (a : ∀ i,X i → A) (e : ∀ i,Code.Order (J i)) (p : I → ℕ)
    (W : ∀ i,X i → X i → Block (J i)) (x : ∀ i,Fin (n i) → X i) (i : I) (j : Fin (n i)) :=
  (a i (x i j),store a e i (backward (W i) (p i) ((List.ofFn (x i)).drop (j.val+1))))

theorem Short.inputs (h : Short r a) (x : ∀ i,Fin (n i) → X i) :
    Items r fun i => List.ofFn (Fold.inputs a x i) := by
  apply Items.ofFn
  exact h.size (fun j : Tick n => j.1) fun j => x j.1 j.2

theorem Caps.cache (h : Caps r a p W) (hn : Size r n) (x : ∀ i,Fin (n i) → X i)
    (e : ∀ i,Code.Order (J i)) : Items r (fun i => List.ofFn (Fold.cache a e p W x i)) := by
  apply Items.ofFn
  refine (h.short.size (fun j : Tick n => j.1) (fun j => x j.1 j.2)).prod ?_
  exact (h.reindex Sigma.fst).summary (fun j => e j.1) (hn.reindex Sigma.fst)
    (l := fun j => (List.ofFn (x j.1)).drop (j.2.val+1))
    (fun _ => backward_correct _ _ _) (fun _ => by simp)

theorem Routine.cache_reverse (h : Routine C a e p W) (ht : Supply C T) (hc : Caps C.r a p W)
    (hn : Size C.r n) (hx : Reads T fun i => List.ofFn (inputs a x i)) :
    Reads T fun i => List.ofFn (cache a e p W x i) := by
  let U := fun i (j : Fin (n i)) => inputs a x i j.rev
  let Y := fun i (j : Fin (n i)) => cache a e p W x i j.rev
  let S i k := store a e i (backward (W i) (p i) ((List.ofFn (x i)).drop (n i-k)))
  have hi := hc.short.inputs x
  have hu : Reads T (fun i => List.ofFn (U i)) :=
    (hx.reverse (by rw [← ht.size];exact hi)).congr fun _ => rev_list _
  have hs : Sized C.r n S :=
    (hc.reindex owner).summary (fun j => e (owner j)) (hn.reindex owner)
      (l := fun j => (List.ofFn (x (owner j))).drop (n (owner j)-turn j))
      (fun _ => backward_correct _ _ _) (fun _ => by simp)
  have hv : Reads T fun i => (List.ofFn (Y i), S i (n i)) := by
    apply ht.traverse U Y S hu (hc.short.inputs (fun i j => x i j.rev))
      ((Reads.const T (none : Packet A)).congr (fun i => by simp [S,store,backward,List.drop_eq_nil_of_le (by simp : (List.ofFn (x i)).length ≤ n i)])) hs
    intro H D f k he hS hX
    let z j := x (f j) (k j).rev
    have ha := (h.lift he).join
      (s := fun j => single (J (f j)) (z j))
      (t := fun j => backward (W (f j)) (p (f j)) ((List.ofFn (x (f j))).drop (n (f j)-(k j).val)))
      (single_store (a := fun j => a (f j)) (x := z) hX _) hS
    apply ((hX.pair hS).pair ha).congr
    intro j
    have hr : n (f j)-(k j).val = (k j).rev.val+1 := by
      rw [Fin.val_rev];have := (k j).isLt;omega
    simp only [U,Y,S,cache,inputs,hr,show n (f j)-((k j).val+1) = (k j).rev.val from rfl,
      suffix_step _ (k j).rev,z]
    rfl
  have hc' : Items T.r (fun i => List.ofFn (Y i)) := by
    rw [← ht.size]
    exact (hc.cache hn x e).of_mem fun i z hz => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      exact List.mem_ofFn.mpr ⟨j.rev,rfl⟩
  exact (hv.fst.reverse hc').congr fun i => by rw [rev_list];simp [Y]


end JointAreaLaws.Fold
