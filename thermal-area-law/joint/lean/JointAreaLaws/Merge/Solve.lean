import JointAreaLaws.Merge.Encoding

/-! A verified algorithm for the entire sequence of calibration sweeps, from the singleton leaves to the root. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Rates Engine Walk Code Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X Y : I → Type} {C : Context I} {L : ℕ} {S : Board C L A X B}
    {i : I} {m n : ℕ} {W : S.Requests}
open Kernel
namespace Route
variable (D : Route S Y) {N : I → ℕ}

abbrev Encoded (B : Type) := List ((B × List ℤ) × Bool)
def result (h : S.Reader W) (hn : ∀ i,fits S i (N i)) :
    Divide.Result N Y (Encoded B) :=
  fun i k hk x => D.array i (flat _ k x) (D.solve h i k x (smaller (hn i) hk)) true

theorem result_space (h : S.Reader W) (hn : ∀ i,fits S i (N i)) :
    Divide.FitsResult C (D.result h hn) := by
  let J := Divide.Node N Y
  have hi := D.items (f := fun j : J => j.i) (n := fun j => ticks j.k)
    (fun j => flat _ _ j.x) (fun j => D.solve h j.i j.k j.x (smaller (hn _) j.le)) true
  exact hi.room ((Linear.bound _ _).mono fun _ => List.length_ofFn.le)

theorem start (i : I) (x : Y i) :
    D.array i (fun _ : Fin 1 => x) (beginState S i 1) true =
      [((S.call.data i (D.read i x true),indices S.e (S.a i) 0),false)] := by
  rw [array,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem single (h : S.Reader W) (hn : ∀ i,fits S i (N i))
    (T : Tape (Sigma Y)) (ht : Supply (C.pull Sigma.fst) T)
    (hx : Reads T (fun j => D.raw j.1 j.2)) :
    Reads T (fun j => D.result h hn j.1 0 (Nat.zero_le _) j.2) := by
  let R (j : Sigma Y) := D.node j.1 0 j.2 (smaller (hn _) (Nat.zero_le _))
  have hs : Size T.r (fun j : Sigma Y => D.raw j.1 j.2) := by
    rw [← ht.size];exact D.uniform
  have he : Reads T (fun j => S.call.data j.1 (D.read j.1 j.2 true)) :=
    ht.localize hx hs (fun _ _ f hh hy =>
      D.setEnd _ _ _ (fun j => (f j).2) (fun _ => false) (fun _ => true)
        ((Extension.pull _ _).trans hh) hy (Calc.const _ true))
  have hv : Calc C (fun i => indices S.e (S.a i) 0) :=
    Coordinates.zero (axes (S.sc.cell S.e)).width _
  have ha := ((he.pair (ht.read (hv.pull _))).pair (Reads.const T false))
  have hr : Reads T (fun j => (R j).string (beginState S j.1 (ticks 0))) := by
    apply ((Reads.const T true).pair (ha.pair (Reads.const T ([] : Encoded B)))).recode
    intro j
    unfold R node
    rw [D.encoded]
    exact congrArg bits (D.start j.1 j.2).symm
  apply (Walk.Board.Interval.sweep (R := R) (f := Sigma.fst)
    (v := fun j => beginState S j.1 (ticks 0)) h ht (Size.const _ _) hr).congr
  intro j
  unfold R node
  rw [D.encoded]
  rfl

theorem parent (h : S.Reader W) (hn : ∀ i,fits S i (N i))
    (T : Tape (Divide.Pair N Y)) (ht : Supply (C.pull Divide.Pair.i) T)
    (hN : Small C.r N)
    (hx : Reads T fun j => D.result h hn j.i j.k j.lt.le j.left)
    (hy : Reads T fun j => D.result h hn j.i j.k j.lt.le j.right) :
    Reads T fun j => D.result h hn j.i (j.k+1) j.lt (j.left,j.right) := by
  let J := Divide.Pair N Y
  let R (j : J) := D.node j.i (j.k+1) (j.left,j.right) (smaller (hn _) j.lt)
  let v (j : J) := D.solve h j.i _ j.left (smaller (hn _) j.lt.le)
  let w (j : J) := D.solve h j.i _ j.right (smaller (hn _) j.lt.le)
  have he := D.combine_code (f := Divide.Pair.i) (x := fun j : J => flat _ _ j.left)
    (y := fun j : J => flat _ _ j.right) (u := v) (v := w) ht (fun _ => ticks_pos _) hx hy
  have hj : Reads T fun j => (R j).string (Fin.append (v j) (w j)) := by
    apply he.congr
    intro j;unfold R node;rw [D.encoded];rfl
  have hs : Size T.r (fun j : J => ticks (j.k+1)) := by
    rw [← ht.size]
    simp only [ticks_eq]
    exact (Size.const _ 2).pow ((hN.reindex Divide.Pair.i).mono (fun j => j.lt))
  apply (Walk.Board.Interval.iterate (f := Divide.Pair.i) (R := R)
    (v := fun j => Fin.append (v j) (w j)) h ht hs hj).congr
  intro j;unfold R node;rw [D.encoded];rfl

theorem rules (h : S.Reader W) (hn : ∀ i,fits S i (N i)) (hN : Small C.r N) :
    Divide.Rules C D.raw (D.result h hn) :=
  ⟨hN,D.uniform,D.result_space h hn,fun T ht _ => D.single h hn T ht,
    fun T ht _ _ => D.parent h hn T ht hN⟩

end Route


end JointAreaLaws.Merge
