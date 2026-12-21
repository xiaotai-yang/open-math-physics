import JointAreaLaws.Divide.Recurse

/-! Encoding a solved interval independently of the ambient line. Reopening its last position does not change its field coordinates. -/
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
variable (D : Route S Y)

def raw (i : I) (x : Y i) := S.call.data i (D.read i x false)
def record (i : I) (x : Y i) (last : Bool) (v : S.Choice i) :=
  ((S.call.data i (D.read i x last),S.coordinates i v),false)

def array (i : I) (x : Fin m → Y i) (v : S.State i m) (closed : Bool) :=
  List.ofFn (fun j => D.record i (x j) (closed && ending j) (v j))

theorem uniform : Fold.Short C.r D.raw := by
  obtain ⟨k,hk⟩ := Fold.Short.bound S.call.size
  exact ⟨k,fun _ => hk _ _⟩

theorem short : Fold.Short C.r (fun i (q : Y i × Bool × S.Choice i) =>
    D.record i q.1 q.2.1 q.2.2) := by
  obtain ⟨k,hk⟩ := (Fold.flag_size S.pool).bound
  exact ⟨k,fun j => hk j.1 ((D.read j.1 j.2.1 j.2.2.1,j.2.2.2),false)⟩

theorem encoded {hm : 0 < m} {hn : (m:ℝ) ≤ exp (S.a i).prec}
    (x : Fin m → Y i) (v : S.State i m) :
    (D.interval i x hm hn).string v = D.array i x v true := by
  apply congrArg List.ofFn
  funext j
  rw [Walk.Board.Interval.tape_eq]
  simp only [Bool.true_and]
  rfl

theorem concat (x : Fin m → Y i) (y : Fin n → Y i) (v : S.State i m) (w : S.State i n)
    (hn : 0 < n) :
    D.array i (Fin.append x y) (Fin.append v w) true =
    D.array i x v false ++ D.array i y w true := by
  unfold array
  rw [List.ofFn_add]
  have he (i : Fin m) (h : m ≤ m+n) : ending (Fin.castLE h i) = false := left_end hn i
  simp only [Fin.append_left',Fin.append_right,he,right_end,Bool.true_and,Bool.false_and]

variable {f : J → I} {T : Tape J} {n : J → ℕ}
    {y : ∀ j,Fin (n j) → Y (f j)} {v : ∀ j,S.State (f j) (n j)}

theorem items (y : ∀ j,Fin (n j) → Y (f j)) (v : ∀ j,S.State (f j) (n j)) (b : Bool) :
    Items (C.pull f).r fun j => D.array (f j) (y j) (v j) b :=
  (D.short.reindex f).inputs fun j k => (y j k,b && ending k,v j k)

theorem reopen (ht : Supply (C.pull f) T)
    (h : Reads T fun j => D.array (f j) (y j) (v j) true) :
    Reads T fun j => D.array (f j) (y j) (v j) false := by
  let F (b : Bool) (j : J) (k : Fin (n j)) := D.record (f j) (y j k) (b && ending k) (v j k)
  apply (ht.traverse (F true) (F false) (fun _ _ => ()) h (D.items y v true)
    (Reads.const _ ()) (Sized.const _ (Size.const _ ())) ?_).fst
  intro Z E g k he _ hx
  have hh := D.setEnd Z E (f ∘ g) (fun j => y (g j) (k j)) (fun j => true && ending (k j))
    (fun _ => false) ((Extension.pull C f).trans he) hx.fst.fst (Calc.const _ false)
  exact (((hh.pair hx.fst.snd).pair (Calc.const _ false)).pair (Calc.const _ ())).congr
    fun _ => by simp [F,record]

theorem combine_code {m : J → ℕ} {x : ∀ j,Fin (m j) → Y (f j)}
    {u : ∀ j,S.State (f j) (m j)} (ht : Supply (C.pull f) T)
    (hn : ∀ j,0 < n j)
    (ha : Reads T fun j => D.array (f j) (x j) (u j) true)
    (hb : Reads T fun j => D.array (f j) (y j) (v j) true) :
    Reads T fun j => D.array (f j) (Fin.append (x j) (y j)) (Fin.append (u j) (v j)) true :=
  ((D.reopen ht ha).append hb (by rw [← ht.size];exact D.items _ _ _)).congr
    fun j => (D.concat _ _ _ _ (hn j)).symm

end Route


end JointAreaLaws.Merge
