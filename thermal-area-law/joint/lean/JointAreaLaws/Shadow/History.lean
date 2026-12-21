import JointAreaLaws.Shadow.Cube

/-! An archive of the two merge matrices at each doubling level. All the entries of a given level come from one scan. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {n d k : I → ℕ} {N : Shape G (fun i => Fin (n i))} {F : Shape G (fun i => Fin (d i))}
    {L : ∀ i,ℕ → Scan.Merge (d i)} {P : ∀ i,Scan.Merge (d i)}

abbrev Archive (n d : ℕ) := Fin n × Scan.PairIndex d × Fin d

def Shape.archive (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i))) :
    Shape G (fun i => Archive (n i) (d i)) := N.prod ((F.prod F).prod F)

def entry {n d : ℕ} (L : ℕ → Scan.Merge d) (a : Archive n d) := L a.1 a.2.1 a.2.2

def Stored (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i)))
    (L : ∀ i,ℕ → Scan.Merge (d i)) :=
  Values (N.archive F) (fun i => entry (n := n i) (L i))

def place {d : ℕ} (L : ℕ → Scan.Merge d) (k : ℕ) (P : Scan.Merge d) (i : ℕ) :=
  if i = k then P else L i

namespace Stored

theorem lift (h : Stored N F L) (he : Extension G.C D f) :
    Stored (N.lift he) (F.lift he) (fun j => L (f j)) :=
  Values.lift (S := N.archive F) (a := fun i => entry (n := n i) (L i)) h he

theorem get (h : Stored N F L) {j : ∀ i,Fin (n i)} (hj : N.index j) :
    Grid (F.prod F) F fun i => L i (j i) := by
  apply Grid.intro
  intro K E g a b he ha hb
  have ha' : ((F.lift he).prod (F.lift he)).index a := ha
  exact Values.get (S := (N.lift he).archive (F.lift he))
    (a := fun i => entry (n := n (g i)) (L (g i))) (h.lift he)
    (x := fun i => (j (g i),a i,b i)) ((hj.lift he).pair (ha'.pair hb))

theorem lower (h : Stored N F L) (hc : Calc G.C k) (hn : ∀ i,k i ≤ G.p i) :
    Stored (N.atBits hc (G.digits.mono hn)) (F.atBits hc (G.digits.mono hn)) L :=
  Values.lower (S := N.archive F) (a := fun i => entry (n := n i) (L i)) h hc hn

theorem empty (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i))) :
    Stored N F fun _ _ => 0 :=
  Near.zero _

theorem write {hn : Calc G.C n} {hs : Small G.w n}
    (h : Stored (Shape.interval hn hs) F L)
    (hk : Calc G.C k) (hp : Grid (F.prod F) F P) :
    Stored (Shape.interval hn hs) F (fun i => place (L i) (k i) (P i)) := by
  apply Values.intro
  intro J D f x he hx
  let A := (Shape.interval (G := G) hn hs).lift he
  let B := F.lift he
  have hh : (A.prod ((B.prod B).prod B)).index x := hx
  have hu : Calc D (fun j => (x j).1.val) := hh.fst
  have ha := (hp.lift he).get hh.snd.fst hh.snd.snd
  have hb := ((h.lift he).get (j := fun j => (x j).1) hh.fst).get hh.snd.fst hh.snd.snd
  apply (Near.ite (hu.eq (he.lift hk)) ha hb).congr
  intro j
  simp only [entry,place,decide_eq_true_eq]
  split <;> rfl

end Stored

def blank (d : ℕ) : Scan.Level d := ⟨0,0⟩
def insert {d : ℕ} (T : ℕ → Scan.Level d) (k : ℕ) (L R : Scan.Merge d) (i : ℕ) : Scan.Level d :=
  ⟨place (fun j => (T j).left) k L i,place (fun j => (T j).right) k R i⟩

section
variable {d k n : ℕ} {T : ℕ → Scan.Level d} {L R : Scan.Merge d} {X : Type} [Fintype X]
    {M : Scan.Small d X} {δ : ℝ}

theorem insert_before (hk : n < k) : insert T k L R n = T n := by
  simp [insert,place,hk.ne]
theorem insert_at (T : ℕ → Scan.Level d) (k : ℕ) (L R : Scan.Merge d) :
    insert T k L R k = ⟨L,R⟩ := by simp [insert,place]

theorem values_insert (T : ℕ → Scan.Level d) (M : Scan.Small d X) (L R : Scan.Merge d)
    (hk : n ≤ k) :
    Scan.values M (insert T k L R) n = Scan.values M T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Scan.values,ih (by omega),insert_before (show n < k from hk)]

theorem values_next (T : ℕ → Scan.Level d) (M : Scan.Small d X) (L R : Scan.Merge d) (k : ℕ) :
    Scan.values M (insert T k L R) (k+1) =
      Scan.compress (Kernel.join (Scan.values M T k) (Scan.values M T k)) L R := by
  rw [Scan.values,values_insert _ _ _ _ le_rfl,insert_at]

def Checked (M : Scan.Small d X) (T : ℕ → Scan.Level d) (δ : ℝ) (k : ℕ) :=
  Scan.Valid M T δ k ∧ ∀ i,k ≤ i → T i = blank d

theorem Checked.step (h : Checked M T δ k)
    (hl : Scan.Scanned (Scan.slices (Kernel.join (Scan.values M T k) (Scan.values M T k))) δ L)
    (hr : Scan.Scanned (Scan.adj (Scan.slices (Kernel.join (Scan.values M T k) (Scan.values M T k)))) δ R) :
    Checked M (insert T k L R) δ (k+1) := by
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
    · rw [values_insert _ _ _ _ he.le,insert_before he]
      exact h.1 i he
    rw [values_insert _ _ _ _ le_rfl,insert_at]
    exact ⟨hl,hr⟩
  intro i hi
  simp [insert,place,show i ≠ k by omega,h.2 i (by omega),blank]
end


end JointAreaLaws.Shadow
