import JointAreaLaws.Merge.Append

/-! The calibrated state of every complete binary tree of consecutive rows. Only the seam matrix changes at each internal node. -/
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

def fits (S : Board C L A X B) (i : I) (n : ℕ) := (ticks n:ℝ) ≤ exp (S.a i).prec

theorem smaller (h : fits S i n) (hm : m ≤ n) : fits S i m := (Shadow.time_mono hm).trans h

variable (D : Route S Y)

def node (i : I) (n : ℕ) (y : Path (Y i) n) (h : fits S i n) :=
  D.interval i (flat (Y i) n y) (ticks_pos _) h

def beginState (S : Board C L A X B) (i : I) (n : ℕ) : S.State i n :=
  fun _ => ⟨0,(Walk.Stable.zero S.e (S.a i) (S.pos i)).allowed⟩

theorem good_begin (S : Board C L A X B) (i : I) (n : ℕ) :
    S.good (beginState S i n) := fun _ => Walk.Stable.zero S.e (S.a i) (S.pos i)

def solve (h : S.Reader W) (i : I) :
    ∀ n,Path (Y i) n → fits S i n → S.State i (ticks n)
  | 0,y,hb => (D.node i 0 y hb).pass h (beginState S i _)
  | n+1,y,hb =>
    let hu := smaller hb (Nat.le_succ n)
    (D.node i (n+1) y hb).optimize h (Fin.append (solve h i n y.1 hu) (solve h i n y.2 hu))

theorem solved (h : S.Reader W) (i : I) (n : ℕ) (y : Path (Y i) n) (hb : fits S i n) :
    (D.node i n y hb).calibrated (D.solve h i n y hb) := by
  induction n with
  | zero => exact singleton _ _ (good_begin _ _ _)
  | succ n ih =>
    let hu := smaller hb (Nat.le_succ n)
    exact D.combine (flat _ n y.1) (flat _ n y.2) h hb (ih y.1 hu) (ih y.2 hu)

theorem root (h : S.Reader W) (i : I) (n : ℕ) (y : Fin (ticks n) → Y i) (hb : fits S i n) :
    (D.interval i y (ticks_pos n) hb).calibrated (D.solve h i n ((flat _ n).symm y) hb) := by
  have he := D.solved h i n ((flat _ n).symm y) hb
  unfold node at he;rw [Equiv.apply_symm_apply] at he;exact he

end Route


end JointAreaLaws.Merge
