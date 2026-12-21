import JointAreaLaws.Boundary.Safe
import JointAreaLaws.Boundary.Envelope

/-! Breaking a virtual match between sites amounts to replacing one local history by a prescribed input and output label. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype J] [DecidableEq J] {n d : ℕ} [NeZero d] {c : ℝ}

def splice (P Q : Data d J X Y Z) (j₀ a b : J) : Data d J X Y Z where
  center j := if j = j₀ then Q.center b else 0
  first _ := P.first a
  last _ := Q.last b

def chosen (P : Data d J X Y Z) (j : J) (a b : Bool × J) :=
  splice (Loop.select P j a.1) (Loop.select P j b.1) j a.2 b.2

def sliced (n : ℕ) (P Q : Data d J X Y Z) (a b : J) :=
  mark (ticks n) (Q.center b) (joint ((P.first a).forward n) ((Q.last b).backward n))

omit [Nonempty X] [Nonempty Y] [Nonempty Z] [NeZero d] in
theorem show_splice (P Q : Data d J X Y Z) (n : ℕ) (j₀ a b : J) :
    Shows ((splice P Q j₀ a b).packet n) (sliced n P Q a b) := by
  intro x y
  rw [sliced,output_mark _ _ (ticks_pos n),sum_eq_single j₀]
  · simp [Data.packet,splice]
  · intro j _ hj;simp [Data.packet,splice,hj]
  simp

omit [Nonempty Y] [Nonempty Z] [Fintype J] [DecidableEq J] [NeZero d] in
theorem safe_splice {P Q : Data d J X Y Z} (hp : Safe n P c) (hq : Safe n Q c)
    (a b : J) : Bound history (sliced n P Q a b) (c^3) := by
  have hc := zero_le_one.trans hp.one
  apply (mark_bound (join (hp.left a) (hq.right b) hc) (Q.center b) (ticks_pos n)).mono
  rw [pow_succ,sq]
  exact mul_le_mul_of_nonneg_left (hq.mid _) (by positivity)

variable {I : Type} [Fintype I] [DecidableEq I]

def patched (P : I → Data d J X Y Z) (j : J) (F S : Finset I) (a b : I → Bool × J) (i : I) :=
  if i ∈ S then chosen (P i) j (a i) (b i) else Loop.select (P i) j (Loop.bits I F i)

def patchOp (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (j : J) (F S : Finset I) (a b : I → Bool × J) :=
  Data.chainOp n p B (patched P j F S a b)

variable {G : I → Energy (X × Y × Z)} {E : Finset I → Energy (I → X × Y × Z)}
  {P : I → Data d J X Y Z} {p : Perm I} {B : I → Op (Z × Y)}
  {z : ℂ} {x η r : ℝ}

theorem patch_bound
    (h : Process.Circuit (buffer X (pairGates p B)) G E z (ticks n) x η) (ht : ticks n*η ≤ 1)
    (hr : 0 ≤ r) (hc : 1 ≤ c)
    (hv : ∀ i, Realized n (P i) (G i) z r) (hs : ∀ i,Safe n (P i) c)
    (j : J) {F S : Finset I} (hf : S ⊆ F) (a b : I → Bool × J) :
    sx (ticks n*z.re) (patchOp n p B P j F S a b) ≤
      (c^3)^S.card * envelope E (ticks n*z.re) r F := by
  unfold Realized at hv
  choose V hV h' using hv
  let L i := Loop.select (P i) j (a i).1
  let R i := Loop.select (P i) j (b i).1
  let W i := if i ∈ S then sliced n (L i) (R i) (a i).2 (b i).2
    else if i ∈ F then 1 else V i
  have hh (i) : Shows ((patched P j F S a b i).packet n) (W i) := by
    by_cases hi : i ∈ S
    · simp only [patched,W,if_pos hi]
      exact show_splice _ _ _ _ _ _
    by_cases he : i ∈ F
    · simp only [patched,W,if_neg hi,Loop.select,Loop.bits,coe_fn_mk,decide_eq_true_eq,if_pos he]
      exact Data.absent_shows _
    simpa [patched,W,hi,he,Loop.select,Loop.bits] using hV i
  rw [patchOp,Data.chain_eq _ _ hh]
  refine opened h ht hf hr (pow_nonneg (zero_le_one.trans hc) 3) W ?_ ?_ ?_
  · intro i hi;simp only [W,if_pos hi]
    exact safe_splice ((hs i).select _ _) ((hs i).select _ _) _ _
  · intro i hi hn;simp [W,hn,hi]
  intro i hi
  simpa [W,hi,mt (@hf i) hi] using h' i


end JointAreaLaws.Boundary
