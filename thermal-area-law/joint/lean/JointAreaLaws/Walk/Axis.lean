import JointAreaLaws.Walk.Reach

/-! Constructing Hermitian field directions and mesh points from the integer coordinates of the walk. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Shadow Engine
variable {I : Type} {G : Shadow.Gauge I} {X : I → Type} [∀ i,Fintype (X i)]
    [∀ i,DecidableEq (X i)] {S : Shape G X}
    {x y z : ∀ i,X i} {k : I → Cells.Phase} {j : ∀ i,Dir (X i)}

def signs (G : Shadow.Gauge I) := (flag G).prod (flag G)
def directions (S : Shape G X) := S.prod (S.prod (signs G))
def axes (S : Shape G X) := (directions S).sum (directions S)

theorem sign {b : I → Bool} (h : Calc G.C b) : Near G (fun i => Plane.bitSign (b i)) :=
  Near.ite h (Near.one G).neg (Near.one G)

theorem root (hx : S.index x) (hy : S.index y) (hk : (signs G).index k) :
    Near G fun i => Cells.root (x i) (y i) (k i) := by
  have ht := (hx.eq hy).or (flag_bit hk.fst).not
  have hs := sign (G := G) (flag_bit hk.snd)
  exact (Near.ite ht hs ((Near.imaginary _).mul hs)).congr
    fun _ => by simp [Cells.root]

theorem permute (hx : S.index x) (hy : S.index y) (hz : S.index z) :
    S.index (fun i => Equiv.swap (x i) (y i) (z i)) := by
  apply ((hz.eq hx).ite hy.calc ((hz.eq hy).ite hx.calc hz.calc)).congr
  intro i
  by_cases h : z i = x i
  · simp [h]
  by_cases g : z i = y i
  · simp [g,Fin.val_inj]
  simp [h,g,Equiv.swap_apply_of_ne_of_ne h g]

theorem mirror (hj : (directions S).index j) :
    Grid S S fun i => Search.reflect (j i) := by
  have hu := root hj.fst hj.snd.fst hj.snd.snd
  apply Grid.intro
  intro K D f a b he ha hb
  have hx := hj.fst.lift he
  have hy := hj.snd.fst.lift he
  have hv := permute hx hy ha
  have hr := hu.lift he
  have hw := Near.ite (ha.eq hx) hr (Near.ite (ha.eq hy) hr.star (Near.one _))
  exact (Near.ite (hv.eq hb) hw (Near.zero _)).congr
    fun _ => by simp [Search.reflect,Cells.mirror,Plane.mono,Cells.weight]

variable [∀ i,Nonempty (X i)]

theorem direction (hx : S.index x) (hj : (directions S).index j) :
    Grid S S fun i => (basic (x i)).gen (j i) := by
  have h := mirror hj
  have he : Near G (fun _ => 1/2) := (Near.rat G (1/2)).congr fun _ => by norm_num
  exact (h.sub ((Grid.one _).smul (h.get hx hx))).smul he

theorem integer {b : I → ℤ} (h : Calc G.C b) {n : I → ℕ} (hn : Small G.w n)
    (hb : ∀ i,(b i).natAbs ≤ n i) : Near G fun i => b i := by
  have hu : Acc G (fun i => ((b i:ℚ):ℝ)) := Acc.exactRat h.ofInt
    ((Moderate.nat hn).mono fun i => by
      simpa using Nat.cast_le (α := ℝ) |>.mpr (hb i))
  exact (Near.ofReal hu).congr fun _ => by simp

theorem point (hx : S.index x) {m : I → ℝ} (hm : Acc G m)
    {n : I → ℕ} (hn : Small G.w n)
    {v : ∀ i,Counts (Dir (X i))} (hv : ∀ i,Bound (n i) (v i))
    (hc : Coordinates G.C (directions S).e v) :
    Grid S S fun i => (basic (x i)).point (m i) (v i) := by
  apply Grid.sum (directions S)
  intro J D f j he hj
  have ht : (directions (S.lift he)).index j := hj
  have hb := Calc.access hc J D f j he hj
  have hq := integer (G := G.lift he) hb (hn.reindex f) fun _ => hv _ _
  exact (direction (hx.lift he) ht).smul ((Near.ofReal (hm.lift he)).mul hq)

theorem field (hx : S.index x) {m : I → ℝ} (hm : Acc G m)
    {n : I → ℕ} (hn : Small G.w n)
    {v : ∀ i,Counts (Axis (X i) (X i))} (hv : ∀ i,Bound (n i) (v i))
    (hc : Coordinates G.C (axes S).e v) :
    Fields S S (fun i => ⟨windowL (x i) (m i) (v i),windowR (x i) (m i) (v i)⟩) := by
  constructor
  · apply point hx hm hn (v := fun i => v i ∘ Sum.inl) (fun i _ => hv i _)
    apply (directions S).width.array
    intro J D f j he hj
    have ht : ((directions S).lift he).index j := hj
    exact Calc.access hc J D f (fun l => Sum.inl (j l)) he (ht.inl ((directions S).lift he))
  apply point hx hm hn (v := fun i => v i ∘ Sum.inr) (fun i _ => hv i _)
  apply (directions S).width.array
  intro J D f j he hj
  have ht : ((directions S).lift he).index j := hj
  exact Calc.access hc J D f (fun l => Sum.inr (j l)) he (ht.inr ((directions S).lift he))


end JointAreaLaws.Walk
