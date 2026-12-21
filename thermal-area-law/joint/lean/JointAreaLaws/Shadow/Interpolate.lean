import JointAreaLaws.Shadow.Tag
import JointAreaLaws.Shadow.Sampling
import JointAreaLaws.Field.Grid

/-! Access to a filtered operator from all the real grid points, retaining a single common choice of history bases at each grid point. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Step Channel
variable {I J A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {G : Gauge I}
    {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    [∀ i,DecidableEq (X i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (X i)] [∀ i,Nonempty (Y i)]
    {S : Shape G X} {T : Shape G Y} {U : Shape G (fun _ => A)}
    {k : I → ℕ} {W : ∀ i,Fin (k i) → Type}
    [∀ i j,Fintype (W i j)] [∀ i j,DecidableEq (W i j)] [∀ i j,Nonempty (W i j)]
    {V : Shape G (fun i => Layer (W i))}
    {L : ∀ i,Field.Group (X i) (Y i) A A (W i)}
    {P : ∀ i,Field.Pair (X i) (Y i)} {a b c : I → ℝ} {soft : Bool}
    {e : Code.Order A} {d : I → ℕ} [∀ i,NeZero (d i)]
    {R : ∀ i,Field.Schedule A A (W i) (d i)} {z : I → ℂ} {r : I → ℝ}
    {F : Shape G (fun i => Fin (d i))}
    {s D₀ w : I → ℝ} {j : I → ℕ}

def samples (G : Gauge I) (hj : Calc G.C j) (hs : Small G.w j) :=
  Shape.interval (G := G) hj.double.succ ((hs.scale 2).add_right 1)

theorem Recipe.sample (h : Recipe G R) (hg : Shifted S T (Shape.fixed G e) V L true P)
    (hz : Near G z) (hr : ∀ i,1/4 ≤ (z i).re)
    (hf : ∀ i,(R i).Fits (a i) (c i) (r i))
    (hc : ∀ i,(L i).Cost (a i))
    (hp : ∀ i,Field.Group.Controlled true (P i) (L i).value (c i))
    (hw : ∀ i,Field.Grid (s i) (D₀ i) (r i) (w i) (z i) (j i))
    (ht : Acc G s) (hD : Acc G D₀) (hj : Calc G.C j) (hs : Small G.w j) :
    ∃ B : ∀ i,ℕ → ℕ → Scan.Level (d i),
      let Q i := (R i).interpolate (L i) (P i) (s i) (D₀ i) (z i) (j i) (B i)
      (∀ i,∀ k ≤ 2*j i,(R i).Run (L i) true (P i) (Field.time (s i) (D₀ i) (j i) k) (B i k)) ∧
      Visible h.levels h.labels ((samples G hj hs).prod (h.labels.prod h.labels))
        ((Shape.fixed G e).core V) S T Q ∧
      ∀ i j, LegBound (R i).power ((Q i).first j) (R i).ends ∧
        LegBound (R i).power ((Q i).last j) (R i).ends := by
  let N := samples G hj hs
  let E := (i : I) × Fin (2*j i+1)
  let u (x : E) := x.1
  have he := N.keep
  have hk : Calc N.focus.C (fun x => x.2.val) := N.key
  have hl (x : E) : x.2.val ≤ 2*j x.1 := Nat.le_of_lt_succ x.2.isLt
  have hu : Near N.focus (fun x => Field.time (s x.1) (D₀ x.1) (j x.1) x.2.val) :=
    (Near.ofReal (ht.lift he)).mul (Near.ofReal ((hD.lift he).node (he.lift hj.double)
      ((hs.scale 2).reindex u) hk (fun x => Nat.mul_pos (by decide) (hw x.1).nonempty) hl))
  obtain ⟨A₀,ha,hv,ha'⟩ := (h.lift he).legs (hg.lift he) hu (fun x => hf x.1)
    (fun x => hc x.1) (fun x => hp x.1) (fun x => (hw x.1).small _ (hl x))
  let B (i : I) (l : ℕ) := if h : l < 2*j i+1 then A₀ ⟨i,⟨l,h⟩⟩ else fun _ => blank (d i)
  have hB (i) (l : Fin (2*j i+1)) : B i l = A₀ ⟨i,l⟩ := dif_pos l.isLt
  let Z (i : I) (l : Fin (2*j i+1)) :=
    ((R i).tag (L i) true (P i) (Field.time (s i) (D₀ i) (j i) l) (B i l)).data (R i).power
  have hV : Visible (h.levels.lift he) (h.labels.lift he) ((h.labels.prod h.labels).lift he)
      (((Shape.fixed G e).core V).lift he) (S.lift he) (T.lift he) (fun x => Z x.1 x.2) := by
    apply Visible.congr hv
    intro x;unfold Z;rw [hB]
  have hF : Values N (fun i => Channel.coefficient (D₀ i) (z i) (j i)) :=
    (hz.lift he).coefficient (hD.lift he) (fun x => (hw x.1).radius)
      (fun x => hr _) (he.lift hj) (hs.reindex u) (a := Sigma.snd) hk
  refine ⟨B,?_,Visible.combine (W := N) (R := Z) hF hV,?_⟩
  · intro i k hki
    let a : Fin (2*j i+1) := ⟨k,Nat.lt_succ_of_le hki⟩
    rw [show B i k = A₀ ⟨i,a⟩ from hB i a]
    exact ha ⟨i,a⟩
  intro i l
  change LegBound _ ((Z i l.1).first l.2) _ ∧ LegBound _ ((Z i l.1).last l.2) _
  unfold Z;rw [hB]
  exact ha' ⟨i,l.1⟩ l.2


end JointAreaLaws.Shadow
