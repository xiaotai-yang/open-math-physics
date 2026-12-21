import JointAreaLaws.Shadow.Visible

/-! End-to-end local computation of a direct or sampled time point, with the column-scan choices supplied by the bit algorithm. -/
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

theorem Recipe.run (h : Recipe G R) (hg : Shifted S T (Shape.fixed G e) V L soft P)
    (hz : Near G z)
    (hf : ∀ i,(R i).Fits (a i) (c i) (r i))
    (hc : ∀ i,(L i).Cost (a i))
    (hp : ∀ i,Field.Group.Controlled soft (P i) (L i).value (c i))
    (ht : ∀ i,‖z i‖ ≤ r i) :
    ∃ B : ∀ i,ℕ → Scan.Level (d i),
      (∀ i,(R i).Run (L i) soft (P i) (z i) (B i)) ∧
      Visible h.levels h.labels (h.labels.prod h.labels) ((Shape.fixed G e).core V) S T
        (fun i => ((R i).tag (L i) soft (P i) (z i) (B i)).data (R i).power) := by
  let H := (Shape.fixed G e).core V
  choose A₀ h₀ using fun i => (hf i).exists_run (L i) soft (P i) (z i)
  let Q i := (R i).tag (L i) soft (P i) (z i) (A₀ i)
  have hv := h.primitive hg hz hf hc hp ht A₀
  have ha := (Moderate.nat H.small).mul h.range (fun _ => (exp_pos _).le)
  have hb := ha.mono (x := fun i => |(Fintype.card (Space A A (W i)):ℝ) *
      exp (Kernel.ticks (R i).power*((R i).ends+(R i).ends+(R i).budget))|) (fun i =>
        (abs_of_nonneg (by positivity)).le)
  have he (i) := controlled ((hf i).good (hc i) (hp i) (ht i) (h₀ i)) (hf i).scan
  obtain ⟨B,hB,hu⟩ := compress (G := G) (M := fun i => (Q i).start)
    (hd := h.dim) (hd' := h.cap) (S := H) h.power h.depth h.threshold
    (fun i => (hf i).scan.threshold) h.threshold_inv hb he hv.start
  refine ⟨B,hB,?_⟩
  exact Visible.node (R := fun i => (R i).tag (L i) soft (P i) (z i) (B i))
    (h.primitive hg hz hf hc hp ht B) hu

theorem Recipe.legs (h : Recipe G R) (hg : Shifted S T (Shape.fixed G e) V L soft P)
    (hz : Near G z)
    (hf : ∀ i,(R i).Fits (a i) (c i) (r i))
    (hc : ∀ i,(L i).Cost (a i))
    (hp : ∀ i,Field.Group.Controlled soft (P i) (L i).value (c i))
    (ht : ∀ i,‖z i‖ ≤ r i) :
    ∃ B : ∀ i,ℕ → Scan.Level (d i),
      let Q i := ((R i).tag (L i) soft (P i) (z i) (B i)).data (R i).power
      (∀ i,(R i).Run (L i) soft (P i) (z i) (B i)) ∧
      Visible h.levels h.labels (h.labels.prod h.labels) ((Shape.fixed G e).core V) S T Q ∧
      ∀ i j, LegBound (R i).power ((Q i).first j) (R i).ends ∧
        LegBound (R i).power ((Q i).last j) (R i).ends := by
  obtain ⟨B,hB,hu⟩ := h.run hg hz hf hc hp ht
  exact ⟨B,hB,hu,fun i j => node_legs ((hf i).good (hc i) (hp i) (ht i) (hB i)) (hf i).scan j⟩


end JointAreaLaws.Shadow
