import JointAreaLaws.Engine.Fields

/-! A local tensor with computable entries and a valid history for the fixed numerical schedule, in each temperature regime. -/
noncomputable section
namespace JointAreaLaws.Engine
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Channel Segment
variable {I J A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {G : Shadow.Gauge I} {D : Context J} {f : J → I} {a : I → Plan} {L : ℕ}
    {e : Code.Order A} {h : Scale G L a} {b : I → ℝ}
    {M : ∀ i,Row A ((a i).Inner A)} {P : ∀ i,(a i).Pair A} {z : I → ℂ}
variable {K : I → Type} [∀ i,Fintype (K i)] {V : Shape G K} {Q : ∀ i,(a i).Package A (K i)}
    {r : I → ℝ}

structure Built (h : Scale G L a) (e : Code.Order A) (V : Shape G K)
    (Q : ∀ i,(a i).Package A (K i)) : Prop where
  computed : Visible h.levels.indices h.dim.indices V (h.cell e) (h.cell e) (h.cell e) Q
  legs : ∀ i j, LegBound (a i).levels ((Q i).first j) (a i).endCost ∧
    LegBound (a i).levels ((Q i).last j) (a i).endCost

omit [Nonempty A] in
theorem Built.lift (g : Built h e V Q) (he : Extension G.C D f) :
    Built (h.lift he) e (V.lift he) fun j => Q (f j) :=
  ⟨g.computed.lift he,fun _ _ => g.legs _ _⟩

def Direct {a : Plan} (ha : Plan.Alphabet A a) (M : Row A (a.Inner A)) (z : ℂ)
    (P : a.Package A a.Direct) :=
  ∃ B : a.Basis,(a.schedule (wire a ha)).Run M.group false (Field.Pair.zero _ _) (a.slice z) B ∧
    P = ((a.schedule (wire a ha)).tag M.group false (Field.Pair.zero _ _) (a.slice z) B).data a.levels

def Interpolated {a : Plan} (ha : Plan.Alphabet A a) (M : Row A (a.Inner A)) (P : a.Pair A)
    (r : ℝ) (z : ℂ) (Q : a.Package A a.Grid) :=
  ∃ B : ℕ → a.Basis,(∀ j ≤ 2*a.degree,(a.schedule (wire a ha)).Run M.group true P
    (Field.time a.dt r a.degree j) (B j)) ∧
    Q = (a.schedule (wire a ha)).interpolate M.group P a.dt r z a.degree B

theorem Presented.direct (g : Presented h e M)
    (ha : ∀ i, Plan.Alphabet A (a i)) (hv : ∀ i,(M i).Valid ((a i).link (b i)))
    (hz : Near G z) (ht : ∀ i,‖z i‖*b i ≤ (a i).base) :
    ∃ Q : ∀ i,(a i).Package A (a i).Direct,
      Built h e h.direct Q ∧ ∀ i,Direct (ha i) (M i) (z i) (Q i) := by
  let Z i : (a i).Pair A := Field.Pair.zero _ _
  have hc := g.cluster.shifted (P := Z) (soft := false)
    (Fields.zero _ _) (Acc.zero _)
  obtain ⟨B,hB,hv',hl⟩ := (h.rule ha).legs hc (h.slice hz)
    (fun i => (ha i).direct _ (ht i)) (fun i => (hv i).cost)
    (fun _ => Field.Group.weak) (fun _ => le_rfl)
  exact ⟨_,⟨hv',hl⟩,fun i => ⟨B i,hB i,rfl⟩⟩

theorem Presented.filtered (g : Presented h e M)
    (ha : ∀ i,Plan.Alphabet A (a i)) (hp : Fields (h.cell e) (h.cell e) P)
    (hv : ∀ i,Admissible (a i) (b i) (M i) (P i))
    (hb : ∀ i,1 ≤ b i) (hz : Near G z) (hr : Acc G r)
    (ht : ∀ i,(a i).Accept (r i) (z i)) (hm : ∀ i,r i*b i ≤ (a i).u) :
    ∃ Q : ∀ i,(a i).Package A (a i).Grid,
      Built h e h.filtered Q ∧ ∀ i,Interpolated (ha i) (M i) (P i) (r i) (z i) (Q i) := by
  have hc := g.cluster.shifted hp (g.prices hp hv true)
  obtain ⟨B,hB,hw,hl⟩ := (h.rule ha).sample hc hz (fun i => (ht i).2.1)
    (fun i => (ha i).sample _ (hb i) (ht i).1 (hm i)) (fun i => (hv i).valid.cost)
    (fun i => (hv i).control (ha i) true) (fun i => (a i).sample_grid (ht i)) h.dt hr
    h.degree.known h.degree.small
  exact ⟨_,⟨hw,hl⟩,fun i => ⟨B i,hB i,rfl⟩⟩


end JointAreaLaws.Engine
