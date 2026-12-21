import JointAreaLaws.Shadow.Attach

/-! Computing a group value, its local normalizing shift, and the two adjusted end gates. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Step Channel CkgGap Equiv Lower Cells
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

structure Cluster (S : Shape G X) (T : Shape G Y) (U : Shape G (fun _ => A))
    (V : Shape G (fun i => Layer (W i)))
    (L : ∀ i,Field.Group (X i) (Y i) A A (W i)) : Prop where
  first : Grid (S.prod U) (S.prod U) (fun i => (L i).L)
  last : Grid (T.prod U) (T.prod U) (fun i => (L i).R)
  core : Interior (U.core V) (fun i => (L i).core)

structure Fields (S : Shape G X) (T : Shape G Y) (P : ∀ i,Field.Pair (X i) (Y i)) : Prop where
  first : Grid S S (fun i => (P i).L)
  last : Grid T T (fun i => (P i).R)

omit [DecidableEq A] [Nonempty A] [(i : I) → DecidableEq (X i)] [(i : I) → DecidableEq (Y i)] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [(i : I) → (j : Fin (k i)) → DecidableEq (W i j)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] in
theorem Cluster.lift (h : Cluster S T U V L) (he : Extension G.C D f) :
    Cluster (S.lift he) (T.lift he) (U.lift he) (V.lift he) fun j => L (f j) :=
  ⟨h.first.lift he,h.last.lift he,h.core.lift he⟩

omit [(i : I) → DecidableEq (X i)] [(i : I) → DecidableEq (Y i)] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] in
theorem Fields.lift (h : Fields S T P) (he : Extension G.C D f) :
    Fields (S.lift he) (T.lift he) fun j => P (f j) :=
  ⟨h.first.lift he,h.last.lift he⟩

omit [(i : I) → DecidableEq (X i)] [(i : I) → DecidableEq (Y i)] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] in
theorem Fields.zero (S : Shape G X) (T : Shape G Y) :
    Fields S T (fun _ => Field.Pair.zero _ _) := ⟨Grid.zero _ _,Grid.zero _ _⟩

omit [Nonempty A] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] in
theorem Cluster.energy (h : Cluster S T U V L) :
    let Z := (U.core V).prod (S.prod T)
    Grid Z Z fun i => (L i).value :=
  ((h.first.attachL T V).add (h.last.attachR S V)).add (h.core.assemble.onLeft (S.prod T))

omit [Nonempty A] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] in
theorem Cluster.before (h : Cluster S T U V L) (g : Fields S T P) :
    let Z := (U.core V).prod (S.prod T)
    Grid Z Z fun i => (P i).before (L i).value :=
  h.energy.add ((g.first.combine g.last).neg.onRight (U.core V))

theorem Cluster.price (h : Cluster S T U V L) (g : Fields S T P)
    (soft : Bool) (ha : ∀ i,(L i).Cost (a i)) (hp : ∀ i,(P i).herm)
    (hk : ∀ i,(L i).value.IsHermitian) (hs : ∀ i,(P i).small (b i))
    (hm : Moderate G.w fun i => exp (3*a i+2*b i)) :
    Acc G fun i => (P i).price soft (L i).value := by
  cases soft
  · exact Acc.zero _
  apply (h.before g).pressure (fun i => (hp i).before (hk i)) _ hm
  intro i
  exact (norm_add_le _ _).trans (add_le_add (ha i).norm ((embed_norm _ _).trans
    (by rw [norm_neg];exact (hs i).sum)))

structure Shifted (S : Shape G X) (T : Shape G Y) (U : Shape G (fun _ => A))
    (V : Shape G (fun i => Layer (W i))) (L : ∀ i,Field.Group (X i) (Y i) A A (W i))
    (soft : Bool) (P : ∀ i,Field.Pair (X i) (Y i)) : Prop where
  first : Grid (S.prod U) (S.prod U) (fun i => (L i).U soft (P i))
  last : Grid (T.prod U) (T.prod U) (fun i => (L i).V (P i))
  core : Interior (U.core V) (fun i => (L i).core)

omit [Nonempty A] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] in
theorem Shifted.lift (h : Shifted S T U V L soft P) (he : Extension G.C D f) :
    Shifted (S.lift he) (T.lift he) (U.lift he) (V.lift he) (fun j => L (f j))
      soft (fun j => P (f j)) :=
  ⟨h.first.lift he,h.last.lift he,h.core.lift he⟩

omit [Nonempty A] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] in
theorem Fields.left (g : Fields S T P)
    (hx : Acc G fun i => (P i).price soft (L i).value) :
    Grid S S fun i => (P i).first soft (L i).value :=
  g.first.sub ((Grid.one S).times hx)

omit [Nonempty A] [∀ (i : I), Nonempty (X i)] [∀ (i : I), Nonempty (Y i)] [∀ (i : I) (j : Fin (k i)), Nonempty (W i j)] in
theorem Cluster.shifted (h : Cluster S T U V L) (g : Fields S T P)
    (hx : Acc G fun i => (P i).price soft (L i).value) :
    Shifted S T U V L soft P :=
  ⟨h.first.sub ((g.left hx).onLeft U),h.last.sub (g.last.onLeft U),h.core⟩


end JointAreaLaws.Shadow
