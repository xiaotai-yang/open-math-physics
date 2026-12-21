import JointAreaLaws.Shadow.Interim

/-! A bounded workspace for the dyadic core algorithm, including the two sequences of merge maps needed by the buffers. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X : I → Type} [∀ i,Fintype (X i)]
    {n d k : I → ℕ} {N : Shape G (fun i => Fin (n i))} {F : Shape G (fun i => Fin (d i))}
    {S : Shape G X} {T : ∀ i,ℕ → Scan.Level (d i)} {M : ∀ i,Scan.Small (d i) (X i)}
    {δ b : I → ℝ}

abbrev File (n d : ℕ) (X : Type) :=
  (Scan.PairIndex d × X × X) ⊕ (Archive n d ⊕ Archive n d)

def Shape.file (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i)))
    (S : Shape G X) : Shape G (fun i => File (n i) (d i) (X i)) :=
  (F.cube F S).sum ((N.archive F).sum (N.archive F))

def file {X : Type} {d : ℕ} (n : ℕ) (M : Scan.Small d X) (T : ℕ → Scan.Level d) :
    File n d X → ℂ :=
  both (vector M) (both (entry fun i => (T i).left) (entry fun i => (T i).right))

structure Available (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i)))
    (S : Shape G X) (M : ∀ i,Scan.Small (d i) (X i)) (T : ∀ i,ℕ → Scan.Level (d i)) : Prop where
  values : Cube F F S M
  left : Stored N F fun i k => (T i k).left
  right : Stored N F fun i k => (T i k).right

theorem Available.save (h : Available N F S M T) :
    Values (N.file F S) (fun i => file (n i) (M i) (T i)) :=
  Values.both (S := F.cube F S) (a := fun i => vector (M i)) h.values
    (Values.both (S := N.archive F) (T := N.archive F)
      (a := fun i => entry fun j => (T i j).left) (b := fun i => entry fun j => (T i j).right)
      h.left h.right)

theorem Available.load (h : Values (N.file F S) (fun i => file (n i) (M i) (T i))) :
    Available N F S M T := by
  let a (i : I) := entry (n := n i) fun j => (T i j).left
  let b (i : I) := entry (n := n i) fun j => (T i j).right
  let H := N.archive F
  have hh : Values ((F.cube F S).sum (H.sum H))
      (fun i => both (vector (M i)) (both (a i) (b i))) := h
  have he : Values (H.sum H) (fun i => both (a i) (b i)) := hh.right
  exact ⟨hh.left,he.left,he.right⟩

theorem file_bound {X : Type} [Fintype X] {d n k : ℕ} {δ b : ℝ} {P : Scan.Small d X}
    {T : ℕ → Scan.Level d} (hp : 0 < δ) (h : Controlled P n δ b) (hk : k ≤ n)
    (ht : Checked P T δ k) (j : File n d X) :
    ‖file n (Scan.values P T k) T j‖ ≤ |b|+1 := by
  rcases j with a|a|a
  · exact ((h k hk T ht.1 a).trans (le_abs_self _)).trans (by linarith)
  · exact (ht.bounds hp a.1 a.2.1 a.2.2).1.trans (le_add_of_nonneg_left (abs_nonneg _))
  exact (ht.bounds hp a.1 a.2.1 a.2.2).2.trans (le_add_of_nonneg_left (abs_nonneg _))

def compressor (N : Shape G (fun i => Fin (n i))) (F : Shape G (fun i => Fin (d i)))
    (S : Shape G X) (M : ∀ i,Scan.Small (d i) (X i))
    (hp : ∀ i,0 < δ i) (hb : Moderate G.w (fun i => |b i|))
    (h : ∀ i,Controlled (M i) (n i) (δ i) (b i)) :
    Iteration (N.file F S) Unit (fun i => ℕ × (ℕ → Scan.Level (d i))) where
  n := n
  count := N.known.congr fun _ => Fintype.card_fin _
  length := N.small.mono fun _ => (Fintype.card_fin _).symm.le
  ok i k T := T.1 = k ∧ Checked (M i) T.2 (δ i) k
  tag _ _ := ()
  val i kT := file (n i) (Scan.values (M i) kT.2 kT.1) kT.2
  bound := by
    intro J f k y hk hy
    refine ⟨Size.const _ (),?_⟩
    exact ((hb.add (Moderate.const _ 1)).pull
      (fun j : Σ l : J,File (n (f l)) (d (f l)) (X (f l)) => f j.1)).mono fun j => by
        dsimp only;rw [(hy j.1).1];exact file_bound (hp _) (h _) (hk j.1) (hy j.1).2 j.2


end JointAreaLaws.Shadow
