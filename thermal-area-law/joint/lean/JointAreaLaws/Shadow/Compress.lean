import JointAreaLaws.Shadow.Archive

/-! Dyadic compression with certified bit decisions. The witness includes both complete histories and the compressed central operator. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I : Type} {G : Gauge I} {X : I → Type} [∀ i,Fintype (X i)] {S : Shape G X}
    {n d k : I → ℕ} {T : ∀ i,ℕ → Scan.Level (d i)} {M : ∀ i,Scan.Small (d i) (X i)}
    {δ b : I → ℝ} {hn : Calc G.C n} {hn' : Small G.w n}
    {hd : Calc G.C d} {hd' : Small G.w d}

theorem advance (hδ : Acc G δ) (hp : ∀ i,0 < δ i)
    (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (hk : Calc G.C k) (ht : ∀ i,Checked (M i) (T i) (δ i) (k i))
    (ha : Available (Shape.interval hn hn') (Shape.interval hd hd') S
      (fun i => Scan.values (M i) (T i) (k i)) T) :
    ∃ R : ∀ i,ℕ → Scan.Level (d i), (∀ i,Checked (M i) (R i) (δ i) (k i+1)) ∧
      Available (Shape.interval hn hn') (Shape.interval hd hd') S
        (fun i => Scan.values (M i) (R i) (k i+1)) R := by
  have h := ha.values.join ha.values
  obtain ⟨L,hl,hL⟩ := h.scanLeft hδ hp hm hd hd'
  obtain ⟨R,hr,hR⟩ := h.scanRight hδ hp hm hd hd'
  let U i := insert (T i) (k i) (L i) (R i)
  refine ⟨U,fun i => (ht i).step (hl i) (hr i),?_,ha.left.write hk hL,ha.right.write hk hR⟩
  exact (h.push hL.adjoint hR.adjoint).congr fun i => (values_next _ _ _ _ _).symm

theorem compressor_action
    (hδ : Acc G δ) (hp : ∀ i,0 < δ i) (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (hb : Moderate G.w (fun i => |b i|)) (h : ∀ i,Controlled (M i) (n i) (δ i) (b i)) :
    (compressor (Shape.interval hn hn') (Shape.interval hd hd') S M hp hb h).Action := by
  intro J D f k p x he hc hs H V hk hx ht _ hv
  let U := (S.lift he).atBits hc ((he.small G.digits).mono hs)
  let N := Shape.interval (G := H) (he.lift hn) (hn'.reindex f)
  let F := Shape.interval (G := H) (he.lift hd) (hd'.reindex f)
  let T j := (x j).2
  have ht' : Available N F U
      (fun j => Scan.values (M (f j)) (T j) (k j)) T := by
    apply Available.load
    have heq : (fun j => k j) = (fun j => (x j).1) := funext fun j => (hx j).1.symm
    rw [show k = (fun j => (x j).1) from heq]
    exact hv
  obtain ⟨R,hr,hu⟩ := advance (G := H) (S := U) (T := T) (M := fun j => M (f j))
    (hn := he.lift hn) (hn' := hn'.reindex f) (hd := he.lift hd) (hd' := hd'.reindex f)
    ((hδ.lift he).lower hc hs) (fun _ => hp _) (hm.pull f) ht (fun j => (hx j).2) ht'
  exact ⟨fun j => (k j+1,R j),fun j => ⟨rfl,hr j⟩,Soft.of_calc (Calc.const _ ()),hu.save⟩

theorem compress (hn : Calc G.C n) (hn' : Small G.w n)
    (hδ : Acc G δ) (hp : ∀ i,0 < δ i) (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (hb : Moderate G.w (fun i => |b i|)) (h : ∀ i,Controlled (M i) (n i) (δ i) (b i))
    (hv : Cube (Shape.interval hd hd') (Shape.interval hd hd') S M) :
    ∃ T : ∀ i,ℕ → Scan.Level (d i),
      (∀ i, Scan.Valid (M i) (T i) (δ i) (n i)) ∧
      Available (Shape.interval hn hn') (Shape.interval hd hd') S
        (fun i => Scan.values (M i) (T i) (n i)) T := by
  let N := Shape.interval (G := G) hn hn'
  let F := Shape.interval (G := G) hd hd'
  let A := compressor N F S M hp hb h
  let x (i : I) := (0,fun _ : ℕ => blank (d i))
  have hx (i) : A.ok i 0 (x i) := ⟨rfl,(fun _ h => False.elim (Nat.not_lt_zero _ h)),fun _ _ => rfl⟩
  have he : Available N F S M (fun i => (x i).2) := ⟨hv,Stored.empty _ _,Stored.empty _ _⟩
  obtain ⟨y,hy,_,hg⟩ := A.run x hx (Soft.of_calc (Calc.const _ ())) he.save
    (compressor_action hδ hp hm hb h)
  refine ⟨fun i => (y i).2,fun i => (hy i).2.1,?_⟩
  apply Available.load
  have hn'' : n = fun i => (y i).1 := funext fun i => (hy i).1.symm
  exact Values.congr hg (by
    intro i j
    change file _ (Scan.values _ _ (y i).1) _ _ = file _ (Scan.values _ _ (n i)) _ _
    rw [← congrFun hn'' i])


end JointAreaLaws.Shadow
