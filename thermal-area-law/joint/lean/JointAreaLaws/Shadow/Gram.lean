import JointAreaLaws.Shadow.Column

/-! One column of the rank-revealing scan. An accepted column becomes the new leading vector. Its exact residual is bounded away from zero. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Lower Wire
variable {I : Type} {G : Gauge I} {X J : I → Type} [∀ i,Fintype (X i)]
    [∀ i,DecidableEq (X i)] {S : Shape G X} {m : I → ℕ}
    {c : ∀ i,J i → X i → ℂ} {v : ∀ i,J i} {δ : I → ℝ} {L : ∀ i,Scan.Log (J i) (X i)}
    {l : ∀ i,List (J i)} {hc : Calc G.C m} {hs : Small G.w m}

theorem log_length {A B : Type} [Fintype A] [DecidableEq A] {c : B → A → ℂ}
    {δ : ℝ} {l : List B} {L : Scan.Log B A} (h : Scan.Pass c δ l L) : L.length ≤ l.length := by
  induction h with
  | nil => exact le_rfl
  | skip _ _ ih => exact le_trans ih (Nat.le_succ _)
  | take _ _ ih => exact Nat.succ_le_succ ih

theorem complement (hl : ∀ i,(L i).length ≤ m i)
    (h : Grid S (Shape.interval hc hs) (fun i => Scan.frame (m i) (L i))) :
    Grid S S (fun i => Scan.complement (L i)) :=
  ((Grid.one S).sub (h.mul h.adjoint)).congr fun i => by
    rw [Scan.frame_eq (hl i),sub_sub_cancel]

theorem gram (hb : Acc G δ) (hp : ∀ i,0 < δ i)
    (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (h : Grid S (Shape.interval hc hs) (fun i => Scan.frame (m i) (L i)))
    (hg : ∀ i, Scan.Pass (c i) (δ i) (l i) (L i)) (hl : ∀ i,(l i).length ≤ m i)
    (hv : Values S (fun i => c i (v i))) :
    ∃ L' : ∀ i,Scan.Log (J i) (X i),
      (∀ i, Scan.Pass (c i) (δ i) (v i::l i) (L' i)) ∧
      Grid S (Shape.interval hc hs) (fun i => Scan.frame (m i) (L' i)) := by
  let x i := Scan.complement (L i) *ᵥ c i (v i)
  have hx : Values S x := (complement (fun i => (log_length (hg i)).trans (hl i)) h).mulVec hv
  obtain ⟨b,hb',hd⟩ := hx.mass.pivot (fun _ => len_nn _) hb hp hm
  let K i := if b i then Scan.next (c i) (v i) (L i) else L i
  refine ⟨K,?_,?_⟩
  · intro i
    have he := hd i
    unfold K;split
    · rename_i e;rw [if_pos e] at he
      exact .take (hg i) he
    rename_i e;rw [if_neg e] at he
    exact .skip (hg i) he
  apply Values.split hb'
  · let p i := b i = true
    let f := @Subtype.val I p
    have hu (i : Subtype p) : δ (f i) ≤ len (x (f i)) := by
      have he := hd (f i);rw [if_pos (show b (f i) = true from i.property)] at he;exact he
    have hy := (hx.pull f).normalize (b := fun i => δ (f i)) (fun i => hp _) hu (hm.pull f)
    have hw := frame_push (G := G.pull f) (S := S.pull f) (hc := hc.pull f) (hs := hs.reindex f)
      (L := fun i => L (f i)) (h.pull f) (fun i => (v (f i),Scan.unitVec (x (f i)))) hy
    have eq (i : Subtype p) : K i.val = Scan.next (c i.val) (v i.val) (L i.val) :=
      if_pos i.property
    apply Values.congr hw
    intro i j;dsimp only;rw [eq];rfl
  apply Values.congr (h.pull (@Subtype.val I (fun i => b i ≠ true)))
  intro i j;dsimp only;rw [show K i.val = L i.val from if_neg i.property]


end JointAreaLaws.Shadow
