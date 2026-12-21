import JointAreaLaws.Shadow.Gram
import JointAreaLaws.Scan.Reduce

/-! Polynomial bit evaluation of an entire column scan. The exact chosen frame is a witness for the original two-threshold specification. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Lower Wire
variable {I : Type} {G : Gauge I} {X J B : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (J i)]
    {S : Shape G X} {K : Shape G J} {m d : I → ℕ}
    {c : ∀ i,J i → X i → ℂ} {v : ∀ i,J i} {δ : I → ℝ}

def seen {J : Type} [Fintype J] (e : Code.Order J) (n : ℕ) :=
  ((table e id).take n).reverse

theorem seen_length {J : Type} [Fintype J] (e : Code.Order J) (n : ℕ) :
    (seen e n).length ≤ Fintype.card J := by
  simp [seen,table]

theorem seen_mem {J : Type} [Fintype J] (e : Code.Order J) (j : J) :
    j ∈ seen e (Fintype.card J) := by
  rw [seen,List.mem_reverse,List.take_of_length_le (by exact List.length_ofFn.le)]
  exact List.mem_ofFn.mpr ⟨e j,e.symm_apply_apply _⟩

theorem seen_step {J : Type} [Fintype J] (e : Code.Order J) (n : ℕ) (h : n < Fintype.card J) :
    seen e (n+1) = e.symm ⟨n,h⟩ :: seen e n := by
  have ht : n < (table e id).length := by simpa only [table,List.length_ofFn]
  rw [seen,List.take_succ_eq_append_getElem ht,List.reverse_append]
  simp only [table,List.getElem_ofFn]
  rfl

theorem Grid.col {P : ∀ i,Matrix (X i) (J i) ℂ} (h : Grid S K P) (hv : K.index v) :
    Values S (fun i => (P i).col (v i)) := by
  apply Values.intro
  intro J D f k he hk;exact h.visit he hk (hv.lift he)

def Shape.full (K : Shape G J) := Shape.interval K.known K.small (G := G)

variable [∀ i,DecidableEq (X i)]

def sweep (S : Shape G X) (K : Shape G J) (c : ∀ i,J i → X i → ℂ)
    (δ : I → ℝ) (hp : ∀ i,0 < δ i) :
    Iteration (S.prod K.full) Unit (fun i => Scan.Log (J i) (X i)) where
  n i := Fintype.card (J i)
  count := K.known
  length := K.small
  ok i k x := Scan.Pass (c i) (δ i) (seen (K.e i) k) x
  tag _ _ := ()
  val _ L p := Scan.frame _ L p.1 p.2
  bound _ _ _ _ _ hg :=
    ⟨Size.const _ (), (Moderate.const _ 1).mono fun _ => frame_unit (hg _) (hp _) _ _ _⟩

theorem sweep_action (hb : Acc G δ) (hp : ∀ i,0 < δ i)
    (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (hc : Grid S K (fun i => Matrix.of fun a j => c i j a)) :
    (sweep S K c δ hp).Action := by
  intro H D f k s x he hs hl F U hk hx hn ht hv
  let v (i : H) := (K.e (f i)).symm ⟨k i,hk i⟩
  have hj : (K.lift he).index v :=
    hn.congr fun _ => by simp [Shape.lift,v]
  have hu := ((hc.lift he).col hj).lower hs hl
  have hd := (hb.lift he).lower hs hl
  let V := (S.lift he).atBits hs ((he.small G.digits).mono hl)
  have hx' (i : H) : Scan.Pass (c (f i)) (δ (f i)) (seen (K.e (f i)) (k i)) (x i) := hx i
  obtain ⟨y,hy,hg⟩ := gram (S := V) (v := v) (m := fun i => Fintype.card (J (f i)))
    (hc := he.lift K.known) (hs := K.small.reindex f) hd (fun _ => hp _) (hm.pull f)
    hv hx' (fun _ => seen_length _ _) hu
  refine ⟨y,?_,Soft.of_calc (Calc.const D ()),hg⟩
  intro i
  change Scan.Pass _ _ (seen _ (k i+1)) _
  rw [seen_step _ _ (hk i)]
  exact hy i

theorem sweep_full (hb : Acc G δ) (hp : ∀ i,0 < δ i)
    (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (hc : Grid S K (fun i => Matrix.of fun a j => c i j a)) :
    ∃ L : ∀ i,Scan.Log (J i) (X i),
      (∀ i, Scan.Pass (c i) (δ i) (seen (K.e i) (Fintype.card (J i))) (L i)) ∧
      Grid S K.full (fun i => Scan.frame (Fintype.card (J i)) (L i)) := by
  have he : Grid S K.full (fun i => Scan.frame (J := J i) (Fintype.card (J i)) []) := by
    apply (Grid.zero _ _).congr;intro i;ext;simp [Scan.frame]
  obtain ⟨y,hy,_,hv⟩ := (sweep S K c δ hp).run (fun _ => []) (fun _ => .nil)
    (Soft.of_calc (Calc.const _ ())) he (sweep_action hb hp hm hc)
  exact ⟨y,hy,hv⟩

variable [∀ i,Fintype (B i)] {T : Shape G B}
    {P : ∀ i,J i → Matrix (X i) (B i) ℂ}

theorem scanned (hb : Acc G δ) (hp : ∀ i,0 < δ i)
    (hm : Moderate G.w (fun i => (δ i)⁻¹))
    (hd : Calc G.C d) (hs : Small G.w d)
    (hc : Grid S (K.prod T) (fun i => Matrix.of fun a j => P i j.1 a j.2)) :
    ∃ U : ∀ i,Matrix (X i) (Fin (d i)) ℂ, (∀ i,Scan.Scanned (P i) (δ i) (U i)) ∧
      Grid S (Shape.interval hd hs) U := by
  obtain ⟨L,hL,hg⟩ := sweep_full (K := K.prod T) (c := fun i => Scan.columns (P i)) hb hp hm hc
  refine ⟨_,fun i => ⟨_,L i,seen_mem _,hL i,rfl⟩,?_⟩
  exact frame_keep hd hs (fun i => (log_length (hL i)).trans (seen_length _ _)) hg


end JointAreaLaws.Shadow
