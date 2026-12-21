import JointAreaLaws.Shadow.Decision
import JointAreaLaws.Scan.Frame

/-! A guarded normalization and an incremental update of a padded orthogonal frame, including the zero-column case. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Lower Wire
variable {I : Type} {G : Gauge I} {X J : I → Type} [∀ i,Fintype (X i)] {S : Shape G X}
    {x : ∀ i,X i → ℂ} {b : I → ℝ}

theorem Values.mass (h : Values S x) : Acc G fun i => len (x i)^2 := by
  apply (Acc.sum S (fun i j => ‖x i j‖^2) (Near.sq h)).congr
  intro i;rw [len_sq];rfl

theorem Values.normalize (h : Values S x) (hb : ∀ i,0 < b i)
    (hs : ∀ i,b i ≤ len (x i)) (hm : Moderate G.w (fun i => (b i)⁻¹)) :
    Values S (fun i => Scan.unitVec (x i)) := by
  have ht (i) := (hb i).trans_le (hs i)
  have hu : Moderate G.w fun i => |(len (x i))⁻¹| := by
    refine hm.mono fun i => ?_
    rw [abs_of_pos (inv_pos.mpr (ht _))]
    exact inv_anti₀ (hb _) (hs _)
  have hv : Moderate G.w fun i => |(len (x i)^2)⁻¹| :=
    (hu.pow (fun _ => abs_nonneg _) (Small.const _ 2)).mono fun i => by
      simp only [← inv_pow,← abs_pow,le_refl]
  have hl := (h.mass.sqrt (fun i => pow_pos (ht i) _) hv).congr
    (fun i => Real.sqrt_sq (len_nn (x i)))
  have hp : Near G (fun i => ((len (x i):ℂ))⁻¹) :=
    (Near.ofReal (hl.inv (fun i => (ht i).ne') hu)).congr fun _ => Complex.ofReal_inv _
  exact (hp.lift S.keep).mul h

theorem norm_len {X : Type} [Fintype X] (x : X → ℂ) (j : X) : ‖x j‖ ≤ len x := by
  apply le_of_sq_le_sq _ (len_nn _)
  rw [len_sq]
  exact single_le_sum (f := fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem frame_unit {A J : Type} [Fintype A] [DecidableEq A] {δ : ℝ} {c : J → A → ℂ}
    {l : List J} {L : Scan.Log J A} (h : Scan.Pass c δ l L) (hp : 0 < δ) (m : ℕ)
    (a : A) (j : Fin m) : ‖Scan.frame m L a j‖ ≤ 1 := by
  rw [Scan.frame,Matrix.of_apply]
  split
  · exact (norm_len _ _).trans_eq ((h.record hp).unit _ (List.get_mem _ _))
  simp

theorem frame_insert {A J : Type} (m : ℕ) (L : Scan.Log J A) (v : J × (A → ℂ))
    (a : A) (j : Fin m) :
    Scan.frame m (v::L) a j =
      if j.val = 0 then v.2 a else Scan.frame m L a ⟨j.val-1,by omega⟩ := by
  rcases j with ⟨_|j,hj⟩
  · simp [Scan.frame]
  simp [Scan.frame]

variable {m : I → ℕ} {hc : Calc G.C m} {hs : Small G.w m}
    {L : ∀ i,Scan.Log (J i) (X i)}

theorem frame_push (h : Grid S (Shape.interval hc hs) (fun i => Scan.frame (m i) (L i)))
    (v : ∀ i,J i × (X i → ℂ)) (hv : Values S (fun i => (v i).2)) :
    Grid S (Shape.interval hc hs) (fun i => Scan.frame (m i) (v i::L i)) := by
  apply Grid.intro
  intro K D f a j he ha hj
  have ht : Calc D (fun k => (j k).val) := hj
  let u (k : K) : Fin (m (f k)) := ⟨(j k).val-1,by have := (j k).isLt;omega⟩
  have hu : ((Shape.interval (G := G) hc hs).lift he).index u := ht.pred
  apply (Near.ite (ht.eq (Calc.const D 0)) (hv.visit he ha) (h.visit he ha hu)).congr
  intro k;rw [frame_insert];simp only [decide_eq_true_eq];rfl

theorem frame_keep {d : I → ℕ} (hd : Calc G.C d) (hb : Small G.w d)
    (hl : ∀ i,(L i).length ≤ m i)
    (h : Grid S (Shape.interval hc hs) (fun i => Scan.frame (m i) (L i))) :
    Grid S (Shape.interval hd hb) (fun i => Scan.frame (d i) (L i)) := by
  apply Grid.intro
  intro K D f a j he ha hj
  have ht : Calc D (fun k => (j k).val) := hj
  apply Near.cases (ht.lt (he.lift hc))
  · let p k := decide ((j k).val < m (f k)) = true
    let u (k : Subtype p) : Fin (m (f k.val)) := ⟨(j k.val).val,of_decide_eq_true k.property⟩
    exact (h.visit (he.restrict p) (ha.pull Subtype.val) (y := u) (ht.restrict p)).congr
      fun k => by simp [Scan.frame,u]
  refine (Near.zero _).congr ?_
  intro k
  have hh : ¬ (j k.val).val < m (f k.val) := fun g => k.property (decide_eq_true g)
  have he : ¬ (j k.val).val < (L (f k.val)).length := fun g => hh (lt_of_lt_of_le g (hl _))
  simp [Scan.frame,he]


end JointAreaLaws.Shadow
