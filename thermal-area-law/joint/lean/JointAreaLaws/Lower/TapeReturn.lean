import JointAreaLaws.Lower.TapeBound

/-! The winding estimate and the cost of a signed register exchange. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Real Equiv

variable {l m : ℕ} [NeZero l] [NeZero m] {E : Type} [NormedAddCommGroup E]
  {U : E → E} (f : ℕ → Bits l → E) (y : Fin m → Bits l → E)

def linkCost :=
  dev (y 0 ∘ reset (endBit l) true) (f l ∘ reset (endBit l) true)

def fullCost (U : E → E) (f : ℕ → Bits l → E) (y : Fin m → Bits l → E) :=
  prefixCost f l + ringCost U y + linkCost f y

theorem link_nn : 0 ≤ linkCost f y := dev_nn _ _

theorem full_nn : 0 ≤ fullCost U f y :=
  add_nonneg (add_nonneg (prefix_nn _ _) (ring_nn _ _)) (link_nn _ _)

theorem full_ge_prefix : prefixCost f l ≤ fullCost U f y :=
  (le_add_of_nonneg_right (ring_nn _ _)).trans (le_add_of_nonneg_right (link_nn _ _))

theorem full_ge_ring : ringCost U y ≤ fullCost U f y :=
  (le_add_of_nonneg_left (prefix_nn _ _)).trans (le_add_of_nonneg_right (link_nn _ _))

theorem full_ge_link : linkCost f y ≤ fullCost U f y :=
  le_add_of_nonneg_left (add_nonneg (prefix_nn _ _) (ring_nn _ _))

theorem effort_le (i : Fin m) : effort (y i) (l-1) ≤ ringCost U y := by
  refine (le_add_of_nonneg_right (passage_nn (transport U i) (y i)
    (y ((finRotate m).symm i)))).trans ?_
  exact single_le_sum (f := fun i => effort (y i) (l-1) +
    passage (transport U i) (y i) (y ((finRotate m).symm i)))
    (fun _ _ => add_nonneg (effort_nn _ _) (passage_nn _ _ _)) (mem_univ i)

theorem ring_distance (hu : Isometry U) (hml : m ≤ l) (q : Fin m) :
    dev (y q) (y 0) ≤ 32*(l:ℝ)^2 * ringCost U y := by
  let z := fun i : ℕ => y (index m i)
  have he (i : ℕ) (hi : i < q.val) : dev (z i) (z (i+1)) = around U y (index m (i+1)) := by
    have ht : (index m (i+1)).val = i+1 := index_val (by omega)
    have hn : index m (i+1) ≠ 0 := fun h => by rw [h,Fin.val_zero] at ht;omega
    have h₁ : (finRotate m).symm (index m (i+1)) = index m i :=
      Fin.ext (by rw [coe_finRotate_symm_of_ne_zero hn,ht,index_val (by omega)];omega)
    rw [around,transport,if_neg hn,h₁,dev_symm];rfl
  have hsum : ∑ i ∈ range q.val, dev (z i) (z (i+1)) ≤ ∑ i, around U y i := by
    rw [sum_congr rfl (fun i hi => he i (mem_range.mp hi))]
    let t := fun i => index m (i+1)
    have inj : Set.InjOn t (↑(range q.val) : Set ℕ) := by
      intro i hi j hj e
      have h := congrArg Fin.val e
      change i ∈ range q.val at hi
      change j ∈ range q.val at hj
      rw [mem_range] at hi hj
      unfold t at h
      rw [index_val (by omega), index_val (by omega)] at h
      omega
    rw [← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => dev_nn _ _
  have h := dev_sum (n := q.val) z
  have h0 : z 0 = y 0 := by unfold z; congr 1
  have hq : z q.val = y q := congrArg y (Fin.ext (index_val q.isLt))
  rw [h0,hq,dev_symm] at h
  refine h.trans ((mul_le_mul (show (q.val:ℝ) ≤ l by exact_mod_cast q.isLt.le.trans hml)
    (hsum.trans (around_sum hu y)) (sum_nonneg fun _ _ => dev_nn _ _) (by positivity)).trans_eq ?_)
  ring

variable [NormedSpace ℝ E]

def anchor := fun _ : Bits l => mean (f 0)

theorem anchor_zero : dev (y 0) (anchor f) ≤ 128*(l:ℝ)^2*fullCost U f y := by
  let p := push (roll l (l-1))
  let F := f l ∘ reset (endBit l) true
  let Y := y 0 ∘ reset (endBit l) true
  have h₁ := dev_triangle (y 0) (Y ∘ p) (anchor f)
  have h₂ := dev_triangle (Y ∘ p) (F ∘ p) (anchor f)
  have e : dev (F ∘ p) (anchor f) ≤ 2 * dev (f l) (anchor f) := by
    have ht := reset_image (f l) (anchor f) (endBit l) true
    exact (dev_reindex p F (anchor f)).trans_le ht
  rw [dev_reindex] at h₂
  have h₃ : dev (f l) (anchor f) ≤ 16*(l:ℝ)^2 * prefixCost f l :=
    return_prefix f le_rfl le_rfl
  have h₄ : dev (y 0) (Y ∘ p) ≤ 4*l*ringCost U y :=
    (sweep_bound (y 0) true).trans (mul_le_mul_of_nonneg_left (effort_le y 0) (by positivity))
  have h₅ : dev Y F = linkCost f y := rfl
  have hl : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hp := mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ l^2 by nlinarith) (ring_nn U y)
  have hn := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ l^2 by nlinarith) (link_nn f y)
  unfold fullCost
  linarith [show 0 ≤ (l:ℝ)^2*prefixCost f l by have := prefix_nn f l; positivity,
    show 0 ≤ (l:ℝ)^2*ringCost U y by have := ring_nn U y; positivity,
    show 0 ≤ (l:ℝ)^2*linkCost f y by have := link_nn f y; positivity]

theorem return_ring (hu : Isometry U) (hml : m ≤ l) (q : Fin m) :
    dev (y q) (anchor f) ≤ 320*(l:ℝ)^2*fullCost U f y := by
  have h₁ := (ring_distance y hu hml q).trans (mul_le_mul_of_nonneg_left
    (full_ge_ring f y) (by positivity))
  linarith [dev_triangle (y q) (y 0) (anchor f),anchor_zero (U := U) f y]

theorem signed_cost (hu : Isometry U) (hml : m ≤ l) :
    (Fintype.card (Bits l):ℝ) * ‖mean (f 0) - U (mean (f 0))‖^2 ≤
      1800*(l:ℝ)^2*fullCost U f y := by
  let i := (finRotate m).symm 0
  have h := dev_triangle (anchor f) (y 0) (U ∘ anchor f)
  have h' := dev_triangle (y 0) (U ∘ y i) (U ∘ anchor f)
  rw [dev_iso hu] at h'
  have e : dev (y 0) (U ∘ y i) = around U y 0 := by simp [around,transport,i]
  rw [e] at h'
  have he := (single_le_sum (f := around U y) (fun _ _ => dev_nn _ _) (mem_univ 0)).trans
    (around_sum hu y)
  have hp : 0 ≤ fullCost U f y := full_nn f y
  have hle : ((l:ℝ)*ringCost U y) ≤ l^2 * fullCost U f y := by
    have hl : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
    exact mul_le_mul (by nlinarith) (full_ge_ring f y) (ring_nn _ _) (sq_nonneg _)
  have hm : dev (anchor f) (U ∘ anchor f) =
      (Fintype.card (Bits l):ℝ)*‖mean (f 0)-U (mean (f 0))‖^2 := by
    simp [dev,anchor]
  rw [hm,dev_symm (anchor f)] at h
  linarith [anchor_zero (U := U) f y,return_ring f y hu hml i,
    show 0 ≤ (l:ℝ)^2 * fullCost U f y by positivity]

end JointAreaLaws.Lower.Tape
