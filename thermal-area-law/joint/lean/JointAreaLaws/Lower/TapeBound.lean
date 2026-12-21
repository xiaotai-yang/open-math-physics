import JointAreaLaws.Lower.Sweeps

/-!
Comparison on a single tape. The idle word has weight l and all other
words weight 1 (per occupation string). A closed tape may allow only a
prefix of the preparation stages. All constants are explicit.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Real Equiv
variable {l m : ℕ} [NeZero l] [NeZero m] {E : Type} [NormedAddCommGroup E]

def index (l : ℕ) [NeZero l] (i : ℕ) : Fin l := ⟨i%l,Nat.mod_lt _ (NeZero.pos _)⟩

theorem index_val {i : ℕ} (h : i < l) : (index l i).val = i := Nat.mod_eq_of_lt h

def endBit (l : ℕ) [NeZero l] := index l (l-1)
@[simp] theorem endBit_val : (endBit l).val = l-1 := index_val (by have := NeZero.pos l; omega)

def effort (f : Bits l → E) (r : ℕ) := flipCost f 0 + hopCost f r

def advanceCost (f : ℕ → Bits l → E) (i : ℕ) :=
  effort (f (i+1)) i + dev (f (i+1) ∘ reset (index l i) false) (f i ∘ reset (index l i) false)
    + flipCost (f i) (index l i)

def prefixCost (f : ℕ → Bits l → E) (n : ℕ) :=
  (∑ i,flipCost (f 0) i) + ∑ i ∈ range n,advanceCost f i

theorem effort_nn (f : Bits l → E) (r : ℕ) : 0 ≤ effort f r :=
  add_nonneg (flip_nn _ _) (hop_nn _ _)

theorem advance_nn (f : ℕ → Bits l → E) (i : ℕ) : 0 ≤ advanceCost f i :=
  add_nonneg (add_nonneg (effort_nn _ _) (dev_nn _ _)) (flip_nn _ _)

theorem prefix_nn (f : ℕ → Bits l → E) (r : ℕ) : 0 ≤ prefixCost f r :=
  add_nonneg (sum_nonneg fun _ _ => flip_nn _ _) (sum_nonneg fun _ _ => advance_nn _ _)

theorem advance_bound (f : ℕ → Bits l → E) (i : ℕ) (hi : i < l) :
    dev (f (i+1)) (f i ∘ push (roll l i)) ≤ 8*l*advanceCost f i := by
  have h := bridge (f (i+1)) (f i) (index l i)
  rw [index_val hi] at h
  have hn : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hle : (i:ℝ) ≤ l := by exact_mod_cast hi.le
  apply h.trans
  unfold advanceCost effort
  have h₁ := flip_nn (f (i+1)) 0
  have h₂ := hop_nn (f (i+1)) i
  have h₃ := flip_nn (f i) (index l i)
  have h₄ := dev_nn (f (i+1) ∘ reset (index l i) false) (f i ∘ reset (index l i) false)
  nlinarith [mul_le_mul_of_nonneg_right hle h₂]

theorem return_prefix [NormedSpace ℝ E] (f : ℕ → Bits l → E) {r n : ℕ} (hr : r ≤ n) (hn : n ≤ l) :
    dev (f r) (fun _ => mean (f 0)) ≤ 16*(l:ℝ)^2*prefixCost f n := by
  have h := dev_relay f (fun i => push (roll l i)) r (mean (f 0))
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hr' : (r:ℝ) ≤ l := by exact_mod_cast hr.trans hn
  have e : (∑ i ∈ range r, dev (f (i+1)) (f i ∘ push (roll l i))) ≤
      8*l*∑ i ∈ range n,advanceCost f i := by
    rw [mul_sum]
    exact (sum_le_sum fun i hi => advance_bound f i
      ((mem_range.mp hi).trans_le (hr.trans hn))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hr)
        (fun _ _ _ => mul_nonneg (by positivity) (advance_nn _ _)))
  have he := idle_dev (f 0)
  have hp := sum_nonneg (s := range n) fun i _ => advance_nn f i
  have hi := sum_nonneg (s := univ) fun i _ => flip_nn (f 0) i
  apply h.trans
  have hh : (r:ℝ)*(∑ i ∈ range r, dev (f (i+1)) (f i ∘ push (roll l i))) ≤
      l*(8*l*∑ i ∈ range n,advanceCost f i) :=
    mul_le_mul hr' e (sum_nonneg fun _ _ => dev_nn _ _) (by positivity)
  unfold prefixCost
  linarith [mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ 8*l^2 by nlinarith) hi]

def transport (U : E → E) (i : Fin m) := if i = 0 then U else id

def passage (U : E → E) (f g : Bits l → E) :=
  dev (f ∘ reset (endBit l) true) (U ∘ g ∘ reset (endBit l) false)

theorem passage_nn (U : E → E) (f g : Bits l → E) : 0 ≤ passage U f g := dev_nn _ _

theorem sweep_bound (f : Bits l → E) (b : Bool) :
    dev f (f ∘ reset (endBit l) b ∘ push (roll l (l-1))) ≤
      4*l*effort f (l-1) := by
  have h := sweep_to f (endBit l) b
  rw [endBit_val] at h
  apply h.trans
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have he : ((l-1:ℕ):ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
  unfold effort
  nlinarith [flip_nn f 0, mul_le_mul_of_nonneg_right he (hop_nn f (l-1))]

omit [NeZero l] in
theorem dev_iso {U : E → E} (hu : Isometry U) (f g : Bits l → E) :
    dev (U ∘ f) (U ∘ g) = dev f g := by
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply, ← dist_eq_norm_sub,hu.dist_eq]

theorem round_bound {U : E → E} (hu : Isometry U) (f g : Bits l → E) :
    dev f (U ∘ g) ≤ 16*l*(effort f (l-1)+passage U f g+effort g (l-1)) := by
  let p := push (roll l (l-1))
  let F := f ∘ reset (endBit l) true
  let G := g ∘ reset (endBit l) false
  have h₁ := dev_triangle f (F ∘ p) (U ∘ g)
  have h₂ := dev_triangle (F ∘ p) ((U ∘ G) ∘ p) (U ∘ g)
  rw [dev_reindex,Function.comp_assoc U G,dev_iso hu,dev_symm (G ∘ p)] at h₂
  have e : dev F (U ∘ G) = passage U f g := rfl
  rw [e] at h₂
  have h₃ : dev f (F ∘ p) ≤ 4*l*effort f (l-1) := sweep_bound f true
  have h₄ : dev g (G ∘ p) ≤ 4*l*effort g (l-1) := sweep_bound g false
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (effort_nn f (l-1)),
    mul_le_mul_of_nonneg_right h1 (passage_nn U f g),passage_nn U f g]

def ringCost (U : E → E) (y : Fin m → Bits l → E) :=
  ∑ i, (effort (y i) (l-1) + passage (transport U i) (y i) (y ((finRotate m).symm i)))

theorem ring_nn (U : E → E) (y : Fin m → Bits l → E) : 0 ≤ ringCost U y :=
  sum_nonneg fun _ _ => add_nonneg (effort_nn _ _) (passage_nn _ _ _)

def around (U : E → E) (y : Fin m → Bits l → E) (i : Fin m) :=
  dev (y i) (transport U i ∘ y ((finRotate m).symm i))

theorem around_sum {U : E → E} (hu : Isometry U) (y : Fin m → Bits l → E) :
    ∑ i, around U y i ≤ 32*l*ringCost U y := by
  calc
    _ ≤ ∑ i, 16*l*(effort (y i) (l-1) + passage (transport U i) (y i) (y ((finRotate m).symm i)) +
        effort (y ((finRotate m).symm i)) (l-1)) := by
      apply sum_le_sum
      intro i _
      apply round_bound
      unfold transport; split
      · exact hu
      · exact isometry_id
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib,Equiv.sum_comp (finRotate m).symm
        (fun i => effort (y i) (l-1)),← ringCost]
      have he : ∑ i,effort (y i) (l-1) ≤ ringCost U y := sum_le_sum fun _ _ =>
        le_add_of_nonneg_right (passage_nn _ _ _)
      linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) l)]

end JointAreaLaws.Lower.Tape
