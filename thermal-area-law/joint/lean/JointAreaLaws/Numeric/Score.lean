import JointAreaLaws.Numeric.Leaf
import JointAreaLaws.Port.Local

/-! Relative error for an actual integer contraction, with an explicit allowance for numerical rounding in addition to analytical approximation. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Boundary Kernel Process Port Loop
variable {m n d p q h : ℕ} [NeZero d]
    {J X Y Z : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {E : Finset (Fin m) → Energy (Fin m → X × Y × Z)}
    {P : Fin m → Data d J X Y Z} {B : Fin m → Op (Z × Y)}
    {z : ℂ} {r c w x v ε δ : ℝ}

def scores (n : ℕ) (B : Fin m → Op (Z × Y)) (P : Fin m → Data d J X Y Z)
    (j : J) (s : Finset (Fin m)) (hw : 0 < w) (hw' : w ≤ 1) (i : Fin m) : Source (Double J) :=
  ⟨Port.mask w s i,data (tables n (finRotate m) B P j i),mask_bound hw hw' s i⟩

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem score_eq (n : ℕ) (B : Fin m → Op (Z × Y)) (P : Fin m → Data d J X Y Z)
    (j : J) (s : Finset (Fin m)) (hw : 0 < w) (hw' : w ≤ 1) (i : Fin m) :
    (scores n B P j s hw hw' i).matrix = square w s i (tables n (finRotate m) B P j i) :=
  (square_eq _ _ _ _).symm

theorem score_leaf (hs : ∀ i,Safe n (P i) c)
    (j : J) (s : Finset (Fin m)) (hw : 0 < w) (hw' : w ≤ 1) (i : Fin m)
    (hb : ‖B i‖ ≤ exp v) (hx : ‖1-B i‖ ≤ x) (hx' : x ≤ 1/2)
    (hu : Fintype.card (X × Z × Y)*(c^3 * exp (ticks n*v))^2 ≤ 2^h)
    (hd : exp (4*ticks n*x) ≤ 2^h)
    (D : Matrix (Double J) (Double J) Digit)
    (he : ∀ a b,‖((Fixed D (3*h)).value-square w s i (tables n (finRotate m) B P j i)) a b‖ ≤
      4/2^(3*h)) :
    Estimate (scores n B P j s hw hw' i) h D := by
  refine ⟨?_,⟨Boundary.fixed j,Boundary.fixed j,?_⟩,by rwa [score_eq]⟩
  · intro a b
    rw [score_eq]
    change ‖Port.mask w s i a * data (tables n (finRotate m) B P j i) a b‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_bound hw hw' _ _ _)).trans
      ((square_norm (hs i) (hs (finRotate m i)) hb j a b).trans hu)
  exact (idle_lower n (finRotate m) P j i hx hx').trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem score_bound (hm : 0 < m) {x η : ℝ} {G : Fin m → Energy (X × Y × Z)}
    (h : Process.Circuit (buffer X (pairGates (finRotate m) B)) G E z (ticks n) x η)
    (hh : ticks n*η ≤ 1) (hv' : ∀ i,Realized n (P i) (G i) z r)
    (hr0 : 0 ≤ r) (hc0 : 1 ≤ c) (safe : ∀ i, Safe n (P i) c)
    (ht : ticks n*z.re = 1/2) (hw : 0 < w) (hw' : w ≤ 1)
    (he : Fintype.card (Fin m)*(r/w) ≤ 1) (j : J) (s : Finset (Fin m))
    (ha : overhead m r (ticks n*η) w ≤ ε)
    {Q : Block (Double J)} (hQ : Tree p q (List.ofFn (scores n B P j s hw hw')) Q) (hp : 0 < p)
    (hd : Tree.growth (Double J) ((w^2)⁻¹*(c^3)^2) p m ≤ δ) (hd' : δ ≤ 1/2) :
    |(trace Q.value).re - Process.total w E (upper s)| ≤
      (ε^2+2*ε+2*δ*(exp 2)^2)*Process.total w E (upper s) := by
  letI : Nonempty J := ⟨j⟩
  have hS : Stable n (finRotate m) B P E z r c := ⟨hr0,hc0,safe,x,η,G,h,hh,hv'⟩
  have hc : 1 ≤ (w^2)⁻¹*(c^3)^2 :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (by positivity : 0 < w^2)).mpr
      (pow_le_one₀ hw.le hw')) (one_le_pow₀ (one_le_pow₀ hS.one))
  have hz := total_pos hw E (R := upper s) ⟨s,by simp [upper]⟩
  have hl := Tree.linear hm _ hQ hp hc (mul_nonneg (sq_nonneg _) hz.le)
    (guarded hS ht hw he j s) hd hd'
  have hv := (Complex.abs_re_le_norm _).trans hl
  rw [Complex.sub_re] at hv
  simp only [score_eq] at hv
  rw [← score_product hm] at hv
  have ho : overhead (Fintype.card (Fin m)) r (ticks n*η) w ≤ ε := by
    rw [Fintype.card_fin]
    exact ha
  unfold Realized at hv'
  choose F hF hf using hv'
  have hh' : Data.flagOp n (finRotate m) B P j = branch (buffer X (pairGates (finRotate m) B)) F :=
    funext (Data.flag_eq _ _ hF j)
  have hr := h.flag_weight ht (upward s) hw hS.nn ho (fun _ _ i _ => hf i)
  rw [Channel.score,hh'] at hv
  refine (abs_sub_le _ _ _).trans ((add_le_add hv hr).trans_eq ?_)
  ring


end JointAreaLaws.Numeric
