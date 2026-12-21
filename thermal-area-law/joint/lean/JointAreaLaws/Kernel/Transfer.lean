import JointAreaLaws.Kernel.Test

/-! The common network interior bounds all compressed minors. The time-history alphabet may be arbitrarily large. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y ι I : Type} [Fintype A] [Fintype B] [Fintype ι]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

def layers (P : Family A B X Y W ι) (x y : Space X Y W) (i : Fin k) :=
  Matrix.of fun s t => P.mid i s t (x.2 i) (y.2 i)

def leftEdge (P : Family A B X Y W ι) (x y : Space X Y W) (l : A → ℝ) (U : Matrix A I ℂ) :=
  Matrix.of fun i s => ∑ a,star (U a i)*(l a:ℂ)*P.left a s x.1.1 y.1.1

def rightEdge (P : Family A B X Y W ι) (x y : Space X Y W) (r : B → ℝ) (V : Matrix B I ℂ) :=
  Matrix.of fun t j => ∑ b,V b j*(r b:ℂ)*P.right b t x.1.2 y.1.2

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [(i : Fin k) → Fintype (W i)] [(i : Fin k) → DecidableEq (W i)] in
theorem formula (P : Family A B X Y W ι) (x y : Space X Y W)
    (l : A → ℝ) (r : B → ℝ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) :
    Uᴴ * sheet (scale (fun a b => (P.net a b).eval) l r) x y * V =
      transfer (leftEdge P x y l U) (layers P x y) (rightEdge P x y r V) := by
  ext i j
  rw [transfer_apply]
  simp only [Matrix.mul_apply,conjTranspose_apply,sheet,scale,Net.eval,Matrix.smul_apply,
    Matrix.sum_apply,of_apply,smul_eq_mul,Net.term,Family.net,word,leftEdge,rightEdge,layers]
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun _ _ => ?_
  ring

variable [Nonempty A] [Nonempty B] {M : Table A B (Space X Y W)} {t p q : ℝ}

theorem Cost.thin (h : Cost M t) {l : A → ℝ} {r : B → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : ∑ a,l a^2 ≤ p^2) (hr : ∑ b,r b^2 ≤ q^2)
    (x y : Space X Y W) {m : ℕ} (hm : 0 < m) :
    Thin (sheet (scale M l r) x y) m (p*q*exp t / √(m:ℝ)^k) := by
  classical
  obtain ⟨ι,hi,P,u,v,w,hu,hv,hp',he⟩ := h
  have heq : (fun a b => (P.net a b).eval) = M :=
    funext fun a => funext fun b => (he a b).2
  intro I _ _ hI U V hU hV
  letI : Nonempty I := Fintype.card_pos_iff.mp (hI.symm ▸ hm)
  rw [← heq,formula,← hI]
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  have hw := (he a₀ b₀).1.nonneg
  apply le_trans (weighted_transfer _ _ _ w (mul_nonneg hp hu) (mul_nonneg hq hv) ?_ ?_ ?_)
  · apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) (Net.weightCost_nonneg w))
      (by positivity))
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_mul_mul_comm p u q v,mul_assoc (p*q)]
    exact mul_le_mul_of_nonneg_left hp' (by positivity)
  · intro i s
    rw [leftEdge,of_apply,mul_assoc]
    refine end_entry hp hl (u := star (fun a => U a i)) (by rw [len_star];exact hU _)
      (fun a => P.left a s x.1.1 y.1.1) (fun a => (entry_le_norm _ _ _).trans ?_)
      (mul_nonneg hu (hw _ _))
    exact (he a b₀).1.left s |>.trans' (sx_zero _).ge
  · intro s j
    rw [rightEdge,of_apply,mul_assoc]
    refine end_entry hq hr (hV j) (fun b => P.right b s x.1.2 y.1.2)
      (fun b => (entry_le_norm _ _ _).trans ?_) (mul_nonneg hv (hw _ _))
    exact (he a₀ b).1.right s |>.trans' (sx_zero _).ge
  · intro i s j
    exact (entry_le_norm (P.mid i s j) (x.2 i) (y.2 i)).trans ((he a₀ b₀).1.middle i s j)


end JointAreaLaws.Kernel
