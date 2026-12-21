import JointAreaLaws.Search.Fields

/-! Solving the two-window subproblem with finite score queries. The search never needs normalized eigenvectors as input. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch Cells
variable {X Y A B : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty Y] in
theorem restrict_norm (f : X → Y) (hf : Function.Injective f) (A : Op Y) :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  let J : Matrix Y X ℂ := (1:Op Y).submatrix id f
  have he (M : Op Y) : Jᴴ*M*J = M.submatrix f f := by
    unfold J
    rw [conjTranspose_submatrix,conjTranspose_one]
    ext i j;simp [Matrix.mul_apply,one_apply,ite_mul,mul_ite]
  have hi : Jᴴ * J = 1 := by
    have h := he 1
    rw [Matrix.mul_one] at h
    rw [h];ext i j;simp [one_apply,hf.eq_iff]
  have hn := opNorm_conjTranspose_mul_self J
  rw [hi,opNorm_one] at hn
  rw [← he]
  apply (opNorm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)).trans_eq
  rw [opNorm_conjTranspose,mul_right_comm,← hn,one_mul];rfl

omit [Nonempty Y] in
theorem first_bound (M : Op X) (N : Op Y) {y : Y} (h : N y y = 0) : ‖M‖ ≤ ‖combine M N‖ := by
  have he : (combine M N).submatrix (fun i => (i,y)) (fun i => (i,y)) = M := by
    ext;exact anchors_left _ _ _ h _ _
  exact le_trans (le_of_eq (congrArg norm he.symm)) (restrict_norm _ (fun _ _ k => (Prod.mk.inj k).1) _)

omit [Nonempty X] in
theorem other_bound (M : Op X) (N : Op Y) {x : X} (h : M x x = 0) : ‖N‖ ≤ ‖combine M N‖ := by
  have he : (combine M N).submatrix (fun i => (x,i)) (fun i => (x,i)) = N := by
    ext;exact anchors_right _ _ _ h _ _
  exact le_trans (le_of_eq (congrArg norm he.symm)) (restrict_norm _ (fun _ _ k => (Prod.mk.inj k).2) _)

omit [Fintype X] [DecidableEq X] [Nonempty X] in
theorem diag_real {P : Op X} (h : P.IsHermitian) (x : X) : ((P x x).re:ℂ) = P x x := by
  have he := diag_star h x
  rw [Complex.star_def] at he
  have hh := Complex.add_conj (P x x)
  rw [he] at hh
  apply Complex.ext
  · simp
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  rw [Complex.ofReal_im];linarith

theorem loss_invariant {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {L : Op (A × T)} {R : Op (B × T)} {U : Op T}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hu : U.IsHermitian) (c : ℝ) :
    loss L R (U-(c:ℂ) • 1) = loss L R U := by
  unfold loss
  rw [show couple L (U-(c:ℂ) • 1) = couple L U - (c:ℂ) • 1 by
        rw [couple,couple,map_sub,map_smul,map_one,add_sub_assoc],
      show couple R (-(U-(c:ℂ) • 1)) = couple R (-U) - ((-c:ℝ):ℂ) • 1 by
        rw [couple,couple,map_neg,map_sub,map_smul,map_one,map_neg,Complex.ofReal_neg,neg_smul]
        abel,shift (couple_h hl hu),shift (couple_h hr hu.neg)]
  ring

omit [Nonempty X] [Nonempty Y] in
theorem combine_h {P : Op X} {Q : Op Y} (hp : P.IsHermitian) (hq : Q.IsHermitian) :
    (combine P Q).IsHermitian := (embed_hermitian _ hp).add (embed_hermitian _ hq)

variable {L : Op (A × X × Y)} {R : Op (B × X × Y)}

theorem loss_trim (hl : L.IsHermitian) (hr : R.IsHermitian)
    {P : Op X} {Q : Op Y} (hp : P.IsHermitian) (hq : Q.IsHermitian) (x : X) (y : Y) :
    loss L R (combine (trim x P) (trim y Q)) = loss L R (combine P Q) := by
  rw [← loss_invariant hl hr (combine_h hp hq) ((P x x).re+(Q y y).re)]
  congr 1
  simp only [combine,trim,map_sub,map_smul,map_one,Complex.ofReal_add,diag_real hp,diag_real hq,add_smul]
  abel

def windowL (x : X) (h : ℝ) (v : Counts (Axis X Y)) :=
  (basic x).point h (v ∘ Sum.inl)
def windowR (y : Y) (h : ℝ) (v : Counts (Axis X Y)) :=
  (basic y).point h (v ∘ Sum.inr)

theorem sizes (x : X) (y : Y) (h : ℝ) (v : Counts (Axis X Y)) {b : ℝ}
    (hb : ‖(two x y).point h v‖ ≤ b) :
    ‖windowL x h v‖ ≤ b ∧ ‖windowR y h v‖ ≤ b := by
  rw [two_point] at hb
  exact ⟨(first_bound _ _ ((basic y).anchor _ _)).trans hb,
    (other_bound _ _ ((basic x).anchor _ _)).trans hb⟩

def NearScore (L : Op (A × X × Y)) (R : Op (B × X × Y))
    (x : X) (y : Y) (h b : ℝ) (s : Counts (Axis X Y) → ℤ) :=
  ∀ v,‖windowL x h v‖ ≤ b → ‖windowR y h v‖ ≤ b →
    |loss L R (combine (windowL x h v) (windowR y h v)) - h^2*s v| ≤ h^2

theorem optimize (hl : L.IsHermitian) (hr : R.IsHermitian)
    (D : Energy A) (G : Energy B) (x : X) (y : Y)
    (idx : List (Axis X Y)) (hi : ∀ i,i ∈ idx) {h b : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hb : radius L R D G ≤ b)
    (hstep : Fintype.card (Axis X Y)*(2*(6*b)*((2+6)*h)) ≤ 1)
    {n : ℕ} (hn : b < n*h^2)
    (s : Counts (Axis X Y) → ℤ) (hs : NearScore L R x y h (2*b+1) s)
    {P : Op X} {Q : Op Y} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (hp' : ‖P‖ ≤ b) (hq' : ‖Q‖ ≤ b) :
    let v := (minimizes idx s n).1
    ‖windowL x h v‖ ≤ 2*b ∧ ‖windowR y h v‖ ≤ 2*b ∧
      loss L R (combine (windowL x h v) (windowR y h v)) ≤ loss L R (combine P Q) + 1 := by
  have hj := represent _ _ x y (trim_adj hp x) (trim_adj hq y) (pinned _ _) (pinned _ _)
  have hc : ‖combine (trim x P) (trim y Q)‖ + 2*radius L R D G ≤ 6*b := by
    linarith [norm_combine (trim x P) (trim y Q),trim_norm P x,trim_norm Q y]
  have hf (v) (hv : ‖(two x y).point h v‖ ≤ 2*radius L R D G+1) :
      |(two x y).objective L R h v - h^2*s v| ≤ h^2 := by
    obtain ⟨hu,hw⟩ := sizes x y h v (hv.trans (by linarith : 2*radius L R D G+1 ≤ 2*b+1))
    rw [Mesh.objective,two_point]
    exact hs _ hu hw
  obtain ⟨ht,he⟩ := local_search hl hr D G hi hh hh'
    (combine_h (trim_adj hp x) (trim_adj hq y)) hj hc hstep (hb.trans_lt hn) s hf
  rw [Mesh.objective,two_point,loss_trim hl hr hp hq x y] at he
  have hu := sizes x y h _ (ht.trans (by linarith : 2*radius L R D G ≤ 2*b))
  exact ⟨hu.1,hu.2,he⟩


end JointAreaLaws.Search
