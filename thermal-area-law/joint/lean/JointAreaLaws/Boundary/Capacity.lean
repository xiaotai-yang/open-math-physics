import JointAreaLaws.Boundary.Cost

/-! Bounds for cut products hold uniformly over the locations and actual virtual indices, for both marked scores and complex time evolution. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Process Kernel Loop
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n d : ℕ} [NeZero d]
    {E : Finset I → Energy (I → X × Y × Z)} {P : I → Data d J X Y Z}
    {p : Perm I} {B : I → Op (Z × Y)} {z : ℂ} {r c w u : ℝ}

omit [Fintype I] [Fintype J] [DecidableEq X] [Nonempty X] in
theorem undo (p : Perm I) (s S : Finset I) (hw : 0 < w) (j : J) (a b : I → Double J)
    (T : I → FlagTile J X) :
    broken p S (fixed j) a b (fun i => square w s i (T i)) =
      fun i => ((if i ∈ S then strength w s i (b i).1/w^2 else 1:ℝ):ℂ) •
        masked p s S w j a b T i := by
  funext i;ext l k
  by_cases hi : i ∈ S
  · by_cases hl : l = fixed j
    · subst l
      simp only [masked,broken,square,data,of_apply,Matrix.smul_apply,smul_eq_mul,atLabel,hi,
        if_true,implies_true,fixed]
      rw [show strength w s i true = w^2 from rfl,Complex.ofReal_div]
      field_simp
    simp [masked,broken,hi,hl]
  simp [masked,broken,atLabel,hi,square,data]

theorem Stable.score (h : Stable n p B P E z r c) (ht : ticks n*z.re = 1/2)
    (hw : 0 < w) (hw' : w ≤ 1) (he : Fintype.card I*(r/w) ≤ 1)
    (j : J) (s : Finset I) :
    Capacity p (fun i => square w s i (tables n p B P j i)) (fixed j) ((w^2)⁻¹*(c^3)^2)
      ((exp 2)^2*total w E (upper s)) := by
  intro S a b
  rw [undo p s S hw j a b (tables n p B P j),constants,norm_mul,mul_pow,mul_assoc]
  exact mul_le_mul (charge hw hw' s S b) (h.masked_bound ht hw he j s S a b)
    (norm_nonneg _) (by positivity)

def Regular (p : Perm I) (T : I → Tile J X) (j : J) (t C M : ℝ) :=
  ∀ (S : Finset I) (a b : I → J), sx t (evaluate p (openTile p S j a b T)) ≤ C^S.card*M

theorem Stable.regular (h : Stable n p B P E z r c) (ht : ticks n*z.re ≤ 1/2)
    (hw : 0 < w) (hw' : w ≤ 1) (he : Fintype.card I*(r/w) ≤ 1)
    (hu : total w E univ ≤ exp u * (E ∅).Z) (j : J) :
    Regular p (ordinary n p B P) j (ticks n*z.re) (c^3*w⁻¹)
      (exp (2+u*(ticks n*z.re))*Process.volume (E ∅) (ticks n*z.re)) := by
  intro S a b
  have hh := h.bound j (le_refl S) (fun i => (false,a i)) (fun i => (false,b i))
  rw [open_empty] at hh
  obtain ⟨_,_,_,hc,_⟩ := h.spec
  have hn := zero_le_one.trans h.one
  rw [mul_pow,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (compare h.nn hw hw'
    (mul_nonneg (Nat.cast_nonneg _) hc.time.le) ht he hu S) (by positivity))


end JointAreaLaws.Boundary
