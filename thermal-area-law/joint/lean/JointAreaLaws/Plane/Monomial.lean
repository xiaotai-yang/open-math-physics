import JointAreaLaws.Plane.Parity

/-! A basis permutation with a position-dependent scalar. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Finset
variable {X : Type} [Fintype X] [DecidableEq X]

def mono (p : X → X) (a : X → ℂ) : Op X :=
  Matrix.of fun x y => if p x = y then a x else 0

omit [Fintype X] in
theorem mono_entry (p : X → X) (a : X → ℂ) (x y : X) :
    mono p a x y = if p x = y then a x else 0 := rfl

theorem mono_apply (p : X → X) (a v) (x : X) : (mono p a *ᵥ v) x = a x * v (p x) := by
  simp [mulVec,dotProduct,mono_entry,ite_mul]

theorem mono_mul (p : X → X) (a) (M : Op X) (x y : X) :
    (mono p a * M) x y = a x * M (p x) y := by simp [Matrix.mul_apply,mono_entry,ite_mul]

theorem mono_mul' {p : X → X} (h : Function.Involutive p) (a) (M : Op X) (x y : X) :
    (M * mono p a) x y = M x (p y) * a (p y) := by
  have he (z) : p z = y ↔ z = p y := ⟨fun e => by rw [← e,h],fun e => by rw [e,h]⟩
  simp [Matrix.mul_apply,mono_entry,he,mul_ite]

theorem mono_pair (p q : X → X) (a b) :
    mono p a * mono q b = mono (q ∘ p) (fun x => a x * b (p x)) := by
  ext x y; rw [mono_mul,mono_entry,mono_entry,Function.comp_apply,mul_ite,mul_zero]

omit [Fintype X] in
theorem mono_diag (a : X → ℂ) : mono id a = diagonal a := rfl

omit [Fintype X] in
theorem mono_star {p : X → X} (h : Function.Involutive p)
    {a : X → ℂ} (ha : ∀ x, a (p x) = star (a x)) : (mono p a)ᴴ = mono p a := by
  ext x y
  rw [conjTranspose_apply,mono_entry,mono_entry]
  by_cases e : p x = y
  · subst y;rw [if_pos (h x),ha,star_star,if_pos rfl]
  rw [if_neg e,if_neg (fun ht => e (by rw [← ht,h])),star_zero]

theorem mono_sq {p : X → X} (h : Function.Involutive p)
    {a : X → ℂ} (ha : ∀ x, a x * a (p x) = 1) : mono p a * mono p a = 1 := by
  rw [mono_pair,show p ∘ p = id from funext h,funext ha,mono_diag,diagonal_one]

theorem mono_anti {p q : X → X} {a b : X → ℂ}
    (hp : ∀ x, q (p x) = p (q x))
    (he : ∀ x, a x * b (p x) = -(b x * a (q x))) :
    mono p a * mono q b = -(mono q b * mono p a) := by
  rw [mono_pair,mono_pair]
  ext x y;rw [Matrix.neg_apply,mono_entry,mono_entry,Function.comp_apply,
    Function.comp_apply,hp,he]
  split <;> simp

variable [Nonempty X]

theorem gibbs_comm (E : Energy X) (M : Op X) (h : Commute M E.mat) : Commute M E.gibbs.mat := by
  have he := h.neg_right.exp_right
  rw [← E.boltzmann] at he
  have h' := he.smul_right (E.Z:ℂ)⁻¹
  rwa [smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr E.Z_pos.ne'),one_smul] at h'

end JointAreaLaws.Plane
