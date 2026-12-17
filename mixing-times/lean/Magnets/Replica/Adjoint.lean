import Magnets.Replica.Bits

/-! # Local orientation under adjoint and transpose -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee

lemma pos.flip_star {t : ℝ} {x : V} (h : pos t x) : pos (-t) (star x) := by
  have e : area (star x) = -area x := by
    simp [area,Complex.mul_im]; ring
  rwa [pos,e,neg_mul_neg]

lemma Pure.adj {t : ℝ} {A : Op Bool} (p : Pure t A) : Pure t Aᴴ := by
  obtain ⟨x,y,h,k,rfl⟩ := p
  exact ⟨_,_,k.flip_star,by simpa using h.flip_star,conjTranspose_vecMulVec _ _⟩

lemma Pure.turn {t : ℝ} {A : Op Bool} (p : Pure (-t) A) : Pure t Aᵀ := by
  obtain ⟨x,y,h,k,rfl⟩ := p
  exact ⟨_,_,k,by simpa using h,transpose_vecMulVec _ _⟩

variable {ι : Type} [DecidableEq ι] {Λ : Finset ι} {s : ι → ℝ} {A : Op (Bits Λ)}

omit [DecidableEq ι] in
lemma weave_adj (F : Λ → Op Bool) : weave (fun x => (F x)ᴴ) = (weave F)ᴴ := by
  ext i j : 1
  simp [weave_entry,conjTranspose_apply]

omit [DecidableEq ι] in
lemma weave_turn (F : Λ → Op Bool) : weave (fun x => (F x)ᵀ) = (weave F)ᵀ := rfl

lemma Stable.adj (p : Stable s A) : Stable s Aᴴ := by
  intro F v e
  have u := p (fun x => (F x)ᴴ) (fun i => (v i).adj)
  rw [test_apply,weave_adj,trace_mul_comm] at u
  rw [test_apply] at e
  have w := congrArg star e
  rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at w
  exact u w

end Magnets.Lee
