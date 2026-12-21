import JointAreaLaws.Lower.Subspace

/-!
A partial permutation, supported on a code. It is self-adjoint when the
decoded relabeling is an involution. Taking the identity relabeling gives
the legal-sector projector.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Finset
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (f : X ↪ Y) (P : X → X)

def partialPerm : Op Y :=
  Matrix.of fun x y => plant f (fun i => if f (P i) = y then (1:ℂ) else 0) x

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem partial_in (i : X) (y : Y) :
    partialPerm f P (f i) y = if f (P i) = y then 1 else 0 := by
  rw [partialPerm,of_apply,plant_in]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem partial_out (x : Y) (h : x ∉ Set.range f) (y : Y) :
    partialPerm f P x y = 0 := by rw [partialPerm,of_apply,plant_out _ _ _ h]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem partial_star (h : Function.Involutive P) : (partialPerm f P)ᴴ = partialPerm f P := by
  ext x y
  rw [conjTranspose_apply]
  by_cases hx : x ∈ Set.range f <;> by_cases hy : y ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    have he : P i = j ↔ P j = i := ⟨fun e => by rw [← e,h],fun e => by rw [← e,h]⟩
    have hf : f (P j) = f i ↔ f (P i) = f j :=
      f.injective.eq_iff.trans (he.symm.trans f.injective.eq_iff.symm)
    rw [partial_in,partial_in,if_congr hf rfl rfl]
    split <;> simp
  · obtain ⟨i,rfl⟩ := hx
    rw [partial_out _ _ _ hy,partial_in,if_neg (fun e => hy ⟨_,e⟩),star_zero]
  · obtain ⟨j,rfl⟩ := hy
    rw [partial_out _ _ _ hx,partial_in,if_neg (fun e => hx ⟨_,e⟩),star_zero]
  rw [partial_out _ _ _ hx,partial_out _ _ _ hy,star_zero]

omit [Fintype X] [DecidableEq X] in
theorem partial_apply (v : Y → ℂ) (x : X) :
    (partialPerm f P *ᵥ v) (f x) = v (f (P x)) := by
  simp [mulVec,dotProduct,partial_in,ite_mul]

omit [Fintype X] [DecidableEq X] in
theorem partial_away (v : Y → ℂ) (y : Y) (h : y ∉ Set.range f) :
    (partialPerm f P *ᵥ v) y = 0 := by
  simp [mulVec,dotProduct,partial_out f P _ h]

omit [Fintype X] [DecidableEq X] in
theorem partial_diag {M : Op Y} (h : Commute (partialPerm f P) M)
    (hp : Function.Involutive P) (x : X) : M (f (P x)) (f (P x)) = M (f x) (f x) := by
  have he := congrArg (fun A : Op Y => A (f x) (f (P x))) h.eq
  have hr (y : Y) : partialPerm f P y (f (P x)) = if f x = y then 1 else 0 := by
    rw [← partial_star f P hp,conjTranspose_apply,partial_in,hp x]
    split <;> simp
  simpa [Matrix.mul_apply,partial_in,hr,ite_mul,mul_ite] using he

omit [Fintype X] [DecidableEq X] in
theorem partial_rule (hp : Function.Involutive P)
    (r : Rule X) (t : Rule Y) (h : r.Maps t f) (hr : r.Maps r P) :
    Commute (partialPerm f P) t.term := by
  have hb : partialPerm f P * t.matrix = t.matrix * partialPerm f P := by
    apply mulVec_injective
    funext v y
    rw [← mulVec_mulVec,← mulVec_mulVec,t.matrix_apply,t.matrix_apply]
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hy
      rw [partial_apply,Rule.map_difference _ h,Rule.map_difference _ h,
        show (partialPerm f P *ᵥ v) ∘ f = (v ∘ f) ∘ P from funext (partial_apply f P v)]
      exact Rule.map_difference _ hr _ _
    have hj := Rule.jump_out _ h y hy
    rw [partial_away _ _ _ _ hy,Rule.difference,partial_away _ _ _ _ hy,
      partial_away _ _ _ _ hj];simp
  have ht := congrArg Matrix.conjTranspose hb
  rw [conjTranspose_mul,conjTranspose_mul,partial_star _ _ hp] at ht
  exact (show Commute (partialPerm f P) t.matrixᴴ from ht.symm).mul_right hb

end JointAreaLaws.Lower
