import Gibbs.Recovery.Expansion

/-!
# Placing a region of qubits inside a possibly larger end system

The subsystem algebra may include additional degrees of freedom. It
contains the indicated qubits and commutes with all the other qubits.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {γ : Type*} [DecidableEq γ] {Λ X Y : Finset γ} {U V A B : Op (Bits Λ)}
variable {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} {e : Op ι →⋆ₐ[ℂ] Op μ} {a : X ⊆ Λ}

structure Frame (a : X ⊆ Λ) (g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ)
    (e : Op ι →⋆ₐ[ℂ] Op μ) : Prop where
  inside : ∃ k : Op (Bits X) →⋆ₐ[ℂ] Op ι, ∀ Z, g (localOp a Z) = e (k Z)
  remote : ∀ B, Supported (Λ \ X) B → ∀ W, Commute (g B) (e W)

theorem basic_frame (a : X ⊆ Λ) (g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ) :
    Frame a g (g.comp (localOp a)) := by
  refine ⟨⟨StarAlgHom.id _ _,fun _ => rfl⟩,fun B p W => ?_⟩
  have h : Central X B := fun i hi => p.off i (fun u => (mem_sdiff.mp u).2 hi)
  exact (h.commutes a W).map g

lemma map_unitary (f : Op ι →⋆ₐ[ℂ] Op μ) {W : Op ι} (u : W ∈ unitary (Op ι)) :
    f W ∈ unitary (Op μ) := by
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, u.1,u.2,map_one]
  exact ⟨rfl,rfl⟩

lemma Frame.out (p : Frame a g e) (b : Y ⊆ Λ) (s : Supported Y A) (d : Disjoint Y X)
    (W : Op ι) : Commute (g A) (e W) :=
  p.remote _ (s.weaken (subset_sdiff.mpr ⟨b,d⟩)) _

lemma Frame.in_hermitian (p : Frame a g e) (s : Supported X A) (h : A.IsHermitian) :
    ∃ W : Op ι, W.IsHermitian ∧ g A = e W := by
  obtain ⟨k,b⟩ := p.inside
  obtain ⟨Z,z⟩ := Central.support s a
  let B := (2:ℂ)⁻¹ • (Z+Zᴴ)
  have r : B.IsHermitian := by simp [Matrix.IsHermitian,B,add_comm]
  have u : localOp a B = A := by
    rw [show B = _ from rfl,map_smul,map_add,embed_star,z,h.eq,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  exact ⟨k B,embed_hermitian k r,u ▸ b B⟩

lemma normalizes_prod {P Q : Op μ} (h : Normalizes P e) (k : Normalizes Q e) :
    Normalizes (P*Q) e := by
  obtain ⟨U,p,r⟩ := h
  obtain ⟨V,q,s⟩ := k
  refine ⟨U*V,(unitary _).mul_mem p q,fun Z => ?_⟩
  calc
    _ = P * (Q * e Z * Qᴴ) * Pᴴ := by rw [conjTranspose_mul];simp only [Matrix.mul_assoc]
    _ = _ := by rw [s,r,conjTranspose_mul];simp only [Matrix.mul_assoc]

lemma Frame.at_site (p : Frame a g e) (x : Λ) (r : Axis) :
    Normalizes (g (onsite Λ (x,r))) e := by
  by_cases h : x.val ∈ X
  · obtain ⟨k,b⟩ := p.inside
    let y : X := ⟨x.val,h⟩
    have d : localOp a (onsite X (y,r)) = onsite Λ (x,r) := by
      unfold onsite atSite
      rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,localOp_trans]
    rw [← d,b]
    exact ⟨_,map_unitary k (onsite_unitary _ _),fun Z => by rw [map_mul,map_mul,embed_star]⟩
  · have q := p.out (singleton_subset_iff.mpr x.property)
      (Supported.onsite x (mem_singleton_self _) r) (disjoint_singleton_left.mpr h)
    refine ⟨1,one_mem _,fun Z => ?_⟩
    rw [turn_trivial (map_unitary g (onsite_unitary _ _)) (q Z),conjTranspose_one,one_mul,mul_one]

lemma Frame.normal (p : Frame a g e) (u : Word U) : Normalizes (g U) e := by
  induction u with
  | id =>
    rw [map_one]
    exact ⟨1,one_mem _,by simp⟩
  | unit x r => exact p.at_site x r
  | mul _ _ i j => rw [map_mul];exact normalizes_prod i j

end Gibbs.Recovery
