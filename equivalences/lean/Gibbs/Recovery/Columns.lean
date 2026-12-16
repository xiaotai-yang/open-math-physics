import Gibbs.Recovery.Rotations

/-!
# Columns of norm at most one on a specified tensor factor

Keep the norm of the sum before taking a bound. This avoids charging for
the number of labels of the initial matrix units.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery
variable {e : Op ι →⋆ₐ[ℂ] Op μ} {X : Col μ α} {U : Op μ}

def SmallCol (X : Col μ α) : Prop := ‖∑ i, (X i)ᴴ * X i‖ ≤ 1

lemma small_col_iff : SmallCol X ↔ ‖column X‖ ≤ 1 := by
  rw [SmallCol,← column_norm]
  exact ⟨fun h => le_of_sq_le_sq (by rwa [one_pow]) zero_le_one,
    fun h => (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)⟩

lemma SmallCol.one (h : SmallCol X) (i : α) : ‖X i‖ ≤ 1 := by
  classical
  have p : (∑ j, (X j)ᴴ * X j - (X i)ᴴ * X i).PosSemidef := by
    rw [← Finset.sum_erase_add _ (fun j => (X j)ᴴ * X j) (mem_univ i), add_sub_cancel_right]
    exact posSemidef_sum _ fun j _ => posSemidef_conjTranspose_mul_self _
  have q := (psd_norm_mono (posSemidef_conjTranspose_mul_self _) p).trans h
  rw [l2_opNorm_conjTranspose_mul_self,← sq] at q
  exact le_of_sq_le_sq (by rwa [one_pow]) zero_le_one

lemma SmallCol.norm (h : SmallCol X) : ‖X‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr h.one

lemma turn_norm (u : U ∈ unitary (Op μ)) (X : Col μ α) : ‖turn α U X‖ ≤ ‖X‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [turn_apply, CStarRing.norm_mul_mem_unitary _ (show Uᴴ ∈ unitary _ from Unitary.star_mem u),
    CStarRing.norm_mem_unitary_mul _ u]
  exact norm_le_pi_norm X i

lemma SmallCol.turn (h : SmallCol X) (u : U ∈ unitary (Op μ)) :
    SmallCol (Recovery.turn α U X) := by
  have p : Uᴴ * U = 1 := u.1
  have k (i : α) : (Recovery.turn α U X i)ᴴ * Recovery.turn α U X i =
      U * ((X i)ᴴ * X i) * Uᴴ := by
    rw [turn_apply,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, p, one_mul]
  rw [SmallCol]
  simp only [k]
  rw [← Finset.sum_mul,← Finset.mul_sum, CStarRing.norm_mul_mem_unitary _
    (show Uᴴ ∈ unitary _ from Unitary.star_mem u), CStarRing.norm_mem_unitary_mul _ u]
  exact h

def Inside (α : Type*) [Fintype α] (e : Op ι →⋆ₐ[ℂ] Op μ) : Set (Col μ α) :=
  {X | ∃ Z : Col ι α, SmallCol Z ∧ ∀ i, X i = e (Z i)}

lemma inside_small (h : X ∈ Inside α e) : SmallCol X := by
  obtain ⟨Z,p,k⟩ := h
  rw [SmallCol]
  simp only [k,← embed_star,← map_mul,← map_sum]
  exact (embed_norm _ _).trans p

lemma inside_turn (h : X ∈ Inside α e) {V : Op ι} (v : V ∈ unitary (Op ι))
    (a : ∀ Z, U * e Z * Uᴴ = e (V * Z * Vᴴ)) : turn α U X ∈ Inside α e := by
  obtain ⟨Z,p,k⟩ := h
  exact ⟨turn α V Z,p.turn v,fun i => by rw [turn_apply,k,a,turn_apply]⟩

lemma inside_embed (h : X ∈ Inside α e) (e' : Op κ →⋆ₐ[ℂ] Op μ)
    (f : Op ι →⋆ₐ[ℂ] Op κ) (k : ∀ Z, e Z = e' (f Z)) :
    X ∈ Inside α e' := by
  obtain ⟨Z,p,q⟩ := h
  refine ⟨fun i => f (Z i),inside_small (e := f) ⟨Z,p,fun _ => rfl⟩,fun i => ?_⟩
  rw [q,k]

lemma inside_motion (h : X ∈ Inside α e) {H : Op ι} (p : H.IsHermitian) (t : ℝ) :
    evolution (motion α (e H)) t X ∈ Inside α e := by
  obtain ⟨Z,q,k⟩ := h
  obtain ⟨V,v,j⟩ := motion_unit α p t
  refine ⟨turn α V Z,q.turn v,fun i => ?_⟩
  rw [← j, motion, motion, onCol_evolve, onCol_evolve, k]
  let f := embedding e
  symm
  exact exp_intertwine f (L := (t:ℂ) • ham 1 H) (M := (t:ℂ) • ham 1 (e H))
    (fun A => by rw [ContinuousLinearMap.smul_apply,map_smul, ContinuousLinearMap.smul_apply,
      show f (ham 1 H A) = _ from ham_embed 1 H A e];rfl) (Z i)

end Recovery
end Gibbs
