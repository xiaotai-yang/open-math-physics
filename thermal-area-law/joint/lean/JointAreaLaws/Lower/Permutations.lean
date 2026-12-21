import JointAreaLaws.Lower.BinaryRate
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-! Permutations supported in a block, and the comparison of within-child
orbits with a single coset of the parent. The sum counts multiplicities,
including when some labels coincide. -/
noncomputable section
namespace JointAreaLaws.Lower
open Equiv Finset
variable {I C : Type} [Fintype I] [DecidableEq I]

def acts (J : Finset I) (p : Equiv.Perm I) : Prop := ∀ i, i ∉ J → p i = i

open Classical in
def perms (J : Finset I) := univ.filter (acts J)

variable {J A B : Finset I} {p q : Equiv.Perm I}

@[simp] theorem in_perms : p ∈ perms J ↔ acts J p := by simp [perms]

omit [Fintype I] [DecidableEq I] in
theorem acts.id (J : Finset I) : acts J (1 : Equiv.Perm I) := fun _ _ => rfl

omit [Fintype I] in
theorem acts.mem (h : acts J p) (i : I) : p i ∈ J ↔ i ∈ J := by
  by_cases hi : i ∈ J
  · exact iff_of_true (by
      by_contra he
      have hh := p.injective (h (p i) he)
      exact he (hh.symm ▸ hi)) hi
  rw [h i hi]

omit [Fintype I] [DecidableEq I] in
theorem acts.inv (h : acts J p) : acts J p⁻¹ := fun i hi =>
  p.injective ((p.apply_symm_apply i).trans (h i hi).symm)

omit [Fintype I] [DecidableEq I] in
theorem acts.mul (h : acts J p) (h' : acts J q) : acts J (p*q) := by
  intro i hi
  rw [Perm.mul_apply,h' i hi,h i hi]

omit [Fintype I] [DecidableEq I] in
theorem acts.mono (h : acts A p) (e : A ⊆ J) : acts J p := fun i hi =>
  h i (fun k => hi (e k))

omit [Fintype I] in
theorem acts.map_self (h : acts J p) : J.map p.toEmbedding = J := by
  ext i
  rw [mem_map_equiv, show p.symm = p⁻¹ from rfl,h.inv.mem]

omit [Fintype I] in
theorem acts.sum (h : acts J p) (f : I → ℝ) :
    ∑ i ∈ J, f (p i) = ∑ i ∈ J, f i := by
  simpa only [sum_map,Function.Embedding.coeFn_mk] using
    congrArg (fun s => ∑ i ∈ s, f i) h.map_self

omit [Fintype I] in
theorem acts.swap {i j : I} (hi : i ∈ J) (hj : j ∈ J) : acts J (Equiv.swap i j) :=
  fun x hx => swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)

omit [Fintype I] in
theorem acts.singleton {i : I} (h : acts {i} p) : p = 1 := by
  ext x
  by_cases e : x = i
  · subst x; exact mem_singleton.mp ((h.mem _).mpr (mem_singleton_self i))
  exact h _ (by simpa using e)

theorem perms_singleton (i : I) : perms {i} = {1} := by
  ext p; rw [in_perms,mem_singleton]
  exact ⟨acts.singleton,by rintro rfl; exact acts.id _⟩

omit [Fintype I] [DecidableEq I] in
theorem map_product (p q : Equiv.Perm I) (A : Finset I) :
    A.map (p*q).toEmbedding = (A.map q.toEmbedding).map p.toEmbedding := by
  ext i
  simp only [mem_map_equiv]
  rfl

omit [Fintype I] in
theorem map_swap (p : Equiv.Perm I) (i j : I) :
    A.map (p * Equiv.swap i j).toEmbedding = sw (p i) (p j) (A.map p.toEmbedding) := by
  ext t
  rw [map_product,mem_map_equiv,mem_map_equiv,mem_sw,mem_map_equiv]
  simp [swap_apply_def,apply_ite (⇑p.symm), Equiv.symm_apply_eq]

theorem child_inj (h : Disjoint A B) (r : Equiv.Perm I) :
    Set.InjOn (fun z : Equiv.Perm I × Equiv.Perm I => r * (z.1 * z.2))
      (↑(perms A ×ˢ perms B) : Set (Equiv.Perm I × Equiv.Perm I)) := by
  rintro ⟨p,q⟩ hpq ⟨p',q'⟩ hpq' e
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hp',hq'⟩ := mem_product.mp hpq'
  simp only [in_perms] at hp hq hp' hq'
  have he : p*q = p'*q' := mul_left_cancel e
  have he' : p = p' := by
    ext i
    by_cases hi : i ∈ A
    · have hh := disjoint_left.mp h hi
      have ht := DFunLike.congr_fun he i
      simpa only [Perm.mul_apply,hq _ hh,hq' _ hh] using ht
    rw [hp i hi,hp' i hi]
  subst p'
  exact Prod.ext rfl (mul_left_cancel he)

omit [Fintype I] in
theorem child_coset (hab : Disjoint A B) (he : A ∪ B = J)
    (hp : acts J p) {r s : Equiv.Perm I} (hr : acts A r) (hs : acts B s) :
    acts J (p * (r*s)) ∧ A.map (p * (r*s)).toEmbedding = A.map p.toEmbedding := by
  have he' : A.map s.toEmbedding = A := by
    ext i
    constructor
    · intro h; obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      change s j ∈ A
      rwa [hs j (disjoint_left.mp hab hj)]
    · intro hi
      exact mem_map.mpr ⟨i,hi,hs i (disjoint_left.mp hab hi)⟩
  subst J
  refine ⟨hp.mul ((hr.mono subset_union_left).mul (hs.mono subset_union_right)),?_⟩
  rw [map_product,map_product,he',hr.map_self]

def orbit (J : Finset I) (v : (I → C) → ℂ) (x : I → C) :=
  ∑ p ∈ perms J, ‖v (x ∘ p)‖

def majorant (J A : Finset I) (v : (I → C) → ℂ) (x : I → C) (U : Finset I) :=
  ∑ p ∈ perms J, ‖v (x ∘ p)‖ * hit (A.map p.toEmbedding) U

theorem orbit_nonneg (J : Finset I) (v : (I → C) → ℂ) (x : I → C) :
    0 ≤ orbit J v x := sum_nonneg fun _ _ => norm_nonneg _

theorem child_sum (hab : Disjoint A B) (he : A ∪ B = J)
    (hp : acts J p) (v : (I → C) → ℂ) (x : I → C) :
    ∑ q ∈ perms A, orbit B v ((x ∘ p) ∘ q) ≤ majorant J A v x (A.map p.toEmbedding) := by
  let f := fun r : Equiv.Perm I => ‖v (x ∘ r)‖ * hit (A.map r.toEmbedding) (A.map p.toEmbedding)
  let g := fun z : Equiv.Perm I × Equiv.Perm I => p * (z.1*z.2)
  let S := perms A ×ˢ perms B
  have h (z) (hz : z ∈ S) : acts J (g z) ∧ A.map (g z).toEmbedding = A.map p.toEmbedding :=
    child_coset hab he hp (in_perms.mp (mem_product.mp hz).1) (in_perms.mp (mem_product.mp hz).2)
  calc
    _ = ∑ z ∈ S, f (g z) := by
      unfold S orbit
      rw [← sum_product']
      exact sum_congr rfl fun z hz => by simp only [f,(h z hz).2,hit,if_pos (Subset.refl _),mul_one];rfl
    _ = ∑ r ∈ S.image g, f r := (sum_image (child_inj hab p)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr; obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
        exact in_perms.mpr (h z hz).1
      · intro i _ _; unfold f hit; split <;> positivity

end JointAreaLaws.Lower
