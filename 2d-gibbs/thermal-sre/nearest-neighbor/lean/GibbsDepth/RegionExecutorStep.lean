import GibbsDepth.RegionExecutorUnit
import GibbsDepth.KeyPreparation

/-!
# Averages over the private choices of many units (for the region executor)

In one step of the region executor all units run in parallel, every unit with its own private choices. The
block of the step is a family over the key and all choices (`HasBlock.average_choices`); the average over
independent choices with a phase that is a product over the units is the ordered product of the averages of the units
(`sum_units`). With `Exec.unitOp_lcu_proc` the average of every unit is exact.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace RegionExecutorStep

variable {q : ℕ} [NeZero q]

/-- Words on a product as families of words. -/
def curryWord (n : ℕ) (E : Type*) (q : ℕ) : Word (Fin n × E) q ≃ (Fin n → Word E q) :=
  Equiv.curry (Fin n) E (Fin q)

theorem curryWord_apply {n : ℕ} {E : Type*} (l : Word (Fin n × E) q) (u : Fin n) :
    curryWord n E q l u = fun e => l (u, e) := rfl

end RegionExecutorStep

open RegionExecutorStep

/-- **Independent choices of many units.** The average over independent choices of the ordered product of the
units is the ordered product of the averages. -/
theorem sum_units {q : ℕ} [NeZero q] {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (p : Fin n → Word E q → ℂ) (M : Fin n → Word E q → R) :
    ∑ l : Word (Fin n × E) q, (∏ u, p u fun e => l (u, e)) • (List.ofFn fun u => M u fun e => l (u, e)).prod =
      (List.ofFn fun u => ∑ a : Word E q, p u a • M u a).prod := by
  rw [LabelCut.list_ofFn_prod_sum, ← (curryWord n E q).symm.sum_comp]
  refine sum_congr rfl fun g _ => ?_
  rw [LabelCut.list_ofFn_prod_smul]
  rfl

/-- **The average over the private choices of a block.** A block of a family over the key and the choices gives
the block of the average over the choices. -/
theorem HasBlock.average_choices {q : ℕ} [NeZero q] {V K C : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype C] [DecidableEq C] {d w d' w' : ℕ} {F : Word K q → Word C q → Op V q}
    (h : HasBlock d w 1
      (GibbsDepth.choice fun x : Word (K ⊕ C) q => F (fun k => x (.inl k)) fun c => x (.inr c)))
    {p : Word C q → ℝ} (hp : KeyLaw d' w' p) :
    HasBlock (d + 2 * d') (Fintype.card C + w' + w) 1
      (GibbsDepth.choice fun κ => ∑ l, (p l : ℂ) • F κ l) := by
  classical
  have e := GibbsDepth.choice_choice (V := V)
    fun x : Word (K ⊕ C) q => F (fun k => x (.inl k)) fun c => x (.inr c)
  have h1 := h.extend (Equiv.sumAssoc V K C).symm.toEmbedding
  rw [← e, ← extendOp_trans] at h1
  have e2 : (Equiv.sumAssoc V K C).toEmbedding.trans (Equiv.sumAssoc V K C).symm.toEmbedding =
      Function.Embedding.refl _ := by
    ext y; simp
  rw [e2] at h1
  have e3 : extendOp (Function.Embedding.refl ((V ⊕ K) ⊕ C)) (GibbsDepth.choice fun l : Word C q =>
      GibbsDepth.choice fun κ : Word K q => F (fun k => (Sum.elim κ l : Word (K ⊕ C) q) (.inl k))
        fun c => (Sum.elim κ l : Word (K ⊕ C) q) (.inr c)) =
      GibbsDepth.choice fun l : Word C q => GibbsDepth.choice fun κ : Word K q => F κ l := by
    ext i j
    have hoff : AgreeOff (Finset.map (Function.Embedding.refl ((V ⊕ K) ⊕ C)) univ) i j :=
      fun y hy => absurd (mem_map.mpr ⟨y, mem_univ _, rfl⟩) hy
    rw [extendOp_apply, if_pos hoff]
    rfl
  rw [e3] at h1
  have h2 := HasBlock.key_average h1 hp
  rwa [Finset.sum_congr rfl fun l _ => choice_smul (p l : ℂ) fun κ => F κ l, choice_sum] at h2

end GibbsDepth
