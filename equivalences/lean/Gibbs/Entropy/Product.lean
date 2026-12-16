import Gibbs.Entropy.ProductStep

/-!
# Exact entropy contraction for a commuting family of resets

Neither the size of the family nor the dimension of the algebra enters
the rate. The common fixed algebra may contain an arbitrary memory.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L T : Generator ι} {ρ σ τ υ : State ι}

def relaxer (b : ℝ) (P : Generator ι) := (b:ℂ) • (P - 1)

lemma commute_scale {P : Generator ι} (h : Commute P T) (z : ℂ) :
    Commute (z • P) T := by
  show (z • P)*T = T*(z • P)
  apply ContinuousLinearMap.ext
  intro A
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,
    ← ContinuousLinearMap.mul_apply,h.eq,ContinuousLinearMap.mul_apply]

lemma commute_relaxer {P : Generator ι} (b : ℝ) (h : Commute P T) :
    Commute (relaxer b P) T := by
  exact commute_scale (h.sub_left (Commute.one_left _)) _

lemma commute_flow (t : ℝ) (h : Commute L T) : Commute (flow L t) T := by
  show flow L t * T = T * flow L t
  apply ContinuousLinearMap.ext
  intro A
  symm
  exact exp_intertwine T (L := (t:ℂ) • L) (M := (t:ℂ) • L) (fun X => by
    rw [← ContinuousLinearMap.mul_apply,(commute_scale h (t:ℂ)).symm.eq,
      ContinuousLinearMap.mul_apply]) A

lemma flow_sum_commuting (t : ℝ) (h : Commute L T) :
    flow (L+T) t = flow L t * flow T t := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Generator ι)
  unfold flow evolution
  rw [smul_add]
  exact NormedSpace.exp_add_of_commute (𝔸 := Generator ι)
    (commute_scale (commute_scale h (t:ℂ)).symm (t:ℂ)).symm

lemma Reset.flow {P : Generator ι} (p : Reset P) (b t : ℝ) :
    Gibbs.flow (relaxer b P) t = blend (exp (-b*t)) 1 P := by
  apply ContinuousLinearMap.ext
  intro A
  let L := relaxer b P
  have e : P (P A) = P A := by rw [← ContinuousLinearMap.mul_apply, p.idem]
  have f : L (P A) = -(0:ℂ) • P A := by
    simp only [L,relaxer,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,e,sub_self,smul_zero,neg_zero,zero_smul]
  have g : L (A - P A) = -(b:ℂ) • (A - P A) := by
    simp only [L,relaxer,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,map_sub,e,sub_self,neg_smul,smul_sub]
    abel
  have k := map_add (Gibbs.flow L t) (A-P A) (P A)
  rw [sub_add_cancel, flow_mode L g, flow_mode L f, mul_zero, Complex.exp_zero,one_smul,
    show -(t:ℂ)*b = ↑(-b*t:ℝ) by push_cast; ring, ← Complex.ofReal_exp] at k
  rw [blend_apply,ContinuousLinearMap.one_apply, Complex.ofReal_sub, Complex.ofReal_one]
  exact k.trans (by rw [smul_sub,sub_smul,one_smul]; abel)

variable {α : Type*} (E : α → Generator ι)

theorem commuting_resets (h : ∀ i, Reset (E i)) (k : ∀ i j, Commute (E i) (E j))
    {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (s : Finset α) :
    ∃ P : Generator ι, Dissipates P (flow (∑ i ∈ s, relaxer b (E i)) t) (exp (-b*t)) ∧
      (∀ i ∈ s, P * E i = P) ∧ (∀ i, Commute P (E i)) ∧
      ∀ μ : State ι, (∀ i ∈ s, Push (E i) μ μ) → Push P μ μ := by
  classical
  have p : exp (-b*t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ht)⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, show flow (0 : Generator ι) t = 1 by simp [Gibbs.flow,evolution]]
    exact ⟨1,Dissipates.identity _,by simp,fun _ => Commute.one_left _,
      fun _ _ => Push.ident _⟩
  | @insert i s hi ih =>
    obtain ⟨P,u,v,w,z⟩ := ih
    let L := ∑ j ∈ s, relaxer b (E j)
    have c : Commute L (E i) :=
      Commute.sum_left _ _ _ fun j _ => commute_relaxer _ (k j i)
    rw [sum_insert hi, add_comm, flow_sum_commuting t (commute_relaxer b c.symm).symm,
      (h i).flow]
    refine ⟨P * E i,u.extend (h i) p (w i) (commute_flow t c),?_,
      fun j => (w j).mul_left (k i j),fun μ g =>
        (z μ (fun l hl => g l (mem_insert_of_mem hl))).comp (g i (mem_insert_self _ _))⟩
    intro j hj
    rcases mem_insert.mp hj with e|e
    · rw [e,mul_assoc,(h i).idem]
    · rw [mul_assoc,(k i j).eq,← mul_assoc,v j e]

end Gibbs
