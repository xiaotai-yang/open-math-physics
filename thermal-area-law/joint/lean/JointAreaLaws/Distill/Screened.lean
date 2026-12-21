import JointAreaLaws.Distill.Survive
import JointAreaLaws.Distill.Recovery

/-! Distillation with screening. The classical tag determines how
the local test outcomes are interpreted in every input copy. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {A B U V I X L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype I] [DecidableEq I] [Fintype X] [Fintype L] [DecidableEq L]

namespace Decoder
variable (W : Decoder A B U V I) (M : Mix A B X)

theorem adaptive (k : ℕ) (valid : U × V → Label I → Prop) [∀ u,DecidablePred (valid u)]
    (h : ∀ u,Corrects (Str (Fin k)) (valid u)) :
    ∃ f : Vec A B → ℝ, LOCC (Str (Fin k)) f ∧
      risk M f ≤ ∑ z : Test X U V I,if valid z.2.1 z.2.2 then 0 else W.law M z := by
  choose p hp he using fun u => (h u).risk
  refine ⟨_,LOCC.round (read W.fst) (read W.snd) p hp,?_⟩
  rw [risk]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [read_both]
  refine (mul_le_mul_of_nonneg_left (he u _) (M.pos x)).trans_eq ?_
  simp only [mul_sum,mul_ite,mul_zero,law]

open Screen

def net (a : Pattern I) (z : Test X U V I) := Screen.score (W.keep z.2.1) a z.2.2
def screened (a : Pattern I) := ∑ z,W.law M z * W.net a z

theorem tested_run (a : Pattern I) (n : ℕ) (hn : 8192 ≤ n*Fintype.card I) :
    ∃ f : Vec (Fin n → A) (Fin n → B) → ℝ, LOCC (Str (Fin (32*(n*Fintype.card I/8192)))) f ∧
      risk (copies (Fin n) M) f ≤
        ∑ z : Fin n → Test X U V I,
          if n*((Fintype.card I:ℝ)/64) ≤ ∑ i,W.net a (z i) then 0 else iid (W.law M) z := by
  classical
  let valid (u : (Fin n → U) × (Fin n → V)) (e : Label (Fin n × I)) :=
    n*((Fintype.card I:ℝ)/64) ≤
      ∑ i, Screen.score (W.keep (u.1 i,u.2 i)) a ((pack (Fin n) I).symm e i)
  have hv (u) : Corrects (Str (Fin (32*(n*Fintype.card I/8192)))) (valid u) := by
    have ht : 0 < Fintype.card (Fin n) * Fintype.card I / 8192 := by rw [Fintype.card_fin];omega
    have he := block_protocol (L := Fin n) (fun i => W.keep (u.1 i,u.2 i)) a ht
    rw [Fintype.card_fin] at he
    exact he
  obtain ⟨f,hf,h⟩ := (W.parallel (Fin n)).adaptive (copies (Fin n) M) _ valid hv
  refine ⟨f,hf,h.trans_eq ?_⟩
  rw [← (sequence (Fin n) X U V I).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [law_parallel]
  refine if_congr ?_ rfl rfl
  change (_ ≤ ∑ i, Screen.score (W.keep (z i).2.1) a
    ((pack (Fin n) I).symm (pack (Fin n) I (fun j => (z j).2.2)) i)) ↔ _
  rw [Equiv.symm_apply_apply];rfl

theorem screened_rate [Nonempty I] (a : Pattern I)
    (h : (Fintype.card I:ℝ)/64 < W.screened M a) :
    Achieves M.mat ((Fintype.card I:ℝ)/512 * log 2) := by
  intro ε hε
  obtain ⟨N,hN⟩ := typical _ _ (W.nn M) (W.total M) _ h ε hε
  refine ⟨max 16384 N,?_⟩
  intro n hn
  have hu : 16384 ≤ n*Fintype.card I :=
    (le_max_left _ _ |>.trans hn).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  obtain ⟨f,hf,he⟩ := W.tested_run M a n (by omega)
  refine ⟨_,?_,distills_of_run M hf (he.trans (hN n ((le_max_right _ _).trans hn)))⟩
  have hb : n*Fintype.card I ≤ 512*(32*(n*Fintype.card I/8192)) := by omega
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (log_nonneg (by norm_num))
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<512),mul_comm _ (512:ℝ)]
  exact_mod_cast hb

end Decoder
end JointAreaLaws.Distill
