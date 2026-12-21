import JointAreaLaws.Distill.Decoder

/-! From a positive one-copy score to an operational distillation rate. -/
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

/-- Recovery depends only on the measured tags and the block length. -/
theorem run {t : ℕ} (ht : 0 < t) :
    ∃ f : Vec A B → ℝ, LOCC (Str (Fin (32*t))) f ∧
      risk M f ≤ ∑ z : Test X U V I,if good (W.keep z.2.1) t z.2.2 then 0 else W.law M z := by
  choose p hp he using (fun u => (pool (W.keep u) ht).risk)
  refine ⟨_,LOCC.round (read W.fst) (read W.snd) p hp,?_⟩
  rw [risk,Fintype.sum_prod_type (f := fun z : Test X U V I =>
    if good (W.keep z.2.1) t z.2.2 then 0 else W.law M z)]
  refine sum_le_sum fun x _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [read_both]
  refine (mul_le_mul_of_nonneg_left (he u _) (M.pos x)).trans_eq ?_
  simp only [mul_sum,mul_ite,mul_zero,law]

def quota (n m : ℕ) := n*m/2048

omit [DecidableEq I] in
theorem enough {S : Finset I} {e : Label I}
    (h : (Fintype.card I:ℝ)/16 ≤ yieldScore S e) :
    good S (Fintype.card I / 2048) e := by
  unfold yieldScore at h
  have h₁ : Fintype.card I ≤ 16*S.card := by
    exact_mod_cast (show (Fintype.card I:ℝ) ≤ 16*S.card by
      linarith [show (0:ℝ) ≤ mistakes S e by positivity])
  have h₂ : 2048*mistakes S e ≤ S.card := by
    exact_mod_cast (show (2048:ℝ)*mistakes S e ≤ S.card by
      linarith [show (0:ℝ) ≤ Fintype.card I by positivity,show (0:ℝ) ≤ mistakes S e by positivity])
  have h₃ := card_le_univ S
  unfold good;omega

theorem finite_run (n : ℕ) (hn : 2048 ≤ n*Fintype.card I) :
    ∃ f : Vec (Fin n → A) (Fin n → B) → ℝ, LOCC (Str (Fin (32*quota n (Fintype.card I)))) f ∧
      risk (copies (Fin n) M) f ≤
        ∑ z : Fin n → Test X U V I,
          if n*((Fintype.card I:ℝ)/16) ≤ ∑ i,W.score (z i) then 0 else iid (W.law M) z := by
  have ht : 0 < quota n (Fintype.card I) := by unfold quota;omega
  obtain ⟨f,hf,h⟩ := (W.parallel (Fin n)).run (copies (Fin n) M) ht
  refine ⟨f,hf,h.trans ?_⟩
  rw [← (sequence (Fin n) X U V I).sum_comp]
  refine sum_le_sum fun z _ => ?_
  have hp := W.law_parallel M z
  split
  · exact ite_nonneg le_rfl (iid_nn (W.nn M) _)
  rename_i hx
  rw [hp,if_neg]
  intro he
  apply hx
  have hh := W.score_parallel z
  rw [← hh] at he
  unfold quota
  rw [show n*Fintype.card I = Fintype.card (Fin n × I) by simp]
  apply enough
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_div_assoc]
  exact he

/-- Each heralded position contributes one point. A nonsinglet
in a heralded position is charged 2097152 points. -/
theorem rate [Nonempty I] (h : (Fintype.card I:ℝ)/16 < W.mean M) :
    Achieves M.mat ((Fintype.card I:ℝ)/128 * log 2) := by
  intro ε hε
  obtain ⟨N,hN⟩ := typical _ _ (W.nn M) (W.total M) _ h ε hε
  refine ⟨max 4096 N,?_⟩
  intro n hn
  have hu : 4096 ≤ n*Fintype.card I :=
    (le_max_left _ _ |>.trans hn).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  obtain ⟨f,hf,he⟩ := W.finite_run M n (by omega)
  refine ⟨_,?_,distills_of_run M hf (he.trans (hN n ((le_max_right _ _).trans hn)))⟩
  have hb : n*Fintype.card I ≤ 128*(32*quota n (Fintype.card I)) := by unfold quota;omega
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (log_nonneg (by norm_num))
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<128),mul_comm _ (128:ℝ)]
  exact_mod_cast hb

end Decoder
end JointAreaLaws.Distill
