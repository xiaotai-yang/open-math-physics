import JointAreaLaws.Clock.Execution

/-! Simultaneous legality and the detailed-balance weights. Any tested
pattern touching the legal sector belongs to a complete local path. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Equiv Tree Real
set_option synthInstance.maxSize 512

variable {R : Type} {m n : ℕ}

def good (y : World R m n) (e : Joint R m n) :=
  legal (y e) ∧ (y e ≠ idle m → free y e)

def compatible (y : World R m n) := ∀ e,good y e
instance (y : World R m n) (e) : Decidable (good y e) := Classical.propDecidable _
instance (y : World R m n) : Decidable (compatible y) := Classical.propDecidable _

theorem all_idle : compatible (fun _ : Joint R m n => idle m) := fun _ =>
  ⟨idle_ok _,fun h => (h rfl).elim⟩

variable [DecidableEq R]

theorem compatible_update {y : World R m n} (hy : compatible y) {e} (h : free y e)
    {c} (hc : legal c) : compatible (Function.update y e c) := by
  intro f
  by_cases hf : f = e
  · subst f; rw [good,Function.update_self]
    exact ⟨hc,fun _ => (free_update _ _ _).mpr h⟩
  rw [good,Function.update_of_ne hf]
  refine ⟨(hy f).1,fun ht => ?_⟩
  obtain ⟨s,hs⟩ := (legal_decompose (hy f).1).resolve_left ht
  exact ((active_stable h hf c s).mpr ⟨hs,(hy f).2 ht⟩).2

theorem compatible_clear {y : World R m n} (hy : compatible y) (e) : compatible (clear y e) := by
  by_cases he : y e = idle m
  · rw [clear,← he,Function.update_eq_self];exact hy
  exact compatible_update hy ((hy e).2 he) (idle_ok _)

theorem move_clean {e : Joint R m n} {g : Cmd m} {z : Raw R m n}
    (ht : g.tests e z) (h : compatible z.1 ∨ compatible (g.stepPerm e z).1) :
    compatible z.1 ∧ free z.1 e ∧ z.1 e = g.fromClock := by
  rcases h with h|h
  · have he := g.source_match (h e).1 ht.1
    refine ⟨h,?_,he⟩
    by_cases hu : g.arm = true
    · exact ht.2.1 hu
    apply (h e).2
    rw [he];cases g <;> first | contradiction | exact show_ne _
  change compatible (g.replace e z.1) at h
  have hc := (h e).1
  rw [Cmd.replace,Function.update_self] at hc
  have hv := g.target_match hc (g.rewrite_test ht.1)
  have ha : z.1 e = g.fromClock := g.rewrite_twice.injective (hv.trans g.rewrite_src.symm)
  have he : free (g.replace e z.1) e := (h e).2
    (by rw [Cmd.replace,Function.update_self,hv];exact show_ne _)
  have hb := compatible_update h he g.src_legal
  rw [Cmd.replace,Function.update_idem,← ha,Function.update_eq_self] at hb
  exact ⟨hb,(free_update _ _ _).mp he,ha⟩

variable [Fintype R]

def amplitude (q : ℝ) (c : Control m) := if c = idle m then 1 else q

def worldWeight (q : ℝ) (y : World R m n) :=
  if compatible y then ∏ e, amplitude q (y e) else 0

def volume (R : Type) (m n : ℕ) [Fintype R] [DecidableEq R] (q : ℝ) :=
  ∑ y : World R m n,worldWeight q y ^ 2

theorem volume_pos (R : Type) (m n : ℕ) [Fintype R] [DecidableEq R] (q : ℝ) :
    0 < volume R m n q := by
  let y : World R m n := fun _ => idle m
  have h : worldWeight q y = 1 := by
    rw [worldWeight,if_pos all_idle]
    exact prod_eq_one fun _ _ => if_pos rfl
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨y,mem_univ _,by rw [h];norm_num⟩

theorem weight_time {y : World R m n} (hy : compatible y) {e} (h : free y e)
    (q : ℝ) (s : Stage m) :
    worldWeight q (localTime y e s) = q*worldWeight q (clear y e) := by
  have ht : compatible (localTime y e s) := compatible_update hy h (show_ok _)
  rw [worldWeight,worldWeight,if_pos ht,if_pos (compatible_clear hy e),
    ← mul_prod_erase _ (fun j => amplitude q (localTime y e s j)) (mem_univ e),
    ← mul_prod_erase _ (fun j => amplitude q (clear y e j)) (mem_univ e),time_here,clear_here,
    show amplitude q (showStage s) = q from if_neg (show_ne _),
    show amplitude q (idle m) = 1 from if_pos rfl,one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by
    rw [localTime,clear,Function.update_of_ne (mem_erase.mp hi).1,Function.update_of_ne (mem_erase.mp hi).1]

theorem balance {y : World R m n} (hy : compatible y) {e} (h : free y e)
    (q : ℝ) (g : Cmd m) :
    g.leftCoeff q * worldWeight q (Function.update y e g.fromClock) =
      worldWeight q (Function.update y e g.toClock) := by
  change _ = worldWeight q (localTime y e g.target)
  rw [weight_time hy h]
  cases g with
  | begin b => rfl
  | _ => simp only [Cmd.leftCoeff,Cmd.arm,Bool.false_eq_true,if_false,one_mul,Cmd.fromClock]
         exact weight_time hy h _ _

end JointAreaLaws.Clock
