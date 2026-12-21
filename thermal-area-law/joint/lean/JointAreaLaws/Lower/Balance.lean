import JointAreaLaws.Lower.Commands

/-! The square root of the clock weight gauges each transition into
a difference. Its coefficient is never less than one on a fiber. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape.Cmd
open Real Equiv
variable {m n : ℕ} [NeZero m]

def factor (c : Clock m) (g : Cmd m) := scale c g * √(weight c)

theorem factor_first (c : Clock m) (i : Fin (2*m)) (hi : i.val = 0) :
    factor c (.step i) = 1 := by
  have hm := NeZero.pos m
  unfold factor
  by_cases h : reach c.1 = 0
  · rw [scale,if_pos ⟨hi,h⟩,weight,if_pos h,inv_mul_cancel₀ (by positivity)]
  simp [scale,weight,h]

theorem factor_ge (c : Clock m) (g : Cmd m) : 1 ≤ factor c g := by
  have h : 1 ≤ √(weight c) := one_le_sqrt.mpr (weight_ge c)
  cases g with
  | step i =>
    by_cases hi : i.val = 0
    · exact (factor_first c i hi).ge
    simpa only [factor,scale,hi,false_and,if_false,one_mul] using h
  | _ => simpa only [factor,scale,one_mul] using h

theorem factor_act (a : Access) (c : Clock m) (g : Cmd m) :
    factor (act a c g) g = factor c g := by
  obtain ⟨p,x⟩ := c
  have hm := NeZero.pos m
  cases g with
  | flip => rfl
  | hop => rfl
  | exit => cases p <;> rfl
  | step i =>
    by_cases hi : i.val = 0
    · rw [factor_first _ _ hi,factor_first _ _ hi]
    have hw : (reach (advance a i p x) = 0) ↔ reach p = 0 := by
      unfold advance
      split
      · rw [swap_apply_def]
        split_ifs <;> subst_vars <;> try rfl
        all_goals rw [reach_arm (by omega),reach_arm (by omega)];omega
      rfl
    simp only [factor,scale,hi,false_and,if_false,weight,act,hw]
  | link =>
    have hw : (reach (connect p x) = 0) ↔ reach p = 0 := by
      unfold connect
      split
      · rw [swap_apply_def]
        split_ifs <;> subst_vars <;> try rfl
        all_goals simp only [reach_arm le_rfl,reach_wind]
      rfl
    simp only [factor,scale,weight,act,hw]

def conduct (x : World m n) (e : Fin n) (g : Cmd m) := scale (x e) g * √(wt x)

theorem conduct_eq (x : World m n) (e : Fin n) (g : Cmd m) :
    conduct x e g = factor (x e) g * √(outside x e) := by
  have h := wt_update x e (x e)
  rw [Function.update_eq_self] at h
  rw [conduct,h,Real.sqrt_mul (outside_pos _ _).le,factor]
  ring

theorem conduct_move (x : World m n) (e : Fin n) (g : Cmd m) :
    conduct (g.applyAt x e) e g = conduct x e g := by
  rw [conduct,apply_here,applyAt,wt_update,Real.sqrt_mul (outside_pos _ _).le,conduct_eq,
    ← factor_act (access x e),factor]
  ring

theorem conduct_sq (x : World m n) (e : Fin n) (g : Cmd m) :
    outside x e ≤ conduct x e g ^ 2 := by
  rw [conduct_eq,mul_pow,Real.sq_sqrt (outside_pos _ _).le]
  exact le_mul_of_one_le_left (outside_pos _ _).le (one_le_pow₀ (factor_ge _ _))

omit [NeZero m] in
theorem outside_update (x : World m n) (e : Fin n) (c : Clock m) :
    outside (Function.update x e c) e = outside x e :=
  Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end JointAreaLaws.Lower.Tape.Cmd
