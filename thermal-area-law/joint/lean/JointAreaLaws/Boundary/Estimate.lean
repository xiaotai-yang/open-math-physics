import JointAreaLaws.Loop.Flags

/-! Cost of fixing the virtual labels on arbitrary cuts. Small local errors are expanded only outside the cut set and the prescribed removal pattern. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    {G : I → Energy X} {E : Finset I → Energy (I → X)}
    {A : Op (I → X)} {z : ℂ} {n : ℕ} {x η a c : ℝ}

def envelope (E : Finset I → Energy X) (t a : ℝ) (F : Finset I) :=
  exp 1 * ∑ R ∈ Fᶜ.powerset, price a 1 R * Process.volume (E (F ∪ R)) t

omit [Fintype I] in
theorem price_one (a : ℝ) (R : Finset I) : price a 1 R = a^R.card := by
  rw [price];split
  · subst R;simp
  rfl

omit [Nonempty X] in
theorem envelope_nn (E : Finset I → Energy X) (t : ℝ) (ha : 0 ≤ a) (F : Finset I) :
    0 ≤ envelope E t a F := mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ =>
  mul_nonneg (price_nonneg ha zero_le_one _) (exp_pos _).le)

theorem opened (h : Process.Circuit A G E z n x η) (ht : n*η ≤ 1)
    {F S : Finset I} (hs : S ⊆ F) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (V : I → Op (Fin n → X)) (hv : ∀ i ∈ S,Bound history (V i) c)
    (hf : ∀ i ∈ F,i ∉ S → V i = 1)
    (he : ∀ i ∉ F,Bound history (V i-trajectory (Fin n) (G i) z) a) :
    sx (n*z.re) (connect A n V) ≤ c^S.card * envelope E (n*z.re) a F := by
  have hp : 0 < (n:ℝ)*z.re := mul_pos (by exact_mod_cast h.steps) h.time
  refine mixed_sx (connect A n) hc hp h.small hv (envelope_nn _ _ ha _) ?_
  intro Y hy hy'
  let U := F.piecewise Y (fun i => trajectory (Fin n) (G i) z)
  have hm := (connect A n).map_piecewise_add (Y-U) U Fᶜ
  rw [sub_add_cancel,show Fᶜ.piecewise Y U = Y from by
    funext i;by_cases hi : i ∈ F <;> simp [U,hi]] at hm
  rw [hm,envelope,Finset.mul_sum]
  apply (sx_sum hp h.small _ _).trans
  apply sum_le_sum
  intro R hR
  let W := R.piecewise (Y-U) U
  have hh : ∀ i ∈ R, Bound history (W i) a := by
    intro i hi
    have hk := mem_compl.mp (mem_powerset.mp hR hi)
    simp only [W,hi,piecewise_eq_of_mem,Pi.sub_apply,U,piecewise_eq_of_notMem _ _ _ hk,
      hy' i (fun hg => hk (hs hg))]
    exact he _ hk
  rw [price_one,mul_left_comm]
  refine mixed_sx (e := W) (connect A n) ha hp h.small hh (by unfold Process.volume;positivity) ?_
  intro P hd hd'
  apply le_trans (h.atoms (F ∪ R) P ?_ ?_)
  · rw [Process.scale,Process.volume,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (exp_pos _).le
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · have hg : i ∉ R := fun hi' => (mem_compl.mp (mem_powerset.mp hR hi')) hi
      rw [hd' i hg,show W i = Y i by simp [W,U,hg,hi]]
      by_cases hj : i ∈ S
      · exact hy i hj
      rw [hy' _ hj,hf _ hi hj]
      exact ⟨fun _ => 1,by simp,tensor_one.symm⟩
    exact hd i hi
  intro i hi
  simp only [mem_union,not_or] at hi
  rw [hd' i hi.2]
  simp [W,U,hi.1,hi.2]


end JointAreaLaws.Boundary
