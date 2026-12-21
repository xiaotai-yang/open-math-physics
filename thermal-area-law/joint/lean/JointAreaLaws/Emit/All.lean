import JointAreaLaws.Emit.Repair

/-! Summing all simultaneous replacements. The required absolute tolerance for one tile depends logarithmically on the length. -/
noncomputable section
namespace JointAreaLaws.Emit
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Loop Port
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype X] [DecidableEq X] [Nonempty X] {p : Perm I} {s : I → J → ℂ}
    {T U : I → Tile J X} {j : J} {C M t κ δ η : ℝ}

theorem mixed (h : Physical p s T j t C M) (ht : 0 < t) (ht' : t < 1)
    (hc : 1 ≤ C) (hm : 0 ≤ M) (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hk : 0 < κ) (hi : ∀ i,Inverse (T i j j) κ)
    (S : Finset I) (hd : 0 ≤ δ)
    (hu : ∀ i ∈ S,Bound Emit.atom (U i) δ) (hg : ∀ i ∉ S,U i = gate s T i) :
    sx t (network p U) ≤ (δ*(κ*C^2))^S.card * M := by
  rw [mul_pow,mul_assoc]
  refine mixed_sx _ hd ht ht' hu (by positivity) ?_
  intro V hv hh
  rw [network_eq]
  exact changed h ht.le ht'.le hc hm hs hk hi S hv fun i he => (hh i he).trans (hg i he)

theorem nonempty_sum (I : Type) [Fintype I] [DecidableEq I] (a : ℝ) :
    ∑ S ∈ (univ : Finset I).powerset.erase ∅,a^S.card = (1+a)^Fintype.card I - 1 := by
  have hh := prod_one_add (f := fun _ : I => a) univ
  simp only [prod_const,card_univ] at hh
  rw [hh,← sum_erase_add _ _ (show ∅ ∈ (univ : Finset I).powerset by simp),
    card_empty,pow_zero,add_sub_cancel_right]

def cost (J : Type) [Fintype J] (C κ η : ℝ) := (Fintype.card J:ℝ)^2*η*(κ*C^2)

theorem perturb (h : Physical p s T j t C M) (ht : 0 < t) (ht' : t < 1)
    (hc : 1 ≤ C) (hm : 0 ≤ M) (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hk : 0 < κ) (hi : ∀ i,Inverse (T i j j) κ) (he : 0 ≤ η)
    (hu : ∀ i a b, ‖U i a b - gate s T i a b‖ ≤ η) :
    sx t (evaluate p U - evaluate p (gate s T)) ≤
      ((1+cost J C κ η)^Fintype.card I-1)*M := by
  have hv := map_difference (network p) univ U (gate s T)
  rw [piecewise_univ,network_eq,network_eq] at hv
  rw [hv,← nonempty_sum,Finset.sum_mul]
  apply (sx_sum ht ht' _ _).trans
  refine sum_le_sum fun S _ => ?_
  apply mixed h ht ht' hc hm hs hk hi S (by positivity)
  · intro i he'
    rw [piecewise_eq_of_mem _ _ _ he']
    exact tile_bound he (hu i)
  intro i he';rw [piecewise_eq_of_notMem _ _ _ he']

theorem perturb_le (h : Physical p s T j t C M) (ht : 0 < t) (ht' : t < 1)
    (hc : 1 ≤ C) (hm : 0 ≤ M) (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hk : 0 < κ) (hi : ∀ i,Inverse (T i j j) κ) (he : 0 ≤ η)
    (hu : ∀ i a b, ‖U i a b - gate s T i a b‖ ≤ η)
    (hd : Fintype.card I * cost J C κ η ≤ δ) (hd' : δ ≤ 1/2) :
    sx t (evaluate p U-evaluate p (gate s T)) ≤ 2*δ*M := by
  refine (perturb h ht ht' hc hm hs hk hi he hu).trans
    (mul_le_mul_of_nonneg_right ?_ hm)
  have ha : 0 ≤ cost J C κ η := by unfold cost;positivity
  have hb : (1+cost J C κ η)^Fintype.card I ≤ exp δ := by
    apply le_trans _ (exp_le_exp.mpr hd)
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];apply add_one_le_exp) _
  linarith [small_exp (le_trans (by positivity) hd) hd']


end JointAreaLaws.Emit
