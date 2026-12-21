import JointAreaLaws.Bootstrap

/-! The outer comparison. The starting interactions are charged only
where they can see C. All distance dependence enters through this charge. -/
noncomputable section
namespace JointAreaLaws.Box.Window
open Matrix Gibbs CkgGap Real Finset
open scoped Matrix.Norms.L2Operator

variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (W : Λ.Window R b)

def charge (w : Λ.Point → ℝ) :=
  ∑ Z : Λ.Region with ¬ Z ⊆ W.AB, ‖W.H.term Z‖ * ∑ i ∈ Z, w i

def Growth (f : TestFn Λ) (T : ℝ) (g : ℝ → ℝ) (S : ℝ) : Prop :=
  ∀ ⦃t V L M⦄, W.Path t V → t ≤ T → W.Before L → W.Post M →
    ‖f (L*V*M)‖ ≤ S*exp (g t)

variable {W} {w : Λ.Point → ℝ} {y v S T c s : ℝ} {g : ℝ → ℝ} {f : TestFn Λ}
  {L V M : Op Λ.Config}

theorem Growth.uniform (h : W.Growth f T g S) (hs : 0 ≤ S) (ht : s ≤ T)
    (hg : MonotoneOn g (Set.Ici 0)) : W.Uniform f s (S*exp (g s)) := by
  intro t V L M path hle l m
  apply (h path (hle.trans ht) l m).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hg path.nonneg (path.nonneg.trans hle) hle)) hs

theorem Growth.rate (h : W.Growth f T g S) (hs : 0 ≤ S)
    (hg : MonotoneOn g (Set.Ici 0)) (hw : W.Weight w y) (hb : 0 < b)
    (hv : v = 2*localCost D d R*y*b)
    (hc : siteCost D d R * volumeCost D R * W.charge w ≤ c)
    (l : W.Before L) (path : W.Path s V) (ht : s ≤ T) (m : W.Post M) :
    ‖f (L * bracket (W.K-W.J) V * M)‖ ≤
    S*exp (g s)*(c*(exp (v*s)-1)) := by
  have hF := h.uniform hs ht hg
  have hq := spread_sharp hw hb hv hF (by positivity)
  have hp := localCost_pos D R Λ.size_pos
  have hy := zero_le_one.trans hw.ge
  have hvp : 0 ≤ v := by rw [hv]; positivity
  have hxp : 0 ≤ exp (v*s)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg hvp path.nonneg))
  let q := S*exp (g s)*(exp (v*s)-1)
  have hqp : 0 ≤ q := by unfold q; positivity
  have hvol := zero_le_one.trans (volume_one D R)
  have hsite : 0 ≤ siteCost D d R := by unfold siteCost; positivity
  rw [W.K_sub,bracket,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib,
    Matrix.mul_sum,Matrix.sum_mul,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ Z : Λ.Region with ¬ Z ⊆ W.AB,
        siteCost D d R * volumeCost D R * q * (‖W.H.term Z‖ * ∑ i ∈ Z,w i) := by
      refine sum_le_sum fun Z hz => ?_
      by_cases hn : W.H.term Z = 0
      · simp [term,hn]
      have hZ := W.misses_A hn (mem_filter.mp hz).2
      have hm : ∀ i ∈ Z, w i ≤ ∑ j ∈ Z,w j :=
        fun i hi => single_le_sum (f := w) (fun j _ => (hw.pos j).le) hi
      have he := hq.local_comm path (.start l) (by simp) m hZ hm hqp
        (sum_nonneg fun j _ => (hw.pos j).le) (W.term_local Z) (W.H.range Z hn)
      rw [W.term_norm] at he
      apply he.trans_eq
      unfold q
      ring
    _ = siteCost D d R * volumeCost D R * W.charge w * q := by
      rw [← Finset.mul_sum,charge]; ring
    _ ≤ c*q := mul_le_mul_of_nonneg_right hc hqp
    _ = _ := by unfold q; ring

theorem Growth.improve (h : W.Growth f T g S) (hs : 1 ≤ S)
    (hf : W.Ordered f) (hg : MonotoneOn g (Set.Ici 0)) (h₀ : g 0 = 0)
    (hd : ∀ t, HasDerivAt g (c*(exp (v*t)-1)) t)
    (hw : W.Weight w y) (hb : 0 < b) (hv : v = 2*localCost D d R*y*b)
    (hc : siteCost D d R * volumeCost D R * W.charge w ≤ c)
    (path : W.Path s V) (ht : s ≤ T) (l : W.Before L) (m : W.Post M) :
    ‖f (L*V*M)‖ ≤ 1 + S*(exp (g s)-1) := by
  induction path generalizing L M with
  | start => simpa [h₀] using hf.start l m
  | kickA path hu hi ih =>
    rw [← Matrix.mul_assoc L]
    exact ih ht (l.kick hu) m
  | @kickBC s V i U path hu hi ih =>
    have e := ih ht (l.kick hu) ((Post.kick hu.adjoint hi).mul m)
    simpa only [Matrix.mul_assoc] using e
  | @run s V path u hu ih =>
    let B := fun t => 1+S*(exp (g (s+t))-1)
    let B' := fun t => S*exp (g (s+t))*(c*(exp (v*(s+t))-1))
    have db (t : ℝ) : HasDerivAt B (B' t) t := by
      have e := (hd (s+t)).comp t ((hasDerivAt_id' t).const_add s)
      simpa only [B,B',Function.comp_def,mul_one,mul_assoc] using
        (((e.exp.sub_const 1).const_mul S).const_add 1)
    have l' (r : ℝ) := l.mulAB (W.flow_local W.AB r) (norm_flow (W.gen_star _) _)
    have m' (r : ℝ) : W.Post (flow W.O r * M) :=
      (show W.Post (flow W.O r) from ⟨(W.flow_local _ _).mono inter_subset_right,
        norm_flow (W.gen_star _) _⟩).mul m
    have he := compare hu (W.factor_deriv f L M V u) db (by
      simp only [advance_zero,B,add_zero]; exact ih (by linarith) (l' _) (m' _))
      (fun t ht0 ht1 => h.rate (zero_le_one.trans hs) hg hw hb hv hc
        (l' _) (path.run t ht0) (by linarith) (m' _))
    simpa only [sub_self,flow_zero,mul_one,one_mul,B,advance] using he

theorem growth_closed (W : Λ.Window R b) (f : TestFn Λ) (T : ℝ) (g : ℝ → ℝ) :
    IsClosed {S : ℝ | W.Growth f T g S} := by
  apply isClosed_of_closure_subset
  intro S h t V L M path ht l m
  exact closure_minimal (s := {c : ℝ | W.Growth f T g c})
    (t := {c : ℝ | ‖f (L*V*M)‖ ≤ c*exp (g t)})
    (fun _ hc => hc path ht l m) (isClosed_le continuous_const (by fun_prop)) h

theorem grow (hf : W.Ordered f) (hg : MonotoneOn g (Set.Ici 0)) (h₀ : g 0 = 0)
    (hd : ∀ t, HasDerivAt g (c*(exp (v*t)-1)) t)
    (hw : W.Weight w y) (hb : 0 < b) (hv : v = 2*localCost D d R*y*b)
    (hc : siteCost D d R * volumeCost D R * W.charge w ≤ c) (hT : 0 ≤ T) :
    W.Growth f T g 1 := by
  have he (t : ℝ) (ht : 0 ≤ t) : 1 ≤ exp (g t) :=
    one_le_exp_iff.mpr (h₀.symm.trans_le (hg Set.self_mem_Ici ht ht))
  have hinit : ∃ S, 1 ≤ S ∧ W.Growth f T g S := by
    refine ⟨1+‖f‖,le_add_of_nonneg_right (norm_nonneg f),?_⟩
    intro t V L M path ht l m
    refine (f.le_opNorm _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (contract (contract l.norm path.norm) m.2)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity)
        (he t path.nonneg)))
  apply bootstrap hinit (growth_closed W f T g) (exp_pos (-g T))
    (by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (he T hT))
  intro S hs h t V L M path ht l m
  apply (h.improve hs hf hg h₀ hd hw hb hv hc path ht l m).trans
  have he' : exp (-g T) * exp (g t) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    linarith [hg path.nonneg hT ht]
  linarith [mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hs)]

theorem ordered_flow (hf : W.Ordered f) (hw : W.Weight w y)
    (hb : 0 < b) (hv : v = 2*localCost D d R*y*b) (hc' : 0 ≤ c)
    (hc : siteCost D d R * volumeCost D R * W.charge w ≤ c) (hT : 0 ≤ T) :
    ‖f (flow W.K T)‖ ≤ exp (c/v * (exp (v*T) - 1 - v*T)) := by
  have hp := localCost_pos D R Λ.size_pos
  have hy := zero_lt_one.trans_le hw.ge
  have hvp : 0 < v := by rw [hv]; positivity
  let g := fun t => c/v * (exp (v*t) - 1 - v*t)
  have hd (t : ℝ) : HasDerivAt g (c*(exp (v*t)-1)) t := by
    have a := (hasDerivAt_id' t).const_mul v
    convert (((a.exp.sub_const 1).sub a).const_mul (c/v)) using 1
    field_simp
  have hg : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ =>
      (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t).deriv]
    have ht' : 0 ≤ t := interior_subset ht
    exact mul_nonneg hc' (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg hvp.le ht')))
  have h := grow hf hg (by simp [g]) hd hw hb hv hc hT
    (Path.start.run T hT) (by simp) (Before.one W) (Post.flow W T)
  have e : flow W.T (-T) * flow W.T T = 1 := by simpa using flow_cancel (W.gen_star W.BC) (-T)
  simpa only [zero_add,mul_one,one_mul,Matrix.mul_assoc,e,g] using h

end JointAreaLaws.Box.Window
