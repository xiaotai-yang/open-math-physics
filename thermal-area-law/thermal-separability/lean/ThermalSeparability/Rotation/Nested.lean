import ThermalSeparability.Rotation.Products

/-! The two-edge profile for any ordered list of equally weighted cuts.
For the induction, reduce the outer edge to the last cut, cancel its
weight and use the preceding strip estimate at an interior point. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

variable {L : List (Powers.Site B)}

def nested (L : List (Powers.Site B)) := L.Pairwise Powers.Site.Before

theorem cancel_last (ρ : State (A × B)) (P : Powers.Site B)
    (X : Op (A × B)) (z s : ℂ) :
    balance ρ P z (β ρ P (-s) * X * α ρ P s) = balance ρ P (z-s) X := by
  simp only [balance,α,β,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (liftPower _ _ z),lp_mul,lp_mul,sub_eq_add_neg,
    show s + -z = -(z + -s) by ring]

theorem inner_pos {n : ℕ} {z : ℂ} (hz : z.re = 1/2) :
    0 ≤ (z-z/(↑n+1:ℂ)).re ∧ (z-z/(↑n+1:ℂ)).re ≤ 1/2 := by
  have g : (↑n+1:ℂ) = ↑((n:ℝ)+1) := by push_cast;rfl
  rw [g,Complex.sub_re,Complex.div_ofReal_re,hz]
  have hp : 0 < (n:ℝ)+1 := by positivity
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])),
    sub_le_self _ (by positivity)⟩

theorem combined_hs (hp : ρ.Faithful) (h : nested L) (hn : L ≠ [])
    (hq : ∀ P ∈ L, P.Before Q) (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) :
    matHsNorm (combined ρ Q L z * ρ.eval sqrt) ≤ 1 := by
  induction L using List.reverseRecOn generalizing Q z with
  | nil => exact (hn rfl).elim
  | append_singleton L P ih =>
    apply weighted_lines (combined_path hp _ _) _ hl hr
    intro u
    have hP := hq P (by simp)
    rw [nested,List.pairwise_append] at h
    have hv : ∀ p ∈ L++[P], p.Before P := by
      intro p e
      rcases List.mem_append.mp e with e|e
      · exact h.2.2 p e P List.mem_cons_self
      rw [List.mem_singleton] at e;subst p;exact Powers.Site.Before.refl P
    rw [combined,switch hp (edge_re u) (chain_supported _ hv _) hP,
      chain_snoc,cancel_last,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    by_cases hL : L = []
    · subst L
      simp only [List.length_nil,Nat.cast_zero,zero_add,div_one,sub_self,chain_empty,
        balance,α,β,neg_zero,lp_zero hp,one_mul,root_hs,le_refl]
    have q := inner_pos (n := L.length) (edge_re u)
    have e := ih h.1 hL (fun p he => hv p (List.mem_append.mpr (.inl he))) q.1 q.2
    have hc : (L.length:ℂ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hL).ne'
    have hb : (L.length:ℂ)+1 ≠ 0 := by
      exact_mod_cast (Nat.succ_pos L.length).ne'
    rw [combined,show (edge u - edge u / ((L.length:ℂ)+1))/L.length =
      edge u / ((L.length:ℂ)+1) by field_simp;ring] at e
    exact e

def score (ρ : State (A × B)) (Q : Powers.Site B) (L : List (Powers.Site B)) (z : ℂ) :=
  ρ.mean (combined ρ Q L z)

omit [Nonempty A] in
theorem mean_hs (ρ : State B) (X : Op B) :
    ρ.mean X = matInner (ρ.eval sqrt) (X * ρ.eval sqrt) := by
  rw [matInner,root_star,←Matrix.mul_assoc,trace_mul_cycle,root_sq];rfl

theorem profile (hp : ρ.Faithful) (h : nested L) (hn : L ≠ [])
    (hq : ∀ P ∈ L, P.Before Q) :
    Analysis.Profile (score ρ Q L) (bill ρ Q L) := by
  have hm := combined_path hp Q L
  have b (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1/2) : ‖score ρ Q L z‖ ≤ 1 := by
    rw [score,mean_hs]
    exact (inner_bound _ _).trans (by rw [root_hs,one_mul]; exact combined_hs hp h hn hq hz hz')
  obtain ⟨M,d,em⟩ := hm.slope
  refine ⟨Powers.mean_diff _ hm.diff,⟨1,zero_le_one,b⟩,?_,?_,?_,?_⟩
  · rw [score,hm.start,State.mean_one]
  · rw [←em]
    exact trace_deriv (d.const_mul ρ.mat)
  · exact fun t => (Complex.re_le_norm _).trans (b _ (by simp) (by simp))
  · exact fun t => (Complex.re_le_norm _).trans (b _ (by simp) (by simp))

theorem norm_error (hp : ρ.Faithful) (h : nested L) (hn : L ≠ [])
    (hq : ∀ P ∈ L, P.Before Q) (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) :
    matHsNorm (ρ.eval sqrt - combined ρ Q L z * ρ.eval sqrt)^2 ≤
      2*(1-(score ρ Q L z).re) := by
  have e := pow_le_pow_left₀ (matHsNorm_nonneg _) (combined_hs hp h hn hq hl hr) 2
  rw [hs_diff,root_hs,score,mean_hs]
  unfold matInner at *
  linarith

end ThermalSeparability.Rotation
