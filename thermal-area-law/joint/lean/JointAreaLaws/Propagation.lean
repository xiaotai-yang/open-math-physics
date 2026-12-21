import JointAreaLaws.Comparison
import JointAreaLaws.Temperature

/-! Propagate a commutator by one interaction, keeping a single-site test
at every internal step. All estimates are for one fixed final functional. -/
noncomputable section
namespace JointAreaLaws.Box.Window
open Gibbs Matrix CkgGap Finset Real
open scoped Matrix.Norms.L2Operator

variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (W : Λ.Window R b)
  (f : TestFn Λ) (T : ℝ)

def Uniform (F : ℝ) : Prop :=
  ∀ ⦃t V L M⦄, W.Path t V → t ≤ T → W.Before L → W.Post M → ‖f (L*V*M)‖ ≤ F

def Spread (w : Λ.Point → ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ ⦃p s L V M i U⦄, W.After p L → W.Path s V → p+s ≤ T → W.Post M →
    i ∈ W.BC → Λ.Gate i U → ‖f (L * bracket U V * M)‖ ≤ q s * w i

def evalMul (L M : Op Λ.Config) : Op Λ.Config →ₗ[ℂ] ℂ :=
  f.toLinearMap.comp ((LinearMap.mulRight ℂ M).comp (LinearMap.mulLeft ℂ L))

def evalComm (L V M : Op Λ.Config) : Op Λ.Config →ₗ[ℂ] ℂ :=
  (evalMul f L M).comp (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V)

def volumeCost (D R : ℕ) : ℝ := (↑((2*R+1)^D : ℕ) : ℝ)
def localCost (D d R : ℕ) : ℝ := 2 * siteCost D d R * volumeCost D R

theorem volume_one (D R : ℕ) : 1 ≤ volumeCost D R := by
  unfold volumeCost
  exact_mod_cast Nat.one_le_pow D _ (by omega)

theorem localCost_pos (D R : ℕ) (hd : 1 ≤ d) : 0 < localCost D d R := by
  unfold localCost volumeCost siteCost
  positivity

variable {W f T} {p s F K a : ℝ} {w : Λ.Point → ℝ} {q : ℝ → ℝ}
  {L V M X U : Op Λ.Config} {Z : Λ.Region}

theorem Uniform.insert (h : W.Uniform f T F) (l : W.After p L) (v : W.Path s V)
    (ht : p+s ≤ T) (m : W.Post M) {n : ℕ} (hx : Λ.Circuit Z n X) :
    ‖f (L * (X*V) * M)‖ ≤ F := by
  obtain ⟨L',V',M',hl,hv,hm,he⟩ := (l.circuit hx).merge v m
  rw [← Matrix.mul_assoc L X V,he]
  exact h hv (by linarith) hl hm

theorem Uniform.local_mul (h : W.Uniform f T F) (l : W.After p L) (v : W.Path s V)
    (ht : p+s ≤ T) (m : W.Post M) (hF : 0 ≤ F) (hx : Λ.Supported Z X)
    (hz : Λ.InRange Z R) :
    ‖f (L * (X*V) * M)‖ ≤ siteCost D d R * ‖X‖ * F := by
  let g := (evalMul f L M).comp (LinearMap.mulRight ℂ V)
  have he := local_test hx g hF (fun _ hp => h.insert l v ht m hp)
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (basis_cost Λ.size_pos hz) (norm_nonneg _)) hF)

theorem Spread.circuit (h : W.Spread f T w q) (v : W.Path s V)
    (l : W.After p L) (ht : p+s ≤ T) (m : W.Post M)
    (hz : Z ⊆ W.BC) (hw : ∀ i ∈ Z, w i ≤ a) (hq : 0 ≤ q s)
    {n : ℕ} (hx : Λ.Circuit Z n X) :
    ‖f (L * bracket X V * M)‖ ≤ n * (q s * a) := by
  induction hx generalizing L M with
  | one => simp [bracket]
  | @cons i U n Y hi hu hy ih =>
    have hm : W.Post (Y*M) :=
      (show W.Post Y from ⟨hy.localOp.mono hz,(opNorm_unitary hy.unit).le⟩).mul m
    have e : L * bracket (U*Y) V * M =
        (L*U) * bracket Y V * M + L * bracket U V * (Y*M) := by
      unfold bracket
      noncomm_ring
    rw [e,map_add,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (ih (l.kick hu) m)
      ((h l v ht hm (hz hi) hu).trans (mul_le_mul_of_nonneg_left (hw i hi) hq)))

theorem Spread.local_comm (h : W.Spread f T w q) (v : W.Path s V)
    (l : W.After p L) (ht : p+s ≤ T) (m : W.Post M)
    (hz : Z ⊆ W.BC) (hw : ∀ i ∈ Z, w i ≤ a) (hq : 0 ≤ q s) (ha : 0 ≤ a)
    (hx : Λ.Supported Z X) (hr : Λ.InRange Z R) :
    ‖f (L * bracket X V * M)‖ ≤ siteCost D d R * ‖X‖ * (volumeCost D R * (q s * a)) := by
  have hg := local_test hx (evalComm f L V M) (show 0 ≤ (Z.card:ℝ) * (q s*a) by positivity)
    (fun _ hX => h.circuit v l ht m hz hw hq hX)
  have hcard : (Z.card:ℝ) ≤ volumeCost D R := by unfold volumeCost; exact_mod_cast card_range hr
  apply hg.trans
  have hb := basis_cost Λ.size_pos hr
  have hc : 0 ≤ siteCost D d R := by unfold siteCost; positivity
  gcongr

theorem bracket_norm {i : Λ.Point} (hu : Λ.Gate i U) (X : Op Λ.Config) :
    ‖bracket U X‖ ≤ 2*‖X‖ := by
  refine (norm_sub_le _ _).trans ?_
  simpa [hu.norm,two_mul] using add_le_add (norm_mul_le U X) (norm_mul_le X U)

/-- A finite set of scalar inequalities used for propagation. -/
structure Weight (W : Λ.Window R b) (w : Λ.Point → ℝ) (y : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  ratio : ∀ i ∈ W.BC, ∀ j ∈ W.BC, Λ.distance i j ≤ R → w j ≤ y*w i
  hit : ∀ i ∈ W.BC, ∀ j ∈ W.A, Λ.distance i j ≤ R → 1 ≤ y*w i
  ge : 1 ≤ y

def stepTerm (W : Λ.Window R b) (U V : Op Λ.Config) (Z : Λ.Region) :=
  bracket U (W.term Z) * V - V * (if Z ⊆ W.BC then bracket U (W.term Z) else 0)

theorem step_sum (W : Λ.Window R b) (U V : Op Λ.Config) :
    bracket U W.K * V - V * bracket U W.T = ∑ Z, W.stepTerm U V Z := by
  have he (s : Finset Λ.Region) :
      bracket U (∑ Z ∈ s, W.term Z) = ∑ Z ∈ s, bracket U (W.term Z) := by
    simp only [bracket,Matrix.mul_sum, Matrix.sum_mul,sum_sub_distrib]
  rw [W.K_sum,he,T,gen,he,sum_filter,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib]
  rfl

theorem step_bound {y : ℝ} (hw : W.Weight w y) (uf : W.Uniform f T F)
    (sp : W.Spread f T w q) (l : W.After p L) (v : W.Path s V) (ht : p+s ≤ T)
    (m : W.Post M) {i : Λ.Point} (hi : i ∈ W.BC) (hu : Λ.Gate i U)
    (hF : 0 ≤ F) (hq : 0 ≤ q s) (Z : Λ.Region) :
    ‖f (L * W.stepTerm U V Z * M)‖ ≤
      if i ∈ Z then (F+q s)*localCost D d R*y*w i*‖W.H.term Z‖ else 0 := by
  by_cases hz : i ∈ Z
  · rw [if_pos hz]
    by_cases hn : W.H.term Z = 0
    · simp [stepTerm,term,hn,bracket]
    have hr := W.H.range Z hn
    have hX : Λ.Supported Z (bracket U (W.term Z)) :=
      ((hu.localOp.mono_singleton hz).mul (W.term_local _)).sub
        ((W.term_local _).mul (hu.localOp.mono_singleton hz))
    have hc : 0 ≤ siteCost D d R := by unfold siteCost; positivity
    have hv := volume_one D R
    have hvol := zero_le_one.trans hv
    have hy := zero_le_one.trans hw.ge
    have hp := hw.pos i
    have hh := bracket_norm hu (W.term Z)
    rw [term_norm] at hh
    unfold stepTerm localCost
    split
    · rename_i hs
      have hle := sp.local_comm v l ht m hs
        (fun j hj => hw.ratio i hi j (hs hj) (hr i hz j hj)) hq (by positivity) hX hr
      apply hle.trans
      calc
        _ ≤ siteCost D d R * (2 * ‖W.H.term Z‖) * (volumeCost D R * ((F+q s)*(y*w i))) :=
          by gcongr; linarith
        _ = _ := by ring
    · rename_i hs
      rw [Matrix.mul_zero,sub_zero]
      obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hs
      have he := hw.hit i hi j (by simpa [BC] using hj') (hr i hz j hj)
      refine (uf.local_mul l v ht m hF hX hr).trans ?_
      calc
        _ ≤ siteCost D d R * (2*‖W.H.term Z‖) * ((F+q s)*(volumeCost D R*(y*w i))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hh hc) _ hF (by positivity)
          exact (le_add_of_nonneg_right hq).trans (le_mul_of_one_le_right
            (by positivity) (one_le_mul_of_one_le_of_one_le hv he))
        _ = _ := by ring
  · have he : bracket U (W.term Z) = 0 :=
      sub_eq_zero.mpr (hu.localOp.comm_singleton (W.term_local _) hz)
    simp [stepTerm,hz,he]

theorem propagate {y : ℝ} (hw : W.Weight w y) (uf : W.Uniform f T F)
    (sp : W.Spread f T w q) (l : W.After p L) (v : W.Path s V) (ht : p+s ≤ T)
    (m : W.Post M) {i : Λ.Point} (hi : i ∈ W.BC) (hu : Λ.Gate i U)
    (hF : 0 ≤ F) (hq : 0 ≤ q s) :
    ‖f (L * (bracket U W.K * V - V * bracket U W.T) * M)‖ ≤
    (F+q s)*localCost D d R*y*w i*b := by
  rw [W.step_sum, Matrix.mul_sum,Matrix.sum_mul,map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun Z _ =>
    step_bound hw uf sp l v ht m hi hu hF hq Z)).trans ?_)
  rw [← sum_filter, ← Finset.mul_sum]
  have := localCost_pos D R Λ.size_pos
  have := zero_le_one.trans hw.ge
  have := hw.pos i
  exact mul_le_mul_of_nonneg_left (W.H.strength i) (by positivity)

end JointAreaLaws.Box.Window
