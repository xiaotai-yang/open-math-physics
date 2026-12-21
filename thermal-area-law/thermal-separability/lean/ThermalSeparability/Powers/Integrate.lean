import ThermalSeparability.Powers.Flow

/-!
An endpoint estimate without differentiating an infimum.

Minimize over time as well as the factors, after subtracting a line
whose slope is strictly greater than the proposed bound. The minimum
can only occur at the final time. Continuity of one trial handles
the starting endpoint, including time zero.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {F G : Word A} {S : Plan A} {a b K : ℝ} {U : Flow A} {Z W : Op A}

structure Segment (S : Plan A) (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  lt : a < b
  nested : Nested S
  weights : ∀ t ∈ Set.Icc a b, Nonneg S t
  active : ∀ t ∈ Set.Ioo a b, Active S t

def SpeedLimit (S : Plan A) (H : Op A) (a b K : ℝ) :=
  ∀ t ∈ Set.Ioo a b, ∀ (ρ : State A), ρ.Faithful →
    ∀ F, shape F = S → Fitted ρ t F → speed H F ρ ≤ K

theorem Segment.band (g : Segment S a b) (U : Flow A) (h : X.PosDef)
    {s : ℝ} (hs : s ∈ Set.Icc a b) : Band S (U.run X) s b :=
  ⟨g.nonneg.trans hs.1,fun t ht => g.weights t ⟨hs.1.trans ht.1,ht.2⟩,U.run_pos h,U.cont X⟩

variable [Nonempty A]

theorem end_minimum (g : Segment S a b) (U : Flow A) (h : X.PosDef)
    (k : Represents S (U.run X a) F Z) :
    ∃ G W, Best S (U.run X b) b G W := by
  have hb := g.band U h (Set.right_mem_Icc.mpr g.lt.le)
  obtain ⟨t,ht,G,W,e,_⟩ := minimum hb (Set.right_mem_Icc.mpr le_rfl) (U.valid k b) (le_refl 0)
  rw [Set.Icc_self,Set.mem_singleton_iff] at ht
  exact ⟨G,W,ht ▸ e⟩

theorem integrated_strict (g : Segment S a b) (h : X.PosDef) (hk : SpeedLimit S U.H a b K)
    (hg : Best S (U.run X b) b G W) {w s : ℝ} (hw : 0 ≤ w) (hwk : K < w)
    (hs : s ∈ Set.Ioo a b) (k : Represents S (U.run X s) F Z) :
    total G b W - w*b ≤ total F s Z - w*s := by
  have band := g.band U h (Set.Ioo_subset_Icc_self hs)
  obtain ⟨t,ht,L,V,e,he⟩ := minimum band (Set.left_mem_Icc.mpr hs.2.le) k hw
  rcases ht.2.eq_or_lt with rfl|hlt
  · exact (sub_le_sub (hg.2.2 _ _ e.1) le_rfl).trans
      (he s (Set.left_mem_Icc.mpr hs.2.le) _ _ k)
  have hm : t ∈ Set.Ioo a b := ⟨hs.1.trans_le ht.1,hlt⟩
  have hp := g.nonneg.trans_lt hm.1
  have hf := e.fitted (g.weights _ (Set.Ioo_subset_Icc_self hm)) g.nested hp
  have ha : Active (shape L) t := e.1.1.symm ▸ g.active _ hm
  have hd := (U.trial_deriv e.1.2.2.1 hp hf ha).fun_sub ((hasDerivAt_id' t).const_mul w)
  rw [mul_one] at hd
  have hn := hk t hm _ (soft_faithful _ _) L e.1.1 hf
  have he' : ∀ᶠ u in 𝓝[>] t, U.trial L t V t - w*t ≤ U.trial L t V u - w*u := by
    rw [U.trial_self e.1.2.1]
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    exact he u ⟨ht.1.trans hu.1.le,hu.2.le⟩ _ _ (U.valid e.1 u)
  exact ((hn.trans_lt hwk).not_ge (sub_nonneg.mp (right_min hd he'))).elim

theorem integrate (g : Segment S a b) (h : X.PosDef) (hk : SpeedLimit S U.H a b K)
    (hK : 0 ≤ K) (k : Represents S (U.run X a) F Z) :
    ∃ G W, Best S (U.run X b) b G W ∧ total G b W ≤ total F a Z + K*(b-a) := by
  obtain ⟨G,W,hg⟩ := end_minimum g U h k
  refine ⟨G,W,hg,?_⟩
  have wgt : ∀ᶠ s in 𝓝[>] a, Nonneg (shape F) s := by
    rw [k.1]
    filter_upwards [Ioo_mem_nhdsGT g.lt] with s hs
    exact g.weights _ (Set.Ioo_subset_Icc_self hs)
  have ht := U.trial_limit k.2.2.1 k.2.1 g.nonneg (k.1.symm ▸ g.weights _ (Set.left_mem_Icc.mpr g.lt.le)) wgt
  have tw : Tendsto (fun s : ℝ => U.trial F a Z s + K*(b-s)) (𝓝[>] a) (𝓝 (total F a Z + K*(b-a))) :=
    ht.add ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul K)
  refine ge_of_tendsto tw ?_
  filter_upwards [Ioo_mem_nhdsGT g.lt] with s hs
  have tv : Tendsto (fun w => U.trial F a Z s + w*(b-s)) (𝓝[>] K)
      (𝓝 (U.trial F a Z s + K*(b-s))) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
  refine ge_of_tendsto tv ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hi := integrated_strict g h hk hg (hK.trans (le_of_lt hw)) hw hs (U.valid k s)
  unfold Flow.trial
  linarith only [hi]

end ThermalSeparability.Powers
