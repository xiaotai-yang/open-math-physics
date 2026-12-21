import ThermalSeparability.Receivers.Finite
import ThermalSeparability.Quantum.Approximation

/-!
# A dimension-free sum of squared advantages

An arbitrary family of disjoint receiver tests earns at most 80 times
the mutual information with the reference. There are no assumptions
of symmetry, identical tests, or invertible receiver states.
-/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Predict Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

variable {R W B : Type} [Fintype R] [Fintype W] [Fintype B]
  [DecidableEq R] [DecidableEq W] [DecidableEq B]
  {d n : ℕ} {H : ℝ} {f : Panel R W}

def attainable (R : Type) [Fintype R] [DecidableEq R] (d : ℕ) (H : ℝ) : Set ℝ :=
  {x | ∃ (W : Type) (_fw : Fintype W) (_dw : DecidableEq W) (n : ℕ)
      (f : Panel R W) (ρ : State (R × W)), Family R d n f ∧ mutualInfo ρ < H ∧ x = f ρ.mat}

theorem bounded (R : Type) [Fintype R] [DecidableEq R] (d : ℕ) (H : ℝ) :
    BddAbove (attainable R d H) := by
  refine ⟨reserve R d,?_⟩
  rintro x ⟨W,fw,dw,n,f,ρ,hf,_,rfl⟩
  exact finite_score hf ρ

def best (R : Type) [Fintype R] [DecidableEq R] (d : ℕ) (H : ℝ) :=
  sSup (attainable R d H)

theorem achieved (hf : Family R d n f) (ρ : State (R × W)) (hh : mutualInfo ρ < H) :
    f ρ.mat ≤ best R d H :=
  le_csSup (bounded R d H) ⟨W,inferInstance,inferInstance,n,f,ρ,hf,hh,rfl⟩

theorem improve (hf : Family R d n f) {ρ : State ((R × B) × W)}
    (hp : ρ.Faithful) (hh : mutualInfo (ungroup ρ) < H) :
    f (rimState ρ).mat ≤ 4/5 * best R d H + 16 * conditional ρ := by
  induction n using Nat.strong_induction_on generalizing W B with
  | h n ih =>
    rcases alternative hf hp with hg|hm
    · obtain ⟨g,hg,h⟩ := hg
      have he : f (rimState ρ).mat / 4 ≤ best R d H - f (rimState ρ).mat := by
        apply h.bound
        intro t
        obtain ⟨ν,hν,hl,hr⟩ := double hp t
        have ht := achieved (Family.join (Equiv.refl (W × W)) hf hg) ν (hν.trans_lt hh)
        rw [plus_pair,hl,hr] at ht
        linarith
      linarith [conditional_all ρ]
    · obtain ⟨P,U,fp,fu,dp,du,e,k,g,hk,hg,he⟩ := hm
      have hp' : (shift ρ e).Faithful := faithful_relabel hp _
      have hh' : mutualInfo (ungroup (shift ρ e)) < H := by rwa [shift_total]
      have hu := ih k hk hg hp' hh'
      rw [shift_rim] at hu
      linarith only [hu,he,shift_cost ρ e]

def withUnit (ρ : State (R × W)) : State ((R × Unit) × W) :=
  ρ.relabel ((Equiv.prodUnique R Unit).prodCongr (Equiv.refl W))

theorem unit_rim (ρ : State (R × W)) : (rimState (withUnit ρ)).mat = ρ.mat := by
  rw [rimState,left_mat,withUnit,State.relabel_mat,State.relabel_mat]
  ext i j : 1
  rw [matPtrace2,Fintype.sum_unique]
  rfl

theorem unit_info (ρ : State (R × W)) :
    mutualInfo (ungroup (withUnit ρ)) = mutualInfo ρ := by
  let e := Equiv.uniqueProd W Unit
  have he : (ungroup (withUnit ρ)).mat = (onRight ρ e).mat := by
    simp only [ungroup,withUnit,onRight,State.relabel_mat]; rfl
  exact (mi_congr he).trans (onRight_info ρ e)

theorem uniform_faithful (hf : Family R d n f) {ρ : State (R × W)}
    (hp : ρ.Faithful) (hh : mutualInfo ρ < H) :
    f ρ.mat ≤ 4/5 * best R d H + 16 * H := by
  have h : mutualInfo (ungroup (withUnit ρ)) < H := by rwa [unit_info]
  have he := improve (ρ := withUnit ρ) hf (faithful_relabel hp _) h
  rw [unit_rim] at he
  rw [(mi_chain (withUnit ρ)).1] at h
  linarith [mutual_nonneg (left (withUnit ρ))]

theorem uniform_all (hf : Family R d n f) (ρ : State (R × W)) (hh : mutualInfo ρ < H) :
    f ρ.mat ≤ 4/5 * best R d H + 16 * H := by
  letI : Nonempty R := (nonempty_state ρ).map Prod.fst
  letI : Nonempty W := (nonempty_state ρ).map Prod.snd
  apply le_of_tendsto (regular_test ρ f)
  filter_upwards [(regular_info ρ).eventually (gt_mem_nhds hh)] with m hm
  exact uniform_faithful hf (regular_faithful ρ m) hm

/-- The same bound holds after taking the supremum over all finite
numbers of receivers, hence the preliminary dimension factor vanishes. -/
theorem best_le (hne : (attainable R d H).Nonempty) : best R d H ≤ 80*H := by
  have h : best R d H ≤ 4/5 * best R d H + 16 * H := by
    apply csSup_le hne
    rintro x ⟨W,fw,dw,n,f,ρ,hf,hh,rfl⟩
    exact uniform_all hf ρ hh
  linarith

/-- The squared-advantages bound in the revised proof. Each
leaf can choose its own optimal nonnegative weight. -/
theorem monogamy (hf : Family R d n f) (ρ : State (R × W)) :
    f ρ.mat ≤ 80 * mutualInfo ρ := by
  by_contra! hn
  let H := (f ρ.mat / 80 + mutualInfo ρ)/2
  have hh : mutualInfo ρ < H := by unfold H;linarith
  have hne : (attainable R d H).Nonempty :=
    ⟨f ρ.mat,W,inferInstance,inferInstance,n,f,ρ,hf,hh,rfl⟩
  exact ((achieved hf ρ hh).trans (best_le hne)).not_gt (by unfold H;linarith)

end ThermalSeparability.Receivers
