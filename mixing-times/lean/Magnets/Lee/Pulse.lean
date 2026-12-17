import Magnets.Lee.Real

/-! # Stable local factors, including complex pulses -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

lemma Stable.scale (h : Stable s A) (v : z ≠ 0) : Stable s (z • A) := by
  intro F w
  rw [test_apply,Matrix.smul_mul,trace_smul,smul_eq_mul]
  exact mul_ne_zero v (h F w)

lemma Closed.scale (h : Closed s A) (v : z ≠ 0) : Closed s (z • A) :=
  h.induct (P:=fun M => Closed s (z • M))
    ((Closed.isClosed s).preimage (continuous_const.smul continuous_id')) fun _ p =>
      (p.scale v).closed

lemma Network.scale (h : Network s A) (v : t ≠ 0) : Network s ((t:ℂ) • A) :=
  ⟨h.signs,h.closed.scale (Complex.ofReal_ne_zero.mpr v),h.real.scale _⟩

lemma Stable.site (x : Λ) {Y : Op Bool}
    (p : ∀ v : V, pos (-s x.val) v → pos (-s x.val) (Y *ᵥ v)) : Stable s (atSite x Y) := by
  intro F w
  rw [test_apply,← weave_site,weave_mul,weave_trace]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases e : i = x
  · subst i
    obtain ⟨v,u,j,k,f⟩ := w x
    rw [if_pos rfl,f,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact opposite k (p v j)
  rw [if_neg e,one_mul]
  exact (w i).ne

lemma stable_pulse (s : ι → ℝ) (x : Λ) (p : Direction) (h : 0 ≤ z.im) :
    Stable s (1 + z • insert s x p) := by
  have k := Stable.site (s:=s) x (Y:=p.pulse (s x.val) z)
    fun _ j => p.preserves (s x.val) h j
  simpa only [Direction.pulse,map_add,map_one,map_smul,insert] using k

lemma pulse (g : Signs s) (x : Λ) (p : Direction) (t : ℝ) :
    Network s (1 + (t:ℂ) • insert s x p) :=
  ⟨g,(stable_pulse s x p (by simp)).closed,Plain.one.add ((plain_insert s x p).scale _)⟩

end Magnets.Lee
