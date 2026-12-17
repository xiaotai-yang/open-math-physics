import Magnets.Lee.Slope
import Magnets.Lee.Multiply

/-! # Closing every unused site and retaining one direction -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def insert (s : ι → ℝ) (x : Λ) (p : Direction) :=
  atSite x (p.mark (s x.val))

lemma Stable.slope (h : Stable s A) (g : Signs s) (x : Λ) (p : Direction) :
    0 ≤ (trace A * conj (trace (A*insert s x p))).im := by
  let U := fun r (i : Λ) => wire (s i.val) r
  let f := fun (Y : Op Bool) (r : ℝ) => test A (weave (Function.update (U r) x Y))
  have c (Y : Op Bool) : Continuous (f Y) := by
    refine (test A).continuous_of_finiteDimensional.comp (weave_cont.comp
      (show Continuous (fun r => Function.update (U r) x Y) from continuous_pi ?_))
    intro i
    by_cases e : i = x
    · subst i;simp only [Function.update_self];exact continuous_const
    simp only [Function.update_of_ne e]
    exact wire_cont _
  have l (Y : Op Bool) : f Y 1 = trace (A*atSite x Y) := by
    have u : Function.update (U 1) x Y = fun i => if i=x then Y else 1 := by
      funext i
      by_cases e : i = x
      · subst i;rw [Function.update_self,if_pos rfl]
      rw [Function.update_of_ne e,if_neg e]
      exact wire_limit (g _)
    unfold f
    rw [u,weave_site,test_apply]
  have b (r : ℝ) (v : r ∈ Set.Ioo (0:ℝ) 1) :
      0 ≤ (f 1 r * conj (f (p.mark (s x.val)) r)).im := by
    apply p.trace_slope (g x.val) ((test A).comp (weaveAt (U r) x))
    intro Z j
    apply Nonvanishing.partial h g ⟨v.1.le,v.2⟩ (univ.erase x)
      (F:=Function.update (U r) x Z)
    · intro i e
      rw [Function.update_of_ne (mem_erase.mp e).1]
    intro i e
    have t : i = x := by simpa using e
    rwa [t,Function.update_self]
  have e := edge_limit continuous_const (by have := c 1;have := c (p.mark (s x.val));fun_prop) b
  simpa only [l,map_one,mul_one,insert] using e

theorem Closed.slope (h : Closed s A) (g : Signs s) (x : Λ) (p : Direction) :
    0 ≤ (trace A * conj (trace (A*insert s x p))).im := by
  refine h.induct (P:=fun M => 0 ≤ (trace M * conj (trace (M*insert s x p))).im) ?_
    (fun _ k => k.slope g x p)
  exact isClosed_le continuous_const (by fun_prop)

end Magnets.Lee
