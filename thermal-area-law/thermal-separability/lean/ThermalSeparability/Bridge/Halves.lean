import ThermalSeparability.Bridge.Combine

/-! Retain the specified end regions. The middle cut fills its
entire side in each application, even if the outer ends are sparse. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C G : Λ.Region} {b ε : ℝ}
  (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G)


variable {q B T K : ℝ} {m : ℕ} {H : Λ.Local R b} (P : Strip Λ A C l p)

def first {n : ℕ} (hn : n ≤ l) : Strip Λ A (P.front n)ᶜ n p where
  level := P.level
  lip := P.lip
  start := P.start
  stop _ hy := lt_of_not_ge (fun t => mem_compl.mp hy (P.mem_front.mpr t))
  width i hi hi' := P.width i hi (hi'.trans hn)

def last {n i : ℕ} (hn : i+n ≤ l) : Strip Λ (P.front i) C n p where
  level x := P.level x - i
  lip x y := by have := P.lip x y;omega
  start x hx := Nat.sub_eq_zero_of_le (P.mem_front.mp hx)
  stop y hy := by have := P.stop y hy;omega
  width k hk hv := by
    apply le_trans _ (P.width (i+k) (by omega) (by omega))
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    omega

include P in
theorem halves (w : Zone H m p q B T K) (hl : 8*m ≤ l)
    (ha : A.Nonempty) (hc : C.Nonempty) (dis : Disjoint A C) :
    Approx (joint Λ H.σ dis) (finalCost*B*√q) := by
  have n : 4*m ≤ l := by omega
  have g : C ⊆ (P.front (4*m))ᶜ := P.end_outside n
  apply combine (first P n).reverse _ w ha hc dis (P.disjoint_end (4*m)) g
  rw [compl_compl]
  exact last P (by omega)

end ThermalSeparability.Bridge
