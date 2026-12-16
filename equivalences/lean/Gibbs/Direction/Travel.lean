import Gibbs.Expansion.Uniform

/-! # Transporting radius moments through either unitary conjugation -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Direction
open Refinement Contract Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {C : ℝ} {G : Layout d} {I : Region d} {i : I ⊆ Λ} {W U V : Op (D.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] {τ : State κ}


lemma enlarge (d m : ℕ) (h : 0 < C) (c : ℝ) :
    profile d C c m * (1+((2*(2*m):ℕ):ℝ))^d ≤ Interchange.decay d (2*(2*m)) m C c :=
  le_add_of_nonneg_right (by unfold profile;positivity)

lemma backwards {U : Op μ} (h : U ∈ unitary _) (A : Op μ) : ‖back U A‖ = ‖A‖ := by
  rw [back,CStarRing.norm_mul_mem_unitary _ h,
    CStarRing.norm_mem_unitary_mul _ (show Uᴴ ∈ unitary _ from Unitary.star_mem h)]

lemma spreads (g : W ∈ unitary _) (q : QuasiLocal D W C c) (h : 0 < C) :
    Spreads D (Λ:=Λ) (act W) C c := by
  refine ⟨fun A => (act_norm g A).le,?_,?_⟩
  · intro A B
    rw [←act_sub]
    exact (act_norm g _).le
  intro x m A l n k
  obtain ⟨V,t,r⟩ := q m
  have e := (r (Parent.idOp _) (placed (Parent.idOp _) l) (each_small Λ x (2*m))).1
  rw [dist_comm,dist_eq_norm] at e
  exact ⟨_,(local_act t l).up (double_hood (by omega)) hood_sub,
    e.trans (mul_le_mul_of_nonneg_right (enlarge d m h c) (norm_nonneg _))⟩

lemma pulls (g : W ∈ unitary _) (q : QuasiLocal D W C c) (h : 0 < C) :
    Spreads D (Λ:=Λ) (back W) C c := by
  refine ⟨fun A => (backwards g A).le,?_,?_⟩
  · intro A B
    rw [back,back,←Matrix.sub_mul,←Matrix.mul_sub]
    exact (backwards g _).le
  intro x m A l n k
  obtain ⟨V,t,r⟩ := q m
  have e := (r (Parent.idOp _) (placed (Parent.idOp _) l) (each_small Λ x (2*m))).2
  rw [dist_comm,dist_eq_norm] at e
  exact ⟨_,(t.pull hood_sub l).up (double_hood (by omega)) hood_sub,
    e.trans (mul_le_mul_of_nonneg_right (enlarge d m h c) (norm_nonneg _))⟩

end Gibbs.Direction
