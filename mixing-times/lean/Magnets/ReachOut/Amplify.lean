import Magnets.ReachOut.Origin
import Magnets.Coins.Product

/-!
# Amplifying a fixed positive arm probability

Choose the short scale close to the infimum of all arm probabilities.
Shorter trials are independent. The expected number which die before a
specified larger scale can be made small uniformly in that larger scale.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace ReachOut
variable {z : Site d} {M : ℕ} {ε δ : ℝ}

open Filter

lemma choose_scales (h : percolates d half) (b : 0 < ε) :
    ∃ M r : ℕ, ∀ n, exp (-(M:ℝ)*prob d r) + M*(prob d r - prob d n) ≤ ε := by
  obtain ⟨δ,k,u⟩ := h
  let S := Set.range (prob d)
  have l : BddBelow S := ⟨δ,by rintro _ ⟨n,rfl⟩; exact u n⟩
  have y := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const k)).eventually_le_const (half_pos b)
  obtain ⟨M,g,m⟩ := (y.and (eventually_ge_atTop 1)).exists
  have p : 0 < (M:ℝ) := by exact_mod_cast m
  have f : 0 < ε/2/M := by positivity
  obtain ⟨_,⟨r,rfl⟩,e⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (prob d))
    (lt_add_of_pos_right (sInf S) f)
  refine ⟨M,r,fun n => ?_⟩
  have v : prob d r - prob d n ≤ ε/2/M := by
    linarith only [e,csInf_le l (Set.mem_range_self n)]
  have j : δ ≤ prob d r := u r
  have w : exp (-(M:ℝ)*prob d r) ≤ ε/2 :=
    (exp_le_exp.mpr (by rw [neg_mul];exact neg_le_neg (mul_le_mul_of_nonneg_left j p.le))).trans g
  exact (add_le_add w ((le_div_iff₀' p).mp v)).trans_eq (add_halves _)

variable {s : Finset ℕ} {c : ℕ → Site d}

lemma independent (a : ∀ i ∈ s, ball (c i) (r+1) ⊆ Λ)
    (b : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ball (c i) (r+1)) (ball (c j) (r+1))) :
    chance half (axial Λ) (fun F => ∀ i ∈ s, ¬Long (c i) r F) ≤
      exp (-(s.card:ℝ)*prob d r) := by
  let L := fun i => axial (ball (c i) (r+1))
  let f := fun i F => flag (¬ Long (c i) r F)
  have i (j) (m : j ∈ s) : L j ⊆ axial Λ := axial_mono (a j m)
  have j (x) (h : x ∈ s) (y) (k : y ∈ s) (u : x ≠ y) : Disjoint (L x) (L y) :=
    disjoint_left.mpr fun _ v w => disjoint_left.mp (b x h y k u) (mem_axial.mp v).1.1
      (mem_axial.mp w).1.1
  have g (i) (_ : i ∈ s) : expect half (L i) (f i) ≤ 1 - prob d r := by
    change chance half (L i) (fun F => ¬ Long (c i) r F) ≤ _
    rw [chance_not]
    exact (congrArg (1-·) (point (Subset.refl _))).le
  apply le_trans (expect_le fair ?_)
    (independent_misses fair i j (fun _ _ _ _ => flag_nn _) g)
  intro F m
  split
  · rename_i q
    exact ge_of_eq (prod_eq_one fun k t => flag_yes
      (mt (short_arm m _ _).mpr (q k t)))
  exact prod_nonneg fun _ _ => flag_nn _

end ReachOut
end Percolation
end Magnets
