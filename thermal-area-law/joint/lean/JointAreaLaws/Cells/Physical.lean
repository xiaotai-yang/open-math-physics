import JointAreaLaws.Cells.Bulk
import JointAreaLaws.Links.Induction

/-! Physical interaction bound for a network of paths. The two end
spins are placed in the same cells as their controls. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

theorem coupling_error (m : ℕ) (w : ℝ) :
    Line.error m w = 2*((m:ℝ)+1)*Line.coupling m w := by
  have hh := Line.coupling_nn m w
  rw [← sq_eq_sq₀ (Line.error_nn _ _) (by positivity),Line.error,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  linear_combination -4*((m:ℝ)+1)*Line.coupling_sq m w

theorem coupling_small {m : ℕ} {w : ℝ} (h : Line.error m w ≤ 1/4) :
    Line.coupling m w ≤ 1 := by
  rw [coupling_error] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Line.coupling_nn m w)]

namespace Paths
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
  {D d k : ℕ} {Λ : Box D d} {n : I → ℕ} (P : Paths Λ n k) (e : X ≃ Λ.Config)
set_option maxHeartbeats 900000

theorem connect (i : I) (j : Fin (n i+1)) (A : Control X) {w : ℝ}
    (ha : Acts e {P.place i j} A.op) (hw : |w| ≤ 1) :
    Supply (P.pack e) ((w:ℂ) • (A.op ⊗ₖ coordinate (Segment n) (mem_univ i) (Spins.X j)))
      (fun z => atSite (P.place i j) 1 z) := by
  have hh : Acts (P.pack e) {P.place i j} (A.op ⊗ₖ coordinate (Segment n) (mem_univ i) (Spins.X j)) := by
    rw [← cross]
    exact (P.extra.old ha).mul (P.flip_acts e i j)
  have hM : (A.op ⊗ₖ coordinate (Segment n) (mem_univ i) (Spins.X j)).IsHermitian :=
    kron_adj A.adj (embed_hermitian _ (X_adj _))
  have hn : ‖A.op ⊗ₖ coordinate (Segment n) (mem_univ i) (Spins.X j)‖ ≤ 1 :=
    kron_small A.norm.le ((embed_norm _ _).trans_eq (X_norm _))
  have ht : P.site.InRange {P.place i j} 1 := by
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    simp [Box.distance,Nat.dist]
  have hc := Supply.term (hh.smul (w:ℂ)) (hM.smul (by simp [IsSelfAdjoint])) ht (r := 1)
    (by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_one₀ hw (norm_nonneg _) hn)
  apply hc.mono
  intro z
  change debit (Λ := Λ) {P.place i j} 1 z ≤ atSite (P.place i j) 1 z
  exact (show ∀ x y : Λ.Point,debit {x} 1 y ≤ atSite x 1 y by intros;simp [debit,atSite]) _ _

variable (L : Network I X) (Q : Paths Λ L.n k)

def aligned := ∀ i,EndsAt e (Q.place i 0) (Q.place i (Fin.last _)) (L.F i)

theorem live_supply (h : aligned e L Q) (i : I) (he : Line.error (L.n i) (L.w i) ≤ 1/4) :
    Supply (Q.pack e) (L.live (mem_univ i)) (fun z => 6*Q.load i z) := by
  have hc := coupling_small he
  have ha := Q.connect e i 0 (L.F i).A (w := Line.coupling (L.n i) (L.w i)) (h i).1
    (by rwa [abs_of_nonneg (Line.coupling_nn _ _)])
  have hb := Q.connect e i (Fin.last _) (L.F i).B (w := (L.line i).strength (L.w i)) (h i).2
    (by rwa [Line.strength_abs])
  have hh := (Q.bulk e i).add (ha.add hb)
  rw [path_entry] at hh
  rw [Network.live,Network.line,Spins.inlet_eq,Spins.outlet_eq]
  apply hh.mono
  intro z
  linarith [Q.load_one i 0 z,Q.load_one i (Fin.last _) z]

theorem physical {t : ℝ} (ht : 0 ≤ t) {f : Λ.Point → ℝ} (h : aligned e L Q)
    (he : ∀ i,Line.error (L.n i) (L.w i) ≤ 1/4) (hb : Supply e L.base f) :
    Supply (Q.pack e) (L.matrix t univ) (fun z => f z + 6*k*t) := by
  rw [Network.finish]
  have hh := Supply.sum (e := Q.pack e) univ (fun i => (t:ℂ) • L.live (mem_univ i))
    (fun i z => t*(6*Q.load i z)) (fun i _ => (live_supply e L Q h i (he i)).scale ht)
  refine ((Q.extra.extend hb).add hh).mono ?_
  intro z
  simp only [← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (Q.load_total z) ht]

end Paths
end JointAreaLaws.Cells
