import JointAreaLaws.Shadow.Euler
import JointAreaLaws.Shadow.Matrices

/-! Operator-norm control from the stored entries. A second local program may read the rational representative exactly while using a different working precision. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates CkgGap Kernel
variable {I : Type} {G : Gauge I} {X : I → Type} [∀ i,Fintype (X i)]
    {S : Shape G X} {A : ∀ i,Op (X i)} {b : I → ℝ} {n : I → ℕ}

def realize {X : Type} (v : X × X → Gaussian) : Op X :=
  Matrix.of fun i j => value (v (i,j))

theorem norm_from_entries {X : Type} [Fintype X] [DecidableEq X] (A : Op X) {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ i j,‖A i j‖ ≤ x) : ‖A‖ ≤ Fintype.card X*x := by
  apply (op_le_hs A).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [matHsNorm_sq,matHsNormSq_eq_sum]
  calc
    _ ≤ ∑ _i : X,∑ _j : X,x^2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h _ _) _
    _ = _ := by rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul];ring

theorem Acc.tiny (h : Calc G.C n) (hs : Small G.C.r n) :
    Acc G fun i => Rates.tiny (n i) := by
  let v (i) := (2^n i:ℚ)⁻¹
  have hv : Calc G.C v :=
    ((Calc.const _ 1).qdiv ((Calc.const _ 2).qpow h hs)).congr fun _ => one_div _
  have eq (i) : (v i:ℝ) = Rates.tiny (n i) := by unfold v Rates.tiny;push_cast;rfl
  apply (Acc.exactRat hv ((Moderate.const G.w 1).mono ?_)).congr eq
  intro i
  rw [eq,abs_of_pos (tiny_pos _)]
  exact Numeric.penalty_le _

theorem Values.refresh_exact {v : ∀ i,X i → Gaussian}
    (hc : Calc G.C fun i => table (S.e i) (v i))
    (hb : Light G (fun i x => value (v i x))) :
    Values S.fresh (fun j x => value (v j.1 x)) := by
  let f (x : Σ j : I × ℕ,X j.1) := (⟨x.1.1,x.2⟩ : Sigma X)
  have he := Moderate.pull hb f
  exact Values.of_compute (v := fun j => v j.1) (G.ext.lift hc)
    (he.enlarge (G.widen.reindex Sigma.fst)) ((Loss.zero _ _).mono fun _ => by simp)

variable [∀ i,DecidableEq (X i)]

theorem grid_error {V : ∀ i,Op (X i)}
    (h : Loss (fun j : Σ i,X i × X i => G.w j.1) (fun j => G.p j.1)
      (fun j => ‖V j.1 j.2.1 j.2.2 - A j.1 j.2.1 j.2.2‖)) (S : Shape G X) :
    Loss G.w G.p fun i => ‖V i - A i‖ := by
  obtain ⟨k,hk⟩ := Moderate.limit h
  have hb := (Moderate.nat S.small).mul (Moderate.power (G.small k)) (by intros;positivity)
  apply Moderate.mono hb
  intro i
  have hh : ∀ x y,‖(V i-A i) x y‖ ≤ 2^(G.limit k i) / 2^(G.p i) := by
    intro x y;rw [le_div_iff₀ (by positivity),mul_comm]
    exact hk ⟨i,x,y⟩
  have ht := norm_from_entries (V i-A i) (by positivity) hh
  exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^(G.p i))).trans_eq (by
    field_simp)

theorem Grid.extract (h : Grid S S A) :
    ∃ V : ∀ i,Op (X i), Loss G.w G.p (fun i => ‖V i-A i‖) ∧
      Grid S.fresh S.fresh (fun j => V j.1) := by
  obtain ⟨v,hv,he⟩ := Values.compute (S := S.prod S)
    (a := fun i x => A i x.1 x.2) h
  have hm := Values.bound (S := S.prod S) (a := fun i x => A i x.1 x.2) h
  have hx : Light G (fun i j => value (v i j)) := by
    apply ((he.moderate (fun _ => norm_nonneg _)).add hm).mono
    intro j
    exact sub_le_iff_le_add.mp (norm_sub_norm_le _ _)
  exact ⟨fun i => realize (v i),grid_error he S,Values.refresh_exact
    (S := S.prod S) hv hx⟩

theorem Grid.close {P : ∀ i,Op (X i)} (ha : Moderate G.w fun i => ‖A i‖)
    (hp : Grid S.fresh S.fresh (fun j => P j.1))
    (he : Loss G.w G.p fun i => ‖P i-A i‖) : Grid S S A := by
  let z (i : I) (x : X i × X i) := P i x.1 x.2
  obtain ⟨v,hv,hq⟩ := Values.refresh (S := S.prod S) (F := z) hp
  apply Values.of_compute (v := v) hv
  · exact (ha.pull Sigma.fst).mono fun _ => entry_le_norm _ _ _
  refine (((Loss.tiny G.w G.p).add he).pull Sigma.fst).mono fun j => ?_
  exact (norm_sub_le_norm_sub_add_norm_sub _ (z j.1 j.2) _).trans
    (add_le_add (hq _ _) (entry_le_norm (P j.1 - A j.1) _ _))


end JointAreaLaws.Shadow
