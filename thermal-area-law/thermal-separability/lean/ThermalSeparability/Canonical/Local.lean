import ThermalSeparability.Canonical.Balance
import ThermalSeparability.StripInformation

/-! Changing tensor coordinates in the real-time locality bound.
The outer region can be any subset of the opposite end. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

section
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq I] in
theorem col_relabel (e : Y ≃ X) (F : I → Op X) :
    ‖col (fun i => renameOp e (F i))‖ = ‖col F‖ := by
  have h : ‖renameOp e ((col F)ᴴ * col F)‖ = ‖(col F)ᴴ * col F‖ := by
    rw [←opNorm,←opNorm,←sx_zero,←sx_zero ((col F)ᴴ*col F)]
    exact sx_relabel _ _ _
  rw [col_cross,map_sum] at h
  simp only [map_mul,embed_star,←col_cross] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,←l2_opNorm_conjTranspose_mul_self,←l2_opNorm_conjTranspose_mul_self]
  exact h

omit [DecidableEq I] in
theorem rotate_relabel (e : Y ≃ X) (F : I → Op X) (U V : Op X) :
    ‖col (rotate (renameOp e U) (fun i => renameOp e (F i)) -
          rotate (renameOp e V) (fun i => renameOp e (F i)))‖ =
    ‖col (rotate U F) - col (rotate V F)‖ := by
  rw [←col_sub,←col_relabel e (rotate U F-rotate V F)]
  simp only [Pi.sub_apply,rotate,map_sub,map_mul,embed_star]
  rfl

end

theorem gap_exists (ha : A.Nonempty) (hc : C.Nonempty) :
    ∃ r, Λ.Gap A C r := by
  obtain ⟨⟨x,y⟩,e,g⟩ := exists_min_image (A ×ˢ C) (fun p => Λ.distance p.1 p.2) (ha.product hc)
  exact ⟨_,⟨x,(mem_product.mp e).1,y,(mem_product.mp e).2,rfl⟩,
    fun a h b k => g (a,b) (mem_product.mpr ⟨h,k⟩)⟩

def rate (D d R : ℕ) := 2*volumeCost D R*3^D*speed D d R

theorem rate_pos (D R : ℕ) (hd : 1 ≤ d) : 0 < rate D d R := by
  have a := speed_pos D R hd
  have e := zero_lt_one.trans_le (volume_one D R)
  unfold rate;positivity

def restricted (H : Λ.Local R b) (A C : Λ.Region) (t : ℝ) :=
  splitAt Λ A (inside H Cᶜ (-t))

theorem restricted_cont (H : Λ.Local R b) (A C : Λ.Region) : Continuous (restricted H A C) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op Λ.Config)
  have f := (splitAt Λ A).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  apply f.comp
  unfold inside
  exact NormedSpace.exp_continuous.comp (by fun_prop)

theorem to_flow (H : Λ.Local R b) (hR : 0 < R) (hb : 0 < b)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ l) (dis : Disjoint A Z)
    (hg : Λ.Gap (P.front i) Z r) (hr : R < r) {T E : ℝ} (he : 0 ≤ E)
    (hc : speed D d R * b * T ≤ (r:ℝ)/R)
    (ht : rate D d R * p*b*exp (-(r:ℝ)/R) ≤ E) :
    FlowOn (Λ.onCut A H.σ) ((P.buffers i).add (Λ.Basis A)) ((frame dis).add (Λ.Basis A))
      (restricted H A Z) T E := by
  refine ⟨restricted_cont _ _ _,fun t => embed_unitary _ (inside_unit H _ _),
    fun t => (add_range dis _).mpr (inside_supported _ _ _),he,?_⟩
  intro t hT I _ _ F hf
  let G := fun i => renameOp (Λ.split A).symm (F i)
  have e : (fun i => splitAt Λ A (G i)) = F := by
    funext u
    ext a b
    simp [splitAt,renameOp,G]
  have hG (j : I) : Λ.Supported (P.front i) (G j) := by
    have k : ((P.buffers i).add (Λ.Basis A)).Contains (splitAt Λ A (G j)) := by
      rw [show splitAt Λ A (G j) = F j from congrFun e _]
      exact hf j
    have m := (add_range (P.disjoint_end i) _).mp k
    rwa [compl_compl] at m
  have ha := speed_pos D R Λ.size_pos
  have hs : speed D d R * b * |-t| ≤ (r:ℝ)/R := by
    rw [abs_neg]
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans hc
  have hd := columns H hR hb hg hr hs G hG
  have hw := P.front_edge hi hi'
  rw [abs_neg] at hd
  have hu : cp (Λ.onCut A H.σ) (-Analysis.axis t) =
      splitAt Λ A (cp H.σ (↑(-t:ℝ)*Complex.I)) := by
    rw [Box.onCut,ThermalSeparability.cp_relabel,Analysis.axis,Complex.ofReal_neg,neg_mul];rfl
  rw [act,hu,restricted,←e,rotate_relabel,col_relabel]
  apply hd.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have g : (Λ.boundary (P.front i):ℝ) ≤ (p:ℝ)*3^D := by exact_mod_cast hw
  have m := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  unfold rate at m
  apply le_trans _ m
  calc
    _ ≤ 2*(volumeCost D R*((p:ℝ)*3^D)*(speed D d R*b*|t| *exp (-(r:ℝ)/R))) := by
      have := zero_le_one.trans (volume_one D R)
      gcongr
    _ = _ := by ring

end ThermalSeparability.Canonical
