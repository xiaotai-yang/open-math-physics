import Magnets.Ring.Scale

/-! # Operator bounds for all the profiles needed in one annulus -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}

lemma Shell.fig_norm (G : Shell F x R L α) (s : ℕ) (a : Axis) :
    ‖G.fig s a‖ ≤ 2*L := by
  have i := G.error 0 a
  simp only [G.zero,Pi.zero_apply,sub_zero,Nat.cast_zero,mul_zero,exp_zero,mul_one] at i
  have j := (G.error s a).trans (mul_le_of_le_one_right G.large.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr G.positive.le) (Nat.cast_nonneg _))))
  have m := norm_sub_le_norm_sub_add_norm_sub (G.fig s a) (F a) 0
  rw [sub_zero,sub_zero,norm_sub_rev] at m
  linarith only [i,j,m]

def regionStream (G : Layers p L α K) (o : Site 2) (n r : ℕ) : Stream (cuff Λ o n) :=
  G.assemble cuff_sub (visible E o R n) r

structure Prepared (D : Energy (Bits Λ)) (o : Site 2) (n r : ℕ)
    (X : Stream (cuff Λ o n)) (K M ε : ℝ) where
  pos : 0 < n
  large : 1000 ≤ K
  tiny : 0 ≤ ε
  allow : Allow (cuff Λ o n) K M n
  expansion : Expansion X r K
  charge : ∀ {z f}, Windowed o n z f → ∀ a, ‖spin Λ a f‖ ≤ M
  norm : ∀ {z f}, Windowed o n z f → ∀ a, ‖X a f‖ ≤ M
  error : ∀ {z f}, Windowed o n z f → ∀ a,
    ‖induced D (spin Λ a f) - localOp cuff_sub (X a f)‖ ≤ ε

def prepare (G : Layers p L α K) (q : R ≤ r) (l : 4*r ≤ n) (g : 0 < n) (o : Site 2) :
    Prepared D o n (4*r) (regionStream G o n r) K (capacity K L n)
      (capacity K L n * exp (-α*r)) := by
  have w := G.large
  have u := G.pos
  have b := cap_allow (Λ:=Λ) (o:=o) w u g
  have a := (visible_count (o:=o) p.short q l).trans (area4 g)
  have t := cap_area w u a
  refine ⟨g,w,mul_nonneg (zero_le_one.trans b.big) (exp_nonneg _),b,
    G.expansion _ _ _ (by omega),fun h a => h.spin w u g Λ a,?_,?_⟩
  · intro z f h a
    rw [← local_iso (cuff_sub : cuff Λ o n ⊆ Λ),regionStream,
      G.formula cuff_sub (inside_cuff q l)]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g:=fun _ => 2*(2*L)) ?_).trans
    · rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact t
    intro e _
    rw [norm_smul]
    exact mul_le_mul ((norm_sub_le _ _).trans
      ((add_le_add (h.size _) (h.size _)).trans_eq (by norm_num)))
        ((G.series e).fig_norm _ _) (norm_nonneg _) zero_le_two
  · intro z f h a
    apply (G.error _ (inside_cuff q l) (h.flat p.short) h.size a).trans
    rw [mul_one,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left (by linarith : L ≤ 2*L) (by positivity)).trans t

end Magnets.Ward
