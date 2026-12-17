import Magnets.Ward.Current
import Magnets.Ward.Change

/-! # The two-radius estimate, before spatial summation -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


lemma spin_size (a : Axis) (_j : 0 ≤ γ) (p : ∀ x, ‖f x‖ ≤ γ) :
    ‖spin Λ a f‖ ≤ Λ.card*γ := by
  rw [spin_def]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => γ) ?_).trans_eq ?_)
  · intro i _
    rw [norm_smul,onsite_norm,mul_one]
    exact p _
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]

lemma Packet.offset_size (p : Packet y t γ f) (x : Site 2) (z : Site 2) :
    ‖offset f x z‖ ≤ 2*γ := by
  rw [offset_eval]
  exact (norm_sub_le _ _).trans ((add_le_add (p.size _) (p.size _)).trans_eq (by ring))

lemma src_offset (p : Packet y t γ f) (d : IsCurrent X)
    (q : Pairing X m δ M f) (x : Site 2) (v : Λ.card*(2*γ) ≤ M) (a : Axis) :
    Size M (src X a (offset f x)) :=
  ⟨(spin_size a (by have := p.height; positivity) (p.offset_size x)).trans v,
    by rw [src,d.flat];exact (q.direct a).2.2⟩

lemma Expansion.compact_Z (E : Expansion X r K) (p : Packet x s γ f) (a b : Axis) :
    Supported (ball x (s+r)) (Z X a b f) :=
  ((E.focus p.small a).joint (E.focus p.starred.small b)).sub
    ((E.focus p.starred.small b).rotate a f)

lemma disjoint_balls (e : ¬Near (t+s) x y) : Disjoint (ball x t) (ball y s) :=
  disjoint_left.mpr (fun _ h i => e ((mem_ball.mp h).trans (mem_ball.mp i).symm))

lemma Expansion.remote (E : Expansion X r K) (p : Packet y t γ f)
    (q : Packet x s γ g) (l : r ≤ s) (j : s ≤ t) (e : ¬Near (4*t) y x) :
    L X a b f (Z X a b g) = 0 ∧ offsetTerm X a b c f g x = 0 := by
  have n := E.compact_Z q a b
  have v := separate (E.focus p.small a) n (disjoint_balls
    (fun k => e (k.mono (by omega))))
  have w := separate (spin_small (Λ:=Λ) (a:=a) p.small) n (disjoint_balls
    (fun k => e (k.mono (by omega))))
  have h := p.small x (fun k => e ((mem_ball.mp k).mono (by omega)))
  exact ⟨by rw [L_eq,turn_comm v,turn_comm w,turn_zeroR,turn_zeroR,sub_zero],
    by simp [offsetTerm,h]⟩

theorem two_radii (E : Expansion X r K) (i : 1 ≤ K) (e : Frame a b c 1)
    (p : Packet y t γ f) (q : Packet x s γ g) (l : r ≤ s) (j : s ≤ t)
    (w : Pairing X m δ M f) (v : Pairing X m δ M g)
    (d : Controlled m u δ) (h : RealTest m)
    (b₀ : 0 ≤ δ) (o : 0 ≤ u) (k : 1 ≤ M) (a₀ : γ ≤ M) (a₁ : Λ.card*(2*γ) ≤ M) :
    (m (Z X a b f ◇ₘ Z X a b g)).re ≤ (m (offsetTerm X a b c f g x)).re + 23*δ*M^4 +
      if y ∈ ball x (4*t) then 10*u*(rate K (2*γ*s*invs t) γ)^2 else 0 := by
  split
  · have z := src_offset p.starred E.current ⟨w.reverse,by rw [star_star]; exact w.direct⟩ x a₁ b
    rw [←offset_star] at z
    exact v.cross w E.current e d h b₀ k o ((p.size x).trans a₀)
      (src_offset p E.current w x a₁ a) z (E.mild i e p q l)
  next no =>
    obtain ⟨p₁,p₂⟩ := E.remote (a:=a) (b:=b) (c:=c) p q l j
      (fun u => no (mem_ball.mpr u.symm))
    have f₁ := w.wick b₀ a b (Z X a b g)
    rw [p₁,map_zero,sub_zero] at f₁
    rw [p₂,map_zero,Complex.zero_re,zero_add,add_zero]
    have s₀ := zero_le_one.trans k
    apply (real_budget _).trans (f₁.trans _)
    have n : ‖Z X a b g‖ ≤ 2*M^2 := (v.direct _).2.score (v.reverse _).2
    linarith only [mul_le_mul_of_nonneg_left n (show 0 ≤ 2*δ*M by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ k (by decide : 3 ≤ 4)) b₀,
      show 0 ≤ δ*M^4 by positivity]

end Magnets.Ward
