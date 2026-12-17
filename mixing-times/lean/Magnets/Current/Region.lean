import Magnets.Current.Physical
import Magnets.Ward.Terms

/-! # Realizing each current increment in a specified subalgebra -/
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

lemma into_region (i : S ⊆ Λ) (h : Λ ∩ T ⊆ S) (v : SpinVector F)
    (p : ∀ a, Supported T (F a)) :
    ∃ Y : Axis → Op (Bits S), SpinVector Y ∧
      ∀ a, Supported T (Y a) ∧ localOp i (Y a) = F a := by
  have q (a : Axis) : Supported S (F a) := fun j m =>
    (p a).off j (fun b => (mem_sdiff.mp m).2 (h (mem_inter.mpr ⟨j.property,b⟩)))
  choose Y g using fun a => Central.support (q a) i
  refine ⟨Y,pull_vector i ?_,fun a => ⟨supported_pull i ?_,g _⟩⟩
  · simpa only [g] using v
  rw [g]
  exact p _

lemma ball_diameter (x : Site 2) (s : ℕ) : Small (ball x s) (2*s) :=
  fun _ m _ n => ((mem_ball.mp m).symm.trans (mem_ball.mp n)).mono (by omega)

lemma ball_near_size (x : Site 2) (s : ℕ) : Small (ball x s) (ball x s).card := by
  rw [ball_card]
  exact fun y i z j => (ball_diameter x s y i z j).mono (by nlinarith)

namespace Shell
variable (G : Shell F x R L α)

lemma crop (i : S ⊆ Λ) (k : ℕ) :
    ∃ Y : Axis → Op (Bits S), SpinVector Y ∧ ∀ a,
      Supported (ball x (R+k)) (Y a) ∧ ‖Y a‖ ≤ 2*L * exp (-α*k) ∧
      (Λ ∩ ball x (R+k) ⊆ S → localOp i (Y a) = G.piece k a) := by
  by_cases h : Λ ∩ ball x (R+k) ⊆ S
  · obtain ⟨Y,v,q⟩ := into_region i h (G.polar k) (G.support k)
    refine ⟨Y,v,fun a => ⟨(q a).1,?_,fun _ => (q a).2⟩⟩
    rw [← local_iso i,(q a).2]
    exact G.size k a
  have := G.large
  exact ⟨0,spinVector_zero _,fun a =>
    ⟨supported_zero _,by simp only [Pi.zero_apply,norm_zero];positivity,fun u => (h u).elim⟩⟩

def term (i : S ⊆ Λ) (y : Site 2) (h : Near R x y) (k : ℕ) : Term S where
  sites := ball x (R+k)
  left := x
  right := y
  val := (G.crop i k).choose
  size := 2*L * exp (-α*k)
  fits := ⟨mem_ball.mpr (near_self _ _),mem_ball.mpr (h.mono (by omega))⟩
  near := ball_near_size _ _
  support a := ((G.crop i k).choose_spec.2 a).1
  vector := (G.crop i k).choose_spec.1.toPolar
  real := (G.crop i k).choose_spec.1.herm
  norm a := ((G.crop i k).choose_spec.2 a).2.1

lemma restore (i : S ⊆ Λ) (h : Near R x y) (k : ℕ) (a : Axis)
    (b : Λ ∩ ball x (R+k) ⊆ S) :
    localOp i ((G.term i y h k).val a) = G.piece k a :=
  ((G.crop i k).choose_spec.2 a).2.2 b

end Shell
end Magnets.Ward
