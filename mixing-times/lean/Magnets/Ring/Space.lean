import Magnets.Current.Stream
import Magnets.Ward.Construction

/-! # Geometry of the annulus in the finite volume -/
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

def cuff (Λ : Region 2) (o : Site 2) (n : ℕ) :=
  Λ ∩ (ball o (6*n) \ ball o n)

lemma cuff_sub : cuff Λ o n ⊆ Λ := inter_subset_left

lemma cuff_in : cuff Λ o n ⊆ ball o (6*n) :=
  fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1

lemma cuff_out : Disjoint (cuff Λ o n) (ball o n) :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2

def visible (E : Finset (Edge 2)) (o : Site 2) (R n : ℕ) : Finset E :=
  univ.filter fun e => 2*n < rad o e.val.1 + R ∧ rad o e.val.1 ≤ 5*n+R

lemma inside_cuff (q : R ≤ r) (h : 4*r ≤ n) :
    Layers.Contained (Λ:=Λ) (R:=R) (cuff Λ o n) (visible E o R n) r := by
  intro e m x hx
  obtain ⟨a,b⟩ := (mem_filter.mp m).2
  obtain ⟨i,u⟩ := mem_inter.mp hx
  have l := rad_diff o (mem_ball.mp u)
  have k := rad_diff o (mem_ball.mp u).symm
  refine mem_inter.mpr ⟨i,mem_sdiff.mpr ⟨mem_ball.mpr (nearby.mp (by omega)),?_⟩⟩
  rw [mem_ball,←nearby];omega

lemma visible_count (v : Short R E) (q : R ≤ r) (h : 4*r ≤ n) :
    ((visible E o R n).card:ℝ) ≤ vol 4 (6*n) := by
  have k := near_count (visible E o R n) {o} (6*n) (by
    intro e m
    have w := (mem_filter.mp m).2.2
    have a := rad_diff o (v _ e.property)
    exact ⟨o,mem_singleton_self _,nearby.mp (by omega),nearby.mp (by omega)⟩)
  simpa only [card_singleton,Nat.cast_one,one_mul] using k

structure Windowed (o : Site 2) (n : ℕ) (z : ℂ) (f : Profile) : Prop where
  inside : ∀ x, Near (2*n) o x → f x = z
  outside : ∀ x, ¬ Near (5*n) o x → f x = 0
  size : ∀ x, ‖f x‖ ≤ 1

lemma Windowed.flat (v : Windowed o n z f) (q : Short R E) :
    ∀ e : E, e ∉ visible E o R n → f e.val.2 = f e.val.1 := by
  intro e m
  have a := rad_diff o (q _ e.property)
  have b := rad_diff o (q _ e.property).symm
  simp only [visible,mem_filter,mem_univ,true_and] at m
  by_cases l : rad o e.val.1 + R ≤ 2*n
  · rw [v.inside _ (nearby.mp (by omega)),v.inside _ (nearby.mp (by omega))]
  rw [v.outside _ (by rw [←nearby];omega),v.outside _ (by rw [←nearby];omega)]

lemma Windowed.adjoint (v : Windowed o n z f) :
    Windowed o n (star z) (star f) :=
  ⟨fun x h => by rw [Pi.star_apply,v.inside x h],
    fun x h => by rw [Pi.star_apply,v.outside x h,star_zero],
    fun x => by rw [Pi.star_apply,norm_star]; exact v.size x⟩

lemma wave_window (g : 0 < n) (u : 0 < t) (o x : Site 2) :
    Windowed o n 0 (wave o n t x) :=
  ⟨fun _ h => wave_off (.inr h) _ _,fun _ h => wave_off (.inl h) _ _,wave_size g u _ _⟩

lemma macro_window (g : 0 < n) (o : Site 2) : Windowed o n 1 (macroSpin o n) :=
  ⟨fun _ h => macro_full g (h.mono (by omega)),
    fun _ h => macro_off (fun k => h (k.mono (by omega))),macro_size g _⟩

end Magnets.Ward
