import Gibbs.Open3.Intrinsic
import Gibbs.Open3.Skew

/-!
# A witness on every original cube, with its physical side length

The table uses the width of the lattice cube. The side length is one
more than the width, so cube 0 (2*L) has side length 2*L + 1.
-/
noncomputable section
open Real Filter
open scoped Classical
namespace Gibbs.Open3
open Slab
variable {d n : ℕ}

structure LogImaginaryZeros (F : Family d) : Prop where
  cofinal : ∀ N : ℕ, ∃ S ∈ F, ∃ L : ℕ, N ≤ L ∧ S.sites = cube 0 (2*L)
  every : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S ∈ F, ∃ L : ℕ, 1 < L ∧
    S.sites = cube 0 (2*L) ∧ ∃ P w, Witness S P w ∧ w.re = 0 ∧
      c / log L ≤ ‖w‖ ∧ ‖w‖ ≤ C / log L

namespace Construction
variable (s : Construction d)

def halfLength (n : ℕ) := lengthAt s.g.α n

lemma width_eq (n : ℕ) : (s.box n).w = 2 * s.halfLength n := rfl

lemma halfLength_cast (n : ℕ) : (s.halfLength n:ℝ) = s.halfWidth n := by
  rw [halfWidth,width_eq,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma height_le_halfLength (n : ℕ) : height n ≤ s.halfLength n := by
  have a := s.large_width n
  rw [s.width_eq] at a
  omega

lemma center_sites (n : ℕ) (b r : ℝ) :
    (s.center n b r).sites = cube 0 (2*s.halfLength n) := by
  change cube 0 (s.box n).w = _
  rw [s.width_eq]

/-- Both length and mesh count use the rounded integer width, including
the full mesh step reserved at each of the four lateral boundaries. -/
theorem geometry (n : ℕ) :
    s.halfLength n = ⌈exp ((s.g.α+3)*height n)⌉₊ ∧
    (s.mesh n).card = (s.halfLength n / (meshFactor s.g.e.T * height n) - 1)^2 ∧
    ∀ x ∈ s.mesh n, ∀ j ∈ ({s.ξ.i,s.ξ.j} : Finset (Fin d)),
      let t : ℤ := 2 * (meshFactor s.g.e.T:ℤ) * height n
      t ≤ x j ∧ x j + t ≤ 2 * (s.halfLength n:ℤ) := by
  refine ⟨rfl,?_,?_⟩
  · rw [mesh,posts_card,sq]
    rfl
  intro x i j u
  obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨a,b⟩ := Finset.mem_product.mp h
  simp only [Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl
  · rw [post_i]
    simpa only [stride,meshStep,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,halfLength] using
      placement_range (T := s.g.e.T) (n := n) (L := s.halfLength n) (Finset.mem_range.mp a)
  rw [post_j]
  simpa only [stride,meshStep,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,halfLength] using
    placement_range (T := s.g.e.T) (n := n) (L := s.halfLength n) (Finset.mem_range.mp b)

theorem imaginary_sizes : LogImaginaryZeros s.imaginaryFamily := by
  constructor
  · intro N
    obtain ⟨n,i,r⟩ := ((eventually_ge_atTop N).and s.imaginary_rate).exists
    obtain ⟨b,t,_,h,_⟩ := r
    exact ⟨_,h,s.halfLength n,le_trans (by unfold height;omega) (s.height_le_halfLength n),
      s.center_sites n b t⟩
  refine ⟨s.low,s.rateConstant,s.low_pos,s.rate_pos,?_⟩
  rintro _ ⟨n,b,z,_,h,rfl⟩
  let u := pathChange s.g.t (height n) z
  refine ⟨s.halfLength n,lt_of_lt_of_le (by unfold height;omega) (s.height_le_halfLength n),
    s.center_sites n b u.re,_,u.im*Complex.I,h.pure,by simp,?_⟩
  rw [s.halfLength_cast,norm_imag]
  exact h.im_rate

end Construction
end Gibbs.Open3
