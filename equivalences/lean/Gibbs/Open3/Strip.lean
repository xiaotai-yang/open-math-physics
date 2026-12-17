import Gibbs.Open3.Implement

/-! # Excluding zeros in a horizontal strip with weak Hermitian insertions -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

variable {r : ℕ} {E : Region d} {ε ρ : ℝ}
variable {S U : Slab d} {T : ℕ} {P C : Region d} {c : Scales d} {β : ℂ}
open Open3.Tube
variable {z : ℂ}

open Real
lemma Tube.Slender.strip {f : ℂ → ℂ} {α : ℝ} (h : Slender n f) (k : 6 ≤ n)
    (i : 10 ≤ α) (e : ‖z‖ ≤ 5) (u : |z.im| ≤ 1) :
    Tube.contrast (rotated α n f z) ≤ 0 := by
  apply contrast_of (h.half k i e)
  rw [h.write k,Complex.re_ofReal_mul,Complex.exp_re]
  apply mul_nonneg (initial_pos ..).le
  apply mul_nonneg (exp_pos _).le
  have b := (Complex.abs_im_le_norm _).trans (h.move k e)
  apply cos_nonneg_of_mem_Icc
  rw [Set.mem_Icc,Complex.add_im]
  constructor <;> linarith [(abs_le.mp u).1,(abs_le.mp u).2,
    (abs_le.mp b).1,(abs_le.mp b).2,pi_gt_three]

namespace Slab
variable {D₀ : ℂ → ℂ → Sensor S.sites} {W : Interaction d}

lemma Instance.strip_ne (v : Instance c.e c.α S n C) (h : MatrixTests S c D₀)
    (j : ‖z‖ ≤ 5) (u : |z.im| ≤ 1) :
    (drive (S.reference (S.family C) n c) c.α (z/S.m)).sum (D₀ (z/S.m) 0) ≠ 0 := by
  have a := v.beam h
  have p := a.point j
  have b := p.tracks.sum_lower p.code p.ready (fun _ i _ =>
    (a.value i j).le.trans ((a.curve i).strip a.high c.large j u)) (Subset.refl _) (fun x _ => S.price_le _ _ x)
  exact norm_pos_iff.mp ((mul_pos p.positive (exp_pos _)).trans_le b)

/-- Treat the entire weak term as an insertion, keeping the side field
out of the unperturbed diagonal. The second argument is a dummy variable
so that the same unit-disk estimates apply. -/
def inserted (S : Slab d) (P : Region d) (c : Scales d) (W : Interaction d)
    (box : Region d → Region d) (w _β : ℂ) :=
  measured (density c) (masker S.sites (S.potential P c w 0) W box (density c))

lemma insertion (a : Steady d (limitCost c) (density c) ε) (g : Cover S.sites 2 box)
    (k : RangeOn S.sites W 0) (b : Incident S.sites W (2*ε)) (i : ‖w‖ ≤ 1) :
    Masked S.sites (S.potential P c w 0) W 2 (density c)
      (masker S.sites (S.potential P c w 0) W box (density c)) :=
  a.insert (background_field S.cube_sites i (allowed_zero c)) g k b

lemma inserted_tests (a : Steady d (limitCost c) (density c) ε) (g : Cover S.sites 2 box)
    (k : RangeOn S.sites W 0) (b : Incident S.sites W (2*ε)) (v : HermitianOn S.sites W)
    (i : P ⊆ S.sites) :
    MatrixTests S c (S.inserted P c W box) := by
  constructor
  · intro z h _ _
    have m := insertion (P := P) a g k b h.le
    refine ⟨sensor m,fun X r s => ?_⟩
    exact (measured_bound s (density_pos c).le (m.bound _ r)).trans
      (pow_le_pow_left₀ (mul_nonneg (density_pos c).le zero_le_two) (density_small c) _)
  · intro _ _ _ X r s
    have m := insertion (P := P) a g k b (by simp : ‖(0:ℂ)‖ ≤ 1)
    exact measured_positive s (density_pos c).le
      (Matrix.nonneg_iff_posSemidef.mp (m.pos (herm rfl) v _ r))
  · intro z h X _ s
    exact measured_diff
      (Y' := fun u => masker S.sites (S.potential P c u 0) W box (density c)) _ s
      (masker_diff (fun u => S.potential P c u 0) (potential_diff i h.le) _ _ _ _)
  exact fun _ _ _ _ _ _ _ _ => rfl

lemma drive_sum (S : Slab d) (P : Region d) (n : ℕ) (c : Scales d)
    (i : ‖w‖ ≤ 1) (M : Sensor S.sites) :
    spinSum (S.value S.edges P (S.side S.edges) c w 0) M =
      c.factor w ^ P.card * (drive (S.reference P n c) c.α w).raw M := by
  rw [S.ordinary_sum P n c i]
  simp [front,Bath.raw,Bath.summand,lineField,sidePrice,drive,reference]

theorem Instance.strip (l : Instance c.e c.α S n C)
    (a : Steady d (limitCost c) (density c) ε)
    (k : RangeOn S.sites W 0) (b : Incident S.sites W (2*ε)) (v : HermitianOn S.sites W)
    (j : ‖z‖ ≤ 5) (u : |z.im| ≤ 1) :
    partition (total S.sites (S.potential (S.family C) c (z/S.m) 0) + total S.sites W) ≠ 0 := by
  obtain ⟨box,g⟩ := cover S.cube_sites 2
  have m := inserted_tests a g k b v l.layout.path_sites
  have i := (scaled (l.beam m).high j).le
  have e := (insertion (P := S.family C) a g k b i).evaluate l.layout.potential_eq
  let J := drive (S.reference (S.family C) n c) c.α (z/S.m)
  let D := S.inserted (S.family C) c W box (z/S.m) 0
  have y := J.formula (full S).complete l.layout.separate.symm l.layout.path_sites (discount_ne c) D
  intro f
  rw [f,mul_zero] at e
  exact (mul_ne_zero (pow_ne_zero _ (c.factor_ne i))
    (mul_ne_zero (J.scale_ne (discount_ne c)) (l.strip_ne m j u)))
      ((congrArg (c.factor (z/S.m) ^ (S.family C).card * ·) y.symm).trans
        ((S.drive_sum _ n c i D).symm.trans e))

end Slab
end Gibbs.Open3
