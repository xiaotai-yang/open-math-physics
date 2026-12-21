import JointAreaLaws.Simultaneous.Prices

/-! The common physical Hamiltonian. All choices of colors, cut lengths, scales, wiring and ambient box are made before the queried distance is supplied. -/
noncomputable section
namespace JointAreaLaws.Simultaneous
open Real Finset Gibbs Matrix CkgGap Equiv Scales
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {B : ℝ} {r a q : ℕ}

def dimension := Plan.dimension^2 * 2

theorem positive_dimension : 0 < dimension := by
  have hh : 0 < Plan.dimension := (by decide : 0 < 128).trans_le dimension_le
  unfold dimension;positivity

theorem uniform (h : minimum ≤ B) (n : ℕ) :
    SimultaneousPlane dimension (3*B) prefactor velocity power (1/2) 6 n := by
  classical
  have ha (i : Color B) := Interlace.near (enough h) (at_pos h i) (at_le h i) i
  choose u hu using ha
  let w := side B + (4*n+1) + 1 + ∑ i,u i
  have hw : side B + (4*n+1) + 1 ≤ w := Nat.le_add_right _ _
  have hh (i : Color B) : u i ≤ w :=
    (single_le_sum (f := u) (fun j _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  choose P hd hz hv using fun i => hu i w (hh i)
  let Z := Interlace.colors (w := w) (Interlace.count B) (side B)
  have hZ (x : Layers.Pixel w) : (Z x).card ≤ 2 := Interlace.two _ _ x
  have hp : 1 ≤ Plan.dimension := (by decide : 1 ≤ 128).trans dimension_le
  obtain ⟨c,Q,hd',hq,hQ,hL⟩ := Layers.combine P Z (at_least h) hp hw hd hz hZ
  apply Layers.deliver Q hd' hq (show side B + n + 1 ≤ w by omega) (lower_area h) (upper_area h)
  intro r hr hn
  rcases le_total (r:ℝ) (horizon B) with h₁|h₁
  · obtain ⟨i,hi,ht⟩ := cover h h₁
    exact (near_rate h _ ht).trans ((hv i r hr hi).trans (hQ i (side B) r hr))
  exact (far_rate h (sides (enough h)).2 h₁).trans (hL r hr hn)

theorem physical {b : ℝ} (hb : 3*minimum ≤ b) (rMax : ℕ) :
    SimultaneousPlane dimension b prefactor velocity power (1/2) 6 rMax := by
  have h := uniform (show minimum ≤ b/3 by linarith) rMax
  rwa [show 3*(b/3) = b by ring] at h


end JointAreaLaws.Simultaneous
