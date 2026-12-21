import ThermalSeparability.Signals.Product

/-!
# Crossing two operator columns

On the imaginary boundary the test is a cross term between the two
physical orders. On the other boundary the partial transpose changes
the right column into its stationary reverse. The left column need
only be an isometry.
-/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

def forward (ρ : State X) (t : ℝ) (R : J → Op X) := rotate (cp ρ (axis t)) R
def dual (ρ : State X) (R : J → Op X) (j : J) := ρ.eval sqrt * (R j)ᴴ * invRoot ρ

def crossed (ρ : State X) (L : I → Op X) (R : J → Op X) (z : ℂ) : Op (I × J) :=
  Matrix.of fun p q => trace (L p.1 * rel ρ z R p.2 * ρ.mat * (L q.1)ᴴ *
    rel ρ z (reverse R) q.2)

def test (ρ : State X) (L : I → Op X) (R : J → Op X) (M : Op (I × J)) (z : ℂ) :=
  trace (M * crossed ρ L R z)

section
omit [DecidableEq I] [DecidableEq J]

theorem Stationary.dual_iso (h : Stationary ρ R) (hp : ρ.Faithful) : Iso (dual ρ R) := by
  apply Iso.of_sum
  have e (i : J) : (dual ρ R i)ᴴ * dual ρ R i =
      invRoot ρ * (R i * ρ.mat * (R i)ᴴ) * invRoot ρ := by
    rw [dual,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,invRoot_star,root_star]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (ρ.eval sqrt) (ρ.eval sqrt),root_sq]
  simp_rw [e]
  unfold Stationary at h
  rw [←Matrix.sum_mul,← Matrix.mul_sum,h,invRoot_cancel hp]

theorem phase_fix (_hp : ρ.Faithful) (t : ℝ) :
    (cp ρ (axis t))ᴴ * ρ.mat * cp ρ (axis t) = ρ.mat := by
  rw [cp_axis_star,←cp_one ρ,cp_mul,cp_mul,show -axis t+1+axis t=1 by ring]

theorem Stationary.forward (h : Stationary ρ R) (hp : ρ.Faithful) (t : ℝ) :
    Stationary ρ (Columns.forward ρ t R) :=
  h.rotate (cp_unitary _ hp _) (phase_fix hp _)

theorem forward_error (hp : ρ.Faithful) (R R' : J → Op X) (t : ℝ) :
    size ρ (forward ρ t R - forward ρ t R') = size ρ (R-R') := by
  have e : forward ρ t R - forward ρ t R' = rotate (cp ρ (axis t)) (R-R') := by
    funext j
    simp only [Pi.sub_apply,forward,rotate,Matrix.mul_sub,Matrix.sub_mul]
  rw [e];exact rotate_size (cp_unitary _ hp t) (phase_fix hp t) _

omit [Fintype I] [Fintype J] in
theorem rel_axis (ρ : State X) (R : J → Op X) (t : ℝ) (j : J) :
    rel ρ (axis t) R j = forward ρ t R j := by rw [rel,forward,rotate,cp_axis_star]

omit [Fintype I] [Fintype J] in
theorem rel_edge (ρ : State X) (R : J → Op X) (t : ℝ) (j : J) :
    rel ρ (edge t) R j = ρ.eval sqrt * forward ρ t R j * invRoot ρ := by
  rw [rel,invRoot,← cp_half,forward,rotate,cp_axis_star,
    show edge t = 1/2+axis t by simp [edge,line,axis],
    show -(1/2+axis t) = -axis t + -(1/2) by ring,← cp_mul,← cp_mul ρ (-axis t)]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [Fintype J] in
theorem forward_adj (ρ : State X) (R : J → Op X) (t : ℝ) (j : J) :
    forward ρ t (reverse R) j = (forward ρ t R j)ᴴ := by
  simp only [forward,rotate,reverse,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype I] [Fintype J] in
theorem crossed_axis (ρ : State X) (L : I → Op X) (R : J → Op X) (t : ℝ) :
    crossed ρ L R (axis t) =
      packet ρ (lr L (forward ρ t R)) * (packet ρ (rl L (forward ρ t R)))ᴴ := by
  ext i j : 1
  rw [packet_cross,crossed,of_apply,lr,rl,rel_axis,rel_axis,forward_adj,conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype I] [Fintype J] in
theorem crossed_edge (_hp : ρ.Faithful) (L : I → Op X) (R : J → Op X) (t : ℝ) :
    ptRight (crossed ρ L R (edge t)) =
      packet ρ (rl L (dual ρ (forward ρ t R))) * (packet ρ (lr L (dual ρ (forward ρ t R))))ᴴ := by
  have e : invRoot ρ * ρ.mat = ρ.eval sqrt := by
    rw [invRoot,←cp_one ρ,cp_mul,show (-(1/2)+1:ℂ)=1/2 by norm_num,cp_half]
  have e' : ρ.mat * invRoot ρ = ρ.eval sqrt := by
    rw [invRoot,←cp_one ρ,cp_mul,show (1+ -(1/2):ℂ)=1/2 by norm_num,cp_half]
  ext ⟨j,i⟩ ⟨l,k⟩ : 1
  simp only [ptRight,crossed,of_apply,rel_edge,forward_adj,packet_cross,lr,rl,dual,
    conjTranspose_mul,invRoot_star,conjTranspose_conjTranspose,root_star]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (invRoot ρ) ρ.mat,e,←Matrix.mul_assoc ρ.mat (invRoot ρ),e']
  rw [trace_mul_comm (L j)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (ρ.eval sqrt),Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (forward ρ t R k)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (ρ.eval sqrt)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (L l)ᴴ]
  simp only [Matrix.mul_assoc]

end

theorem Iso.forward (h : Iso R) (hp : ρ.Faithful) (t : ℝ) : Iso (Columns.forward ρ t R) :=
  h.rotate (cp_unitary _ hp _)

theorem crossed_norm (hp : ρ.Faithful) (hl : Iso L) (hr : Iso R) (t : ℝ) :
    trNorm (crossed ρ L R (axis t)) ≤ 1 := by
  rw [crossed_axis]
  have hh := hr.forward hp t
  apply (tr_cross _ _).trans
  rw [packet_hs,packet_hs,(hl.lr hh).size_eq,(hl.rl hh).size_eq,one_mul]

theorem crossed_pt (hp : ρ.Faithful) (hl : Iso L) (hr : Stationary ρ R) (t : ℝ) :
    trNorm (ptRight (crossed ρ L R (edge t))) ≤ 1 := by
  rw [crossed_edge hp]
  have hh := (hr.forward hp t).dual_iso hp
  apply (tr_cross _ _).trans
  rw [packet_hs,packet_hs,(hl.rl hh).size_eq,(hl.lr hh).size_eq,one_mul]

end ThermalSeparability.Columns
