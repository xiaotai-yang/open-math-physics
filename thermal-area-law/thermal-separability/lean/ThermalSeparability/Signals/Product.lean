import ThermalSeparability.Signals.Packets

/-! Composition in the two physical orders. Rightmost operators
act first. Stationarity is needed on only one side of a replacement. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}


def lr (L : I → Op X) (R : J → Op X) (p : I × J) := L p.1 * R p.2
def rl (L : I → Op X) (R : J → Op X) (p : I × J) := R p.2 * L p.1

section
omit [DecidableEq I] [DecidableEq J]

omit [DecidableEq X] in
theorem lr_square (L : I → Op X) (R : J → Op X) :
    (col (lr L R))ᴴ * col (lr L R) =
      ∑ j, (R j)ᴴ * ((col L)ᴴ * col L) * R j := by
  rw [col_cross,col_cross,Fintype.sum_prod_type,sum_comm]
  simp only [lr,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [DecidableEq X] in
theorem rl_square (L : I → Op X) (R : J → Op X) :
    (col (rl L R))ᴴ * col (rl L R) = (col (lr R L))ᴴ * col (lr R L) := by
  rw [col_cross,col_cross,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm];rfl

theorem Iso.lr (l : Iso L) (r : Iso R) : Iso (Columns.lr L R) := by
  unfold Iso at l ⊢
  rw [lr_square,l]
  simp only [Matrix.mul_one]
  exact r.sum

theorem Iso.rl (l : Iso L) (r : Iso R) : Iso (Columns.rl L R) := by
  rw [Iso,rl_square]
  exact r.lr l

theorem Stationary.lr (l : Stationary ρ L) (r : Stationary ρ R) :
    Stationary ρ (Columns.lr L R) := by
  unfold Stationary at *
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, L i * (∑ j, R j * ρ.mat * (R j)ᴴ) * (L i)ᴴ := by
      simp only [Columns.lr,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_sum,Matrix.sum_mul]
    _ = _ := by rw [r,l]

theorem stationary_change (r : Stationary ρ R) (L : I → Op X) :
    size ρ (lr L R) = size ρ L := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (lr L R)^2 = size ρ L^2
  rw [size_sq,size_sq,lr_square,State.mean,State.mean,Matrix.mul_sum,trace_sum]
  unfold Stationary at r
  conv_rhs => rw [←r,Matrix.sum_mul,trace_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [←Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem iso_change (l : Iso L) (ρ : State X) (R : J → Op X) :
    size ρ (lr L R) = size ρ R := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (lr L R)^2 = size ρ R^2
  unfold Iso at l
  rw [size_sq,size_sq,lr_square,l,col_cross R R]
  simp

theorem lr_swap (ρ : State X) (L : I → Op X) (R : J → Op X) :
    size ρ (rl L R) = size ρ (lr R L) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (rl L R)^2 = size ρ (lr R L)^2
  rw [size_sq,size_sq,rl_square]

theorem replace_lr (l : Iso L') (r : Stationary ρ R) :
    size ρ (lr L R - lr L' R') ≤ size ρ (L-L') + size ρ (R-R') := by
  have k := triangle ρ (lr L R) (lr L' R) (lr L' R')
  rwa [show lr L R-lr L' R = lr (L-L') R by
    funext p;rw [Pi.sub_apply,lr,lr,lr,Pi.sub_apply,Matrix.sub_mul],
    show lr L' R-lr L' R' = lr L' (R-R') by
      funext p;rw [Pi.sub_apply,lr,lr,lr,Pi.sub_apply,Matrix.mul_sub],
    stationary_change r,iso_change l] at k

theorem replace_rl (l : Stationary ρ L) (r : Iso R') :
    size ρ (rl L R - rl L' R') ≤ size ρ (R-R') + size ρ (L-L') := by
  have k := triangle ρ (rl L R) (rl L R') (rl L' R')
  rwa [show rl L R-rl L R' = rl L (R-R') by
    funext p;rw [Pi.sub_apply,rl,rl,rl,Pi.sub_apply,Matrix.sub_mul],
    show rl L R'-rl L' R' = rl (L-L') R' by
      funext p;rw [Pi.sub_apply,rl,rl,rl,Pi.sub_apply,Matrix.mul_sub],
    lr_swap ρ L (R-R'),lr_swap ρ (L-L') R',stationary_change l,iso_change r] at k

theorem replace_first (ρ : State X) (r : Iso R) :
    size ρ (rl L R - rl L' R) = size ρ (L-L') := by
  rw [show rl L R-rl L' R = rl (L-L') R by
      funext p;rw [Pi.sub_apply,rl,rl,rl,Pi.sub_apply,Matrix.mul_sub],lr_swap,iso_change r]

omit [Fintype I] [Fintype J] [DecidableEq X] in
theorem order_free (h : ∀ i j, Commute (L i) (R j)) : lr L R = rl L R :=
  funext fun _ => (h _ _).eq

omit [Fintype I] in
theorem Stationary.rotate (h : Stationary ρ R) (k : U ∈ unitaryGroup X ℂ)
    (e : Uᴴ * ρ.mat * U = ρ.mat) : Stationary ρ (Locality.rotate U R) := by
  unfold Stationary at *
  have g : U*ρ.mat*Uᴴ = ρ.mat := by
    conv_lhs => rw [←e]
    simp only [Matrix.mul_assoc]
    rw [unitaryGroup_mul_conjTranspose k,mul_one,←Matrix.mul_assoc,
      unitaryGroup_mul_conjTranspose k,one_mul]
  calc
    _ = ∑ i, U * (R i * (Uᴴ * ρ.mat * U) * (R i)ᴴ) * Uᴴ := by
      simp only [Locality.rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [e,←Matrix.sum_mul,←Matrix.mul_sum,h,g]

omit [Fintype I] in
theorem rotate_size (k : U ∈ unitaryGroup X ℂ) (e : Uᴴ * ρ.mat * U = ρ.mat) (R : J → Op X) :
    size ρ (rotate U R) = size ρ R := by
  have he : (col (rotate U R))ᴴ * col (rotate U R) = U * ((col R)ᴴ * col R) * Uᴴ := by
    classical
    have hv := embed_unitary (sndOp J X) k
    rw [col_rotate,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (sndOp J X U)ᴴ,unitaryGroup_conjTranspose_mul hv,Matrix.one_mul]
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (rotate U R)^2 = size ρ R^2
  rw [size_sq,size_sq,he,State.mean,State.mean,←Matrix.mul_assoc,trace_mul_cycle,
    ←Matrix.mul_assoc,e]

end
end ThermalSeparability.Columns
