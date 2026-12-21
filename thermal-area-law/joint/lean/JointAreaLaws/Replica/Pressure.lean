import JointAreaLaws.Replica.Strip

/-! Independent reference energies for the fixed and moved copies of a permutation. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]

theorem pressure_le {G D : Energy X} (h : G.mat ≤ D.mat) : D.Z ≤ G.Z := by
  have ht := D.gibbs.entropy_nonneg _ G.faithful
  rw [Energy.entropy_gibbs,State.mean_diff,Complex.sub_re] at ht
  have ha := (Complex.nonneg_iff.mp (D.gibbs.mean_nonneg (Matrix.le_iff.mp h))).1
  rw [State.mean_diff,Complex.sub_re] at ha
  exact (log_le_log_iff D.Z_pos G.Z_pos).mp (by linarith)

omit [Nonempty X] in
theorem moment_one (E : Energy X) : moment E.mat 1 = (E.Z:ℂ) := by
  rw [moment_eq,Energy.Z,Complex.ofReal_sum]
  simp [Complex.ofReal_exp]

theorem moment_mono (F : Op X) (hf : F.IsHermitian) (E : Energy X) (he : E.mat ≤ F) :
    ‖moment F 1‖ ≤ E.Z := by
  let D := Energy.ofHermitian _ hf
  have hd : D.mat = F := Energy.ofHermitian_mat _ _
  rw [← hd,moment_one,Complex.norm_real,Real.norm_of_nonneg D.Z_pos.le]
  exact pressure_le (by rwa [hd])

def many (E : I → Energy X) : Energy (I → X) where
  U := tensor fun i => (E i).U
  unit := by
    apply mem_unitaryGroup_iff.mpr
    rw [star_eq_conjTranspose,tensor_star,tensor_mul]
    simp only [Energy.U_mul_star,tensor_one]
  E x := ∑ i,(E i).E (x i)

omit [Nonempty X] in
theorem many_Z (E : I → Energy X) : (many E).Z = ∏ i,(E i).Z := by
  simp only [Energy.Z,many,← sum_neg_distrib,exp_sum,Fintype.prod_sum]

omit [Nonempty X] in
theorem many_mat (E : I → Energy X) : (many E).mat = ∑ i,oneFactor i (E i).mat := by
  have hd : diagonal (fun x : I → X => ((∑ i, (E i).E (x i):ℝ) : ℂ)) =
      ∑ i : I, diagonal (fun x : I → X => ((E i).E (x i) : ℂ)) := by
    ext x y;by_cases h : x = y <;> simp [h,Matrix.sum_apply]
  simp only [Energy.mat,many,hd,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [oneFactor]
  let d j (x : X) := if j = i then ((E i).E x:ℂ) else 1
  have he : diagonal (fun x : I → X => ((E i).E (x i):ℂ)) =
      tensor (fun j => if j = i then diagonal (fun x => ((E i).E x:ℂ)) else 1) := by
    have hj (j) : (if j = i then diagonal (fun x => ((E i).E x:ℂ)) else 1) = diagonal (d j) := by
      by_cases h : j = i <;> simp [h,d]
    simp only [hj,tensor_diag,d,prod_ite_eq',mem_univ,if_true]
  rw [he,tensor_star,tensor_mul,tensor_mul]
  congr 1
  funext j
  split
  · subst j;rfl
  rw [Matrix.mul_one,Energy.U_mul_star]

def shifted (X : Type) [Fintype X] [DecidableEq X] (a : ℝ) :=
  offset (zeroEnergy X) (-a)

omit [Nonempty X] in
theorem shifted_mat (a : ℝ) : (shifted X a).mat = (a:ℂ) • (1:Op X) := by
  rw [shifted,offset_mat,zeroEnergy_mat];simp

omit [Nonempty X] in
theorem shifted_Z (a : ℝ) : (shifted X a).Z = Fintype.card X*exp (-a) := by
  rw [shifted,offset_Z,zeroEnergy_Z]

def freeCost (E : Energy X) (a : ℝ) (σ : Perm I) (i : I) :=
  if σ i = i then E else shifted X a

def base (E : Energy X) (a : ℝ) (σ : Perm I) :=
  ∑ i, if σ i = i then oneFactor i E.mat else (a:ℂ) • (1:Op (I → X))

omit [Nonempty X] in
theorem base_eq (E : Energy X) (a : ℝ) (σ : Perm I) :
    (many (freeCost E a σ)).mat = base E a σ := by
  rw [many_mat,base]
  apply sum_congr rfl
  intro i _
  rw [freeCost]
  split
  · rfl
  rw [shifted_mat,single_map,map_smul,map_one]

def pattern (p : ℝ) (x : I → I) := ∏ i,if x i = i then (1:ℝ) else p

theorem base_pressure (E : Energy X) (h : 1 ≤ E.Z) (a : ℝ) (σ : Perm I) :
    (many (freeCost E a σ)).Z ≤ E.Z^Fintype.card I * pattern (Fintype.card X*exp (-a)) σ := by
  rw [many_Z,pattern,← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => (Energy.Z_pos _).le) fun i _ => ?_
  rw [freeCost];split
  · rw [mul_one]
  rw [shifted_Z];exact le_mul_of_one_le_left (by positivity) h


end JointAreaLaws.Replica
