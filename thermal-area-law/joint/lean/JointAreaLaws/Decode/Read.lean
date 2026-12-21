import JointAreaLaws.Decode.Embed

/-! Read a classical function of the first subsystem and discard the
rest of it. The retained quantum register can have arbitrary dimension. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset Equiv CkgGap Plane
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y Q Z : Type} [Fintype X] [Fintype Q] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Q] [DecidableEq Y] [DecidableEq Z]

def stamp (Y : Type) [DecidableEq Y] (f : X → Q) : Matrix (X × Q × Y) (X × Y) ℂ :=
  Matrix.of fun a b => if (a.1,a.2.2) = b then if f a.1 = a.2.1 then 1 else 0 else 0

variable (f : X → Q)

theorem stamp_iso (Y : Type) [Fintype Y] [DecidableEq Y] :
    (stamp Y f)ᴴ * stamp Y f = 1 := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [Matrix.mul_apply,conjTranspose_apply,stamp,of_apply,Fintype.sum_prod_type,
    Prod.mk.injEq,apply_ite (star : ℂ → ℂ),star_zero,star_one,ite_and,ite_mul,
    zero_mul,one_mul,Matrix.one_apply]
  by_cases h : x = a <;> by_cases k : y = b <;>
    simp [h,k,sum_ite_eq]

def copy (ρ : State (X × Y)) := push (stamp Y f) (stamp_iso f Y) ρ

def read (ρ : State (X × Y)) := right (copy f ρ)

theorem stamp_entry (ρ : State (X × Y)) (x y q w r z) :
    (copy f ρ).mat (x,q,y) (w,r,z) =
      if f x = q ∧ f w = r then ρ.mat (x,y) (w,z) else 0 := by
  rw [copy,push_mat]
  simp only [Matrix.mul_apply,stamp,of_apply,conjTranspose_apply,apply_ite (star : ℂ → ℂ),
    star_zero,star_one,mul_ite,ite_mul,zero_mul,mul_zero,one_mul,mul_one,sum_ite_eq,
    mem_univ,if_true]
  split_ifs <;> first | rfl | tauto

theorem read_entry (ρ : State (X × Y)) (q y r z) :
    (read f ρ).mat (q,y) (r,z) =
      ∑ x, if f x = q ∧ f x = r then ρ.mat (x,y) (x,z) else 0 := by
  rw [read,right_mat,matPtrace1];simp only [stamp_entry]

theorem read_diag (ρ : State (X × Y)) (q y z) :
    (read f ρ).mat (q,y) (q,z) = ∑ x with f x = q,ρ.mat (x,y) (x,z) := by
  rw [read_entry];simp only [and_self,sum_filter]

theorem read_cross (ρ : State (X × Y)) {q r : Q} (h : q ≠ r) (y z : Y) :
    (read f ρ).mat (q,y) (r,z) = 0 := by
  rw [read_entry]
  exact sum_eq_zero fun x _ => if_neg (fun he => h (he.1.symm.trans he.2))

theorem read_right (ρ : State (X × Y)) : (right (read f ρ)).mat = (right ρ).mat := by
  rw [right_mat,right_mat]
  ext y z
  rw [matPtrace1,matPtrace1]
  simp only [read_diag]
  exact sum_fiberwise _ f _

theorem read_mean (ρ : State (X × Y)) (M : Op (Q × Y)) :
    (read f ρ).mean M =
      ∑ x : X, ∑ y : Y, ∑ z : Y, ρ.mat (x,y) (x,z)*M (f x,z) (f x,y) := by
  rw [State.mean,Gibbs.trace_pair,Fintype.sum_prod_type]
  simp only [read_entry,Fintype.sum_prod_type,sum_mul,ite_mul,zero_mul,ite_and]
  rw [← sum_fiberwise univ f (fun x => ∑ y, ∑ z, ρ.mat (x,y) (x,z)*M (f x,z) (f x,y))]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := univ.filter (fun x => f x = q))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := univ.filter (fun x => f x = q))]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = q <;> simp [h]

theorem read_herald [Nonempty X] [Nonempty Y] (hf : Function.Surjective f)
    {ρ : State (X × Y)} (hp : ρ.Faithful) : (read f ρ).Faithful := by
  have hd := pd_state hp
  have ht : (read f ρ).mat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(read f ρ).psd.1,?_⟩
    intro v hv
    obtain ⟨⟨q,y⟩,he⟩ := Function.ne_iff.mp hv
    obtain ⟨x,rfl⟩ := hf q
    let u (a : X) (b : X × Y) : ℂ := if a = b.1 then v (f a,b.2) else 0
    have hu : u x ≠ 0 := fun h => he (by simpa [u] using congrFun h (x,y))
    have hsum : star v ⬝ᵥ (read f ρ).mat *ᵥ v =
        ∑ a,star (u a) ⬝ᵥ ρ.mat *ᵥ (u a) := by
      let M := vecMulVec v (star v)
      have heq := read_mean f ρ M
      rw [State.mean,Matrix.trace_mul_comm,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec] at heq
      rw [dotProduct_mulVec]
      rw [dotProduct_comm,heq]
      apply sum_congr rfl;intro a _
      simp only [dotProduct,Matrix.mulVec,Matrix.vecMulVec_apply,M,Fintype.sum_prod_type,
        Pi.star_apply,u,mul_ite,ite_mul,apply_ite (star : ℂ → ℂ),star_zero,zero_mul,
        mul_zero,← ite_sum_zero,sum_ite_eq,mem_univ,if_true,mul_sum]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring
    rw [hsum]
    exact sum_pos' (fun a _ => hd.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨x,mem_univ _,hd.dotProduct_mulVec_pos hu⟩
  have h' : (matPtrace1 (copy f ρ).mat).PosDef := by rwa [read,right_mat] at ht
  exact fun i => h'.eigenvalues_pos i

end JointAreaLaws.Decode
