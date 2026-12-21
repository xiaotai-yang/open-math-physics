import JointAreaLaws.Decode.Read

/-! Controlled observables and their functional calculus. The classical
index comes first in every tensor product. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs CkgGap Real Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [DecidableEq Q]

def block (M : X → Op Y) : Op (X × Y) :=
  Matrix.of fun x y => if x.1 = y.1 then M x.1 x.2 y.2 else 0

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem block_entry (M : X → Op Y) (x x' y y') :
    block M (x,y) (x',y') = if x = x' then M x y y' else 0 := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem block_star (M : X → Op Y) : (block M)ᴴ = block (fun x => (M x)ᴴ) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  by_cases h : i = a <;> simp [block_entry,h,Ne.symm]

omit [DecidableEq Y] in
theorem block_mul (M N : X → Op Y) : block M * block N = block (fun x => M x * N x) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,block_entry,ite_mul,zero_mul,
    ← ite_sum_zero,sum_ite_eq',mem_univ,if_true,mul_ite,mul_zero]
  split <;> subst_vars <;> rfl

omit [Fintype X] [Fintype Y] in
theorem block_diag (v : X → Y → ℂ) :
    block (fun x => diagonal (v x)) = diagonal (fun p => v p.1 p.2) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [block_entry,diagonal_apply,Prod.mk.injEq,ite_and]

omit [Fintype X] [Fintype Y] in
@[simp] theorem block_one : block (fun _ : X => (1:Op Y)) = 1 := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [block_entry,one_apply,Prod.mk.injEq,ite_and]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem block_hermitian {M : X → Op Y} (h : ∀ i, (M i).IsHermitian) :
    (block M).IsHermitian := by
  rw [IsHermitian,block_star]
  exact congrArg block (funext fun i => (h i).eq)

theorem block_function {M : X → Op Y} (h : ∀ i, (M i).IsHermitian) (f : ℝ → ℝ) :
    hermFn (block_hermitian h) f = block (fun i => hermFn (h i) f) := by
  let U (i : X) : Op Y := (h i).eigenvectorUnitary
  let p (i : X) := (h i).eigenvalues
  have hu : block U ∈ unitaryGroup (X × Y) ℂ := by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,block_star,block_mul]
    have he (i : X) : U i * (U i)ᴴ = 1 := (h i).eigenvectorUnitary.property.2
    simp only [he,block_one]
  have hd : block M = block U * diagonal (fun z : X × Y => (p z.1 z.2 : ℂ)) * (block U)ᴴ := by
    rw [← block_diag (fun i j => (p i j : ℂ)),block_star,block_mul,block_mul]
    exact congrArg block (funext fun i => (h i).spectral_theorem)
  rw [hermFn_eq_of_unitary_diag _ hu (fun z => p z.1 z.2) hd,
    ← block_diag (fun i j => (f (p i j):ℂ)),block_star,block_mul,block_mul]
  rfl

theorem block_mean (ρ : State (X × Y)) (M : X → Op Y) :
    ρ.mean (block M) = ∑ x, ∑ y, ∑ z, ρ.mat (x,y) (x,z)*M x z y := by
  simp only [State.mean,Gibbs.trace_pair,Fintype.sum_prod_type,block_entry,mul_ite,mul_zero,
    ← ite_sum_zero,sum_ite_eq',mem_univ,if_true]

theorem read_block (f : X → Q) (ρ : State (X × Y)) (M : Q → Op Y) :
    (read f ρ).mean (block M) = ρ.mean (block (M ∘ f)) := by
  rw [read_mean,block_mean]
  simp only [block_entry,if_true,Function.comp_apply]

def sectionAt (M : Op (Q × Y)) (q : Q) := M.submatrix (Prod.mk q) (Prod.mk q)

theorem read_blocks (f : X → Q) (ρ : State (X × Y)) :
    (read f ρ).mat = block (sectionAt (read f ρ).mat) := by
  ext ⟨q,y⟩ ⟨r,z⟩
  rw [block_entry]
  by_cases h : q = r
  · subst r;rw [if_pos rfl];rfl
  rw [if_neg h,read_cross _ _ h]

end JointAreaLaws.Decode
