import Magnets.Stock.Grid

/-! # Collecting repeated and reversed bonds on one patch -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open AxisOrder
variable [Nonempty Λ] {w₀ w₁ : Edge d → ℝ} {z₀ : ℂ}

def Coefficients (I : Region d) (b : ℝ) (w : Edge d → ℝ) :=
  ∀ e, |w e| ≤ b ∧ (w e ≠ 0 → e ∈ axial I)

def Collected (Λ I : Region d) [Nonempty Λ] (E : Finset (Edge d))
    (b : ℝ) (A : Op (Bits Λ)) :=
  ∃ z : ℂ, ∃ w, Coefficients I b w ∧ A = z • 1 + net Λ E w

lemma single_grid (p : i.val ∈ I) (q : j.val ∈ I) (g : ∃ a, j.val = step i.val a)
    (t : axial I ⊆ E) : Collected Λ I E 1 (Lee.dot i j) := by
  let e : Edge d := (i.val,j.val)
  have h : e ∈ axial I := mem_axial.mpr ⟨⟨p,q⟩,g⟩
  refine ⟨0,fun x => if x=e then 1 else 0,?_,?_⟩
  · intro k
    dsimp only
    split
    · subst k
      simp [h]
    simp
  rw [zero_smul,zero_add,net,sum_eq_single_of_mem e (t h)]
  · simp [coupling,e,pt_mem i.property,pt_mem j.property]
  intro k _ a
  simp [a]

lemma Bonds.collect (p : Bonds Adjacent I b A) (t : axial I ⊆ E) :
    Collected Λ I E b A := by
  induction p with
  | constant z =>
    refine ⟨z,0,fun _ => by simp,by simp [net]⟩
  | contact i j g a b =>
    rcases g with u|u
    · exact single_grid a b u t
    rw [dot_symm];exact single_grid b a u t
  | add _ _ u v =>
    obtain ⟨z,f,p,rfl⟩ := u
    obtain ⟨y,g,q,rfl⟩ := v
    refine ⟨z+y,f+g,fun e => ?_,by rw [add_smul,net_plus];abel⟩
    rw [Pi.add_apply]
    refine ⟨(abs_add_le _ _).trans (add_le_add (p e).1 (q e).1),fun s => ?_⟩
    by_cases h : f e = 0
    · exact (q e).2 (by simpa [h] using s)
    exact (p e).2 h
  | scale w _ u =>
    obtain ⟨z,f,p,rfl⟩ := u
    refine ⟨w*z,w • f,fun e => ?_,by rw [smul_add,smul_smul,net_scale]⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact ⟨mul_le_mul_of_nonneg_left (p e).1 (abs_nonneg _),fun s =>
      (p e).2 (right_ne_zero_of_mul s)⟩
  | loosen _ h u =>
    obtain ⟨z,f,p,rfl⟩ := u
    exact ⟨z,f,fun e => ⟨(p e).1.trans h,(p e).2⟩,rfl⟩

end Chiral
end Magnets
