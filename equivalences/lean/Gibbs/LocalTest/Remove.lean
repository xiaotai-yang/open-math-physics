import Gibbs.LocalTest.Support

/-! # Compression removes the selected sites and leaves the other registers free -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}

lemma reduce (w : Vacuum D) (p : Placed D f i A) (j : S ⊆ Λ) :
    ∃ B, Placed D f j B ∧ f (pass w Λ (I \ S)) * A * f (pass w Λ (I \ S)) =
      B * f (pass w Λ (I \ S)) := by
  induction p with
  | @term X Y a b =>
    obtain ⟨Z,_,e⟩ := compress_to w a j
    refine ⟨f (D.incl j Z) * Y,.term (Local.at D j Z) b,?_⟩
    have t := congrArg f e
    simp only [map_mul] at t
    rw [←Matrix.mul_assoc,Matrix.mul_assoc _ Y,(b _).eq,
      ←Matrix.mul_assoc,t,Matrix.mul_assoc,Matrix.mul_assoc,(b _).eq]
  | add _ _ u v =>
    obtain ⟨B,g,b⟩ := u
    obtain ⟨C,h,c⟩ := v
    exact ⟨B+C,.add g h,by rw [Matrix.mul_add,Matrix.add_mul,b,c,Matrix.add_mul]⟩

lemma faithful [Nonempty μ] (w : Vacuum D) (p : Placed D f i A) (j : S ⊆ Λ)
    (b : Disjoint I S) : ‖A‖ ≤ ‖A * f (pass w Λ S)‖ := by
  let e := f.comp (D.incl j)
  have c : ∀ X, Commute A (e X) := fun X => (p.idle (Local.at D j X) b).symm
  have k := reset_norm e (w.state S) (e (w.state S).mat * A)
  rw [reset_product _ _ _ c,hit (w.pure S),one_smul,← (c _).eq] at k
  rw [pass_at w j]
  exact k

end Gibbs.LocalTest
