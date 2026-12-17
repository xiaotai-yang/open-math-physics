import Magnets.Contour.Corners

/-! # Integrating zero-parity edge data without a cycle-space theorem -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def bit (C : Finset (Edge d)) (x y : Site d) := decide ((x,y) ∈ C)

def Flat (Λ : Region d) (C : Finset (Edge d)) :=
  ∀ w x z y, (w,x) ∈ axial Λ → (w,z) ∈ axial Λ → (x,y) ∈ axial Λ → (z,y) ∈ axial Λ →
    (bit C w x ^^ bit C x y) = (bit C w z ^^ bit C z y)

lemma bit_of_walls (p : (x,y) ∈ axial Λ) (σ : Site d → Bool) :
    bit (walls Λ σ) x y = (σ x ^^ σ y) := by
  unfold bit
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,mem_walls,and_iff_right p]
  cases σ x <;> cases σ y <;> decide

lemma wall_flat (Λ : Region d) (σ : Site d → Bool) : Flat Λ (walls Λ σ) := by
  intro w x z y i j k l
  rw [bit_of_walls i,bit_of_walls k,bit_of_walls j,bit_of_walls l]
  simp

def Partial (a : Site d) (n : ℕ) (C : Finset (Edge d)) (k : ℕ) (σ : Site d → Bool) :=
  ∀ x y, (x,y) ∈ axial (cube a n) → rise a y ≤ k → σ y = (σ x ^^ bit C x y)

lemma compatible (f : Flat (cube a n) C) (g : Partial a n C k σ)
    (p : (x,y) ∈ axial (cube a n)) (q : (z,y) ∈ axial (cube a n)) (u : rise a y ≤ k+1) :
    (σ x ^^ bit C x y) = (σ z ^^ bit C z y) := by
  rcases square p q with rfl|⟨w,i,j⟩
  · rfl
  have r := prior p
  have s := prior q
  rw [g w _ i (by omega),g w _ j (by omega),Bool.xor_assoc,Bool.xor_assoc,f w x z y i j p q]

lemma fill (f : Flat (cube a n) C) (k : ℕ) : ∃ σ, Partial a n C k σ := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => false,fun x y l j => ?_⟩
    have := prior l
    omega
  | succ k ih =>
    obtain ⟨σ,g⟩ := ih
    let pred := fun (y : Site d) => ∃ x, (x,y) ∈ axial (cube a n)
    let τ := fun y => if s : rise a y ≤ k then σ y else if u : pred y then
        σ u.choose ^^ bit C u.choose y else false
    refine ⟨τ,?_⟩
    intro x y i j
    have v := prior i
    have p : pred y := ⟨x,i⟩
    have l : τ x = σ x := dif_pos (by omega)
    rw [l]
    dsimp only [τ]
    by_cases t : rise a y ≤ k
    · rw [dif_pos t,g _ _ i t]
    rw [dif_neg t,dif_pos p]
    exact compatible f g p.choose_spec i j

theorem integrate (f : Flat (cube a n) C) (u : C ⊆ axial (cube a n)) :
    ∃ σ, walls (cube a n) σ = C := by
  classical
  let I := cube a n
  obtain ⟨σ,k⟩ := fill f (∑ x ∈ I, rise a x)
  refine ⟨σ,?_⟩
  ext ⟨x,y⟩
  by_cases h : (x,y) ∈ axial I
  · have r := k x y h (single_le_sum (fun _ _ => Nat.zero_le _) (mem_axial.mp h).1.2)
    rw [mem_walls,and_iff_right h]
    change σ x ≠ σ y ↔ _
    rw [r,bit]
    by_cases l : (x,y) ∈ C <;> cases σ x <;> simp [l]
  exact iff_of_false (fun v => h (wall_sub v)) (fun v => h (u v))

end Contour
end Magnets
