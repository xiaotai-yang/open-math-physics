import JointAreaLaws.Lower.Energy

/-! Finite, local quantum instruments. Each outcome carries a linear
Kraus map, with the completeness identity imposed on every input vector.
Vectors on unnormalized branches include their Born weight. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

abbrev Vec (A B : Type) := A × B → ℂ

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

structure Instrument (A C I : Type) [Fintype A] [Fintype C] [Fintype I] where
  op : I → (A → ℂ) →ₗ[ℂ] (C → ℂ)
  total : ∀ v, ∑ i, mass (op i v) = mass v

namespace Instrument
variable (P : Instrument A C I) (Q : Instrument B D J)

def west (i : I) (v : Vec A B) : Vec C B :=
  fun z => P.op i (fun a => v (a,z.2)) z.1

def east (j : J) (v : Vec A B) : Vec A D :=
  fun z => Q.op j (fun b => v (z.1,b)) z.2

def both (ij : I × J) (v : Vec A B) : Vec C D := Q.east ij.2 (P.west ij.1 v)

omit [Fintype B] in
theorem west_add (i : I) (v w : Vec A B) (c : ℂ) :
    P.west i (v+c • w) = P.west i v + c • P.west i w := by
  ext1 z
  change P.op i ((fun a => v (a,z.2)) + c • (fun a => w (a,z.2))) z.1 = _
  rw [map_add,map_smul]
  rfl

omit [Fintype A] in
theorem east_add (j : J) (v w : Vec A B) (c : ℂ) :
    Q.east j (v+c • w) = Q.east j v + c • Q.east j w := by
  ext1 z
  change Q.op j ((fun b => v (z.1,b)) + c • (fun b => w (z.1,b))) z.2 = _
  rw [map_add,map_smul]
  rfl

theorem both_add (i : I × J) (v w : Vec A B) (c : ℂ) :
    P.both Q i (v+c • w) = P.both Q i v + c • P.both Q i w := by
  rw [both,west_add,east_add];rfl

theorem west_total (v : Vec A B) : ∑ i, mass (P.west i v) = mass v := by
  have h := sum_congr (s₁ := univ) rfl fun b _ => P.total (fun a => v (a,b))
  simp only [mass,west,Fintype.sum_prod_type] at h ⊢
  rw [sum_comm] at h
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [h,sum_comm]

theorem east_total (v : Vec A B) : ∑ j, mass (Q.east j v) = mass v := by
  simp only [mass,east,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => Q.total (fun b => v (a,b))

theorem both_total (v : Vec A B) : ∑ i, mass (P.both Q i v) = mass v := by
  rw [Fintype.sum_prod_type]
  simp only [both,east_total,west_total]

def linear (f : (A → ℂ) → C → ℂ) (h : ∀ v w (c : ℂ),f (v+c • w) = f v + c • f w) :
    (A → ℂ) →ₗ[ℂ] (C → ℂ) where
  toFun := f
  map_add' x y := by simpa using h x y 1
  map_smul' c v := by
    have h₀ : f 0 = 0 := by
      have ht := h 0 0 1
      simpa using ht
    simpa [h₀] using h 0 v c

def single (f : (A → ℂ) → C → ℂ) (h : ∀ v w (c : ℂ),f (v+c • w) = f v + c • f w)
    (hm : ∀ v, mass (f v) = mass v) : Instrument A C Unit where
  op _ := linear f h
  total v := by rw [Fintype.sum_unique]; exact hm v

def perm (e : C ≃ A) : Instrument A C Unit :=
  single (fun v => v ∘ e) (fun _ _ _ => rfl) (fun v => e.sum_comp (fun a => ‖v a‖^2))

def slice (e : (I × C) ≃ A) : Instrument A C I where
  op i := linear (fun v c => v (e (i,c))) (fun _ _ _ => rfl)
  total v := by
    have h := e.sum_comp (fun a => ‖v a‖^2)
    rw [Fintype.sum_prod_type] at h
    exact h
end Instrument
end JointAreaLaws.Distill
