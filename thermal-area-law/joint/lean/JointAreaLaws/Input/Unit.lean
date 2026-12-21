import JointAreaLaws.Input.Allowance

/-! Expansion into local matrix units indexed by a fixed padded alphabet. Coordinates above the physical table size carry zero coefficients. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {d k p : ℕ} {Λ : Box 1 d} {Z : Λ.Region}
abbrev Pairing (d k : ℕ) := Fin (d^k) × Fin (d^k)

def select (Z : Λ.Region) (u : Pairing d k) (x y : Λ.Config) : Prop :=
  ∀ i : Λ.Point,
    if i ∈ Z then
      axis d u.1 (prior (sites Z) (pos i)) = (x i).val ∧
      axis d u.2 (prior (sites Z) (pos i)) = (y i).val
    else x i = y i

open scoped Classical in
def unit (Z : Λ.Region) (u : Pairing d k) : Op Λ.Config :=
  Matrix.of fun x y => if select Z u x y then 1 else 0

def valid (d l : ℕ) (u : Pairing d k) := u.1.val < d^l ∧ u.2.val < d^l
instance (d l : ℕ) (u : Pairing d k) : Decidable (valid d l u) := by unfold valid;infer_instance

def pad (d l : ℕ) (F : ℕ → ℕ → Gaussian) (u : Pairing d k) :=
  if valid d l u then F u.1.val u.2.val else 0

def inside (Z : Λ.Region) (x : Λ.Config) := ((Λ.split Z).symm x).1
def outside (Z : Λ.Region) (x : Λ.Config) := ((Λ.split Z).symm x).2

theorem unit_eq {u : Pairing d k} (hv : valid d Z.card u) (x y : Λ.Config) :
    select Z u x y ↔
      u.1.val = (address (inside Z x)).val ∧ u.2.val = (address (inside Z y)).val ∧
      outside Z x = outside Z y := by
  rw [← digit_unique (inside Z x) hv.1,← digit_unique (inside Z y) hv.2]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · have ht := h i.val;rw [if_pos i.property] at ht;exact ht.1
    · have ht := h i.val;rw [if_pos i.property] at ht;exact ht.2
    funext i
    have ht := h i.val;rw [if_neg (mem_compl.mp i.property)] at ht;exact ht
  rintro ⟨h₁,h₂,he⟩ i
  split
  · rename_i h;exact ⟨h₁ ⟨i,h⟩,h₂ ⟨i,h⟩⟩
  rename_i h
  exact congrFun he ⟨i,mem_compl.mpr h⟩

theorem cast_power (Λ : Box 1 d) (h : Z.card ≤ k) : d^Z.card ≤ d^k :=
  Nat.pow_le_pow_right (by exact_mod_cast dim Λ) h

theorem expansion (F : ℕ → ℕ → Gaussian) (hk : Z.card ≤ k) :
    Λ.lift Z (blockOf Z F) =
      ∑ u : Pairing d k,value (pad d Z.card F u) • unit Z u := by
  classical
  ext x y
  let i := Fin.castLE (cast_power Λ hk) (address (inside Z x))
  let j := Fin.castLE (cast_power Λ hk) (address (inside Z y))
  let a : Pairing d k := (i,j)
  have hv : valid d Z.card a := ⟨(address _).isLt,(address _).isLt⟩
  rw [Matrix.sum_apply,sum_eq_single a]
  · rw [Matrix.smul_apply,smul_eq_mul,pad,if_pos hv,unit,Matrix.of_apply]
    simp only [unit_eq hv,show a.1.val = (address (inside Z x)).val from rfl,
      show a.2.val = (address (inside Z y)).val from rfl,true_and]
    rw [Box.lift,Matrix.submatrix_apply,kroneckerMap_apply,blockOf,Matrix.of_apply,
      Matrix.one_apply]
    rfl
  · intro u _ h
    rw [Matrix.smul_apply,smul_eq_mul,pad]
    split
    · rename_i hu
      have hh : ¬select Z u x y := by
        intro he
        obtain ⟨h₁,h₂,_⟩ := (unit_eq hu _ _).mp he
        exact h (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      simp [unit,hh]
    simp
  simp

theorem pair_card (d k : ℕ) : Fintype.card (Pairing d k) = components d k := by
  simp [Pairing,components,sq]


end JointAreaLaws.Input
