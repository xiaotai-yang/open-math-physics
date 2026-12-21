import JointAreaLaws.Ribbon.Cycle

/-! A constant virtual label combines a finite sum of closed products. The scalar coefficient is charged at the first group only. -/
noncomputable section
namespace JointAreaLaws.Ribbon
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {X J A : Type} [Fintype X] [DecidableEq X] [Fintype J] [Fintype A] [DecidableEq A]
    {n : ℕ}

omit [Fintype A] [DecidableEq A] in
theorem constant_of_cycle (f : Fin n → A) (h : ∀ i,f i = f (finRotate n i)) :
    ∀ i j,f i = f j := by
  intro i j
  let z : Fin n := ⟨0,Fin.pos i⟩
  have he (a : ℕ) (ha : a < n) : f ⟨a,ha⟩ = f z := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have hp : finRotate n ⟨a,by omega⟩ = ⟨a+1,ha⟩ :=
        Fin.ext ((Fold.rotate_mod _).trans (Nat.mod_eq_of_lt ha))
      rw [← hp,← h];exact ih _
  exact (he _ i.isLt).trans (he _ j.isLt).symm

omit [DecidableEq A] in
theorem diagonal_sum (hn : 0 < n) (F : (Fin n → A) → ℂ)
    (h : ∀ f,F f ≠ 0 → ∀ i,f i = f (finRotate n i)) :
    ∑ f,F f = ∑ a,F (fun _ => a) := by
  classical
  let c (a : A) (_ : Fin n) := a
  let z : Fin n := ⟨0,hn⟩
  have hc : Function.Injective c := fun _ _ he => congrFun he z
  rw [← sum_image (s := univ) (f := F) hc.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro f _ hf
  by_contra he
  exact hf (mem_image.mpr ⟨f z,mem_univ _,funext fun i => constant_of_cycle f (h _ he) _ i⟩)

def label (i : Fin n) (c : A → Gaussian) (T : A → Tile J X) : Tile (A × J) X :=
  fun a b x y => if a.1 = b.1 then
    Gaussian.times (if i.val = 0 then c a.1 else Gaussian.real 1) (T a.1 a.2 b.2 x y) else 0

omit [Fintype X] [DecidableEq X] in
theorem labeled (hn : 0 < n) (c : A → Gaussian) (T : A → Fin n → Tile J X) :
    eval (finRotate n) (fun i => label i c (fun a => T a i)) =
      ∑ a,value (c a) • eval (finRotate n) (T a) := by
  ext x y
  rw [entry,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,entry]
  let L (i : Fin n) (a b : A) : Op J :=
    Matrix.of fun s t => value (label i c (fun a => T a i) (a,s) (b,t) (x i) (y i))
  refine (Loop.products (finRotate n) L).trans ?_
  rw [diagonal_sum hn]
  · refine sum_congr rfl fun a _ => ?_
    let K (i : Fin n) : Op J := Matrix.of fun s t => value (T a i s t (x i) (y i))
    let γ (i : Fin n) := if i = (⟨0,hn⟩ : Fin n) then value (c a) else 1
    have he (i) : L i a a = γ i • K i := by
      ext s t
      by_cases hz : i.val = 0
      · have hh : i = (⟨0,hn⟩ : Fin n) := Fin.ext hz
        simp [L,γ,K,label,hh]
      have hh : i ≠ (⟨0,hn⟩ : Fin n) := fun e => hz (congrArg Fin.val e)
      simp [L,γ,K,label,hz,hh]
    simp only [he,Loop.constants,γ,prod_ite_eq',mem_univ,if_true];rfl
  intro f hf i
  by_contra hi
  apply hf
  rw [Loop.value]
  exact sum_eq_zero fun _ _ => prod_eq_zero (mem_univ i) (by simp [L,label,hi])

theorem material_sum (hn : 0 < n) (c : A → Gaussian)
    (T : A → Fin n → Tile J (X × X × X)) :
    material (finRotate n) (fun i => label i c (fun a => T a i)) =
      ∑ a,value (c a) • material (finRotate n) (T a) := by
  simp only [material,labeled hn,map_sum,map_smul]


end JointAreaLaws.Ribbon
