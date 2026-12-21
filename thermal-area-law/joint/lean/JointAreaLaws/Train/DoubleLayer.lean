import JointAreaLaws.SimulationLaws

/-!
The MPS and MPO specified by the emitted string. Absorb the exact
normalizing scalar into the first site tensor. Contracting the doubled
physical legs site by site constructs the MPO with virtual label (a,b).
-/
noncomputable section
namespace JointAreaLaws.Train
open Gibbs CkgGap Matrix Finset Bits
open scoped Kronecker
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n d : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    {Λ : Box 1 d}

theorem ordered_sum (S : Fin n → Type) [∀ i,Fintype (S i)]
    (L : ∀ i,S i → Op A) :
    (List.ofFn fun i => ∑ x,L i x).prod =
      ∑ v : ∀ i,S i,(List.ofFn fun i => L i (v i)).prod := by
  induction n with
  | zero => rw [Fintype.sum_unique];simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => S i.succ) (fun i => L i.succ),
      ← (Fin.consEquiv S).sum_comp,Fintype.sum_prod_type,Matrix.sum_mul]
    apply sum_congr rfl
    intro x _
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    conv_rhs => rw [List.ofFn_succ,List.prod_cons]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem ordered_tensor (L R : Fin n → Op A) :
    (List.ofFn fun i => L i ⊗ₖ R i).prod =
      (List.ofFn L).prod ⊗ₖ (List.ofFn R).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.prod_cons,mul_kronecker_mul]
    rw [ih]

abbrev Tensors (Λ : Box 1 d) (A : Type) :=
  (i : Fin Λ.length) → Trains.Symbol Λ i → Trains.Symbol Λ i → Op A

def contract (z : A) (L : Tensors Λ A) : Op Λ.Config :=
  Matrix.of fun x y => (List.ofFn fun i => L i (x (Λ.site i)) (y (Λ.site i))).prod z z

def doubleLayer (L : Tensors Λ A) : Tensors Λ (A × A) :=
  fun i x y => ∑ s, L i x s ⊗ₖ (starRingEnd ℂ).mapMatrix (L i y s)

def coordinates (Λ : Box 1 d) : Λ.Config ≃ ((i : Fin Λ.length) → Trains.Symbol Λ i) :=
  (Equiv.piCongrLeft (fun i => Fin (Λ.spin i+1)) (Normalize.sitesEquiv Λ)).symm

theorem contract_double (z : A) (L : Tensors Λ A) :
    contract (z,z) (doubleLayer L) = contract z L * (contract z L)ᴴ := by
  ext x y
  let F (x : Λ.Config) (i : Fin Λ.length) s := L i (x (Λ.site i)) s
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ ((coordinates Λ).sum_comp
    (fun v => (List.ofFn (fun i => F x i (v i))).prod z z *
      star ((List.ofFn (fun i => F y i (v i))).prod z z))).symm
  rw [contract,Matrix.of_apply]
  unfold doubleLayer
  rw [ordered_sum,Matrix.sum_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [ordered_tensor,kroneckerMap_apply]
  have he := map_list_prod (starRingEnd ℂ).mapMatrix (List.ofFn (fun i => F y i (v i)))
  rw [List.map_ofFn] at he
  exact congrArg (fun D : Op A => (List.ofFn fun i => F x i (v i)).prod z z * D z z) he.symm

variable (T : Train Λ)

def zeroIndex : Fin T.bond := ⟨0,Nat.succ_pos _⟩

def mps : Tensors Λ (Fin T.bond) :=
  fun i x y =>
    let P := Matrix.of fun a b => value (T.tensor i x y a b)
    if i.val = 0 then (matHsNorm T.amplitude:ℂ)⁻¹ • P else P

def mpo : Tensors Λ (Fin T.bond × Fin T.bond) := doubleLayer T.mps

theorem scale_first (hn : 0 < n) (c : ℂ) (L : Fin n → Op A) :
    (List.ofFn fun i => if i.val=0 then c • L i else L i).prod = c • (List.ofFn L).prod := by
  cases n with
  | zero => omega
  | succ n => simp only [List.ofFn_succ,List.prod_cons,Fin.val_zero,if_true,Fin.val_succ,
      Nat.succ_ne_zero,if_false,Matrix.smul_mul]

theorem mps_eq : contract T.zeroIndex T.mps = T.normalized := by
  ext x y
  rw [contract,Matrix.of_apply]
  change (List.ofFn fun i => if i.val=0 then (matHsNorm T.amplitude:ℂ)⁻¹ • T.slice x y i
      else T.slice x y i).prod T.zeroIndex T.zeroIndex = _
  exact congrArg (fun P : Op (Fin T.bond) => P T.zeroIndex T.zeroIndex)
    (scale_first (Nat.succ_pos _ : 0 < Λ.length) (matHsNorm T.amplitude:ℂ)⁻¹ (T.slice x y))

theorem mpo_eq : contract (T.zeroIndex,T.zeroIndex) T.mpo = T.density := by
  rw [mpo,contract_double,T.mps_eq];rfl

theorem mpo_bond : Fintype.card (Fin T.bond × Fin T.bond) = T.bond^2 := by
  simp [sq]

end JointAreaLaws.Train
