import JointAreaLaws.Process.Tests
import JointAreaLaws.Process.Layer

/-! Schatten bounds for a circuit with some local evolutions removed. All remaining gates on the removed sites may be arbitrary contractions. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    {G : I → Energy X} {E : Finset I → Energy (I → X)}
    {A : Op (I → X)} {z : ℂ} {n : ℕ} {x η a : ℝ}

structure Circuit (A : Op (I → X)) (G : I → Energy X)
    (E : Finset I → Energy (I → X)) (z : ℂ) (n : ℕ) (x η : ℝ) : Prop where
  steps : 0 < n
  time : 0 < z.re
  small : n*z.re < 1
  budget : stepLoss x ≤ η
  expand : ∀ s,Expansion (A * mask sᶜ (fun i => heat (G i) z)) ((-z) • (E s).mat) x

def branch (A : Op (I → X)) (V : I → Op (Fin n → X)) (s : Finset I) :=
  connect A n (s.piecewise (fun _ => 1) V)

def scale (E : Energy (I → X)) (z : ℂ) (n : ℕ) (η : ℝ) :=
  exp (log E.Z*(n*z.re)+n*η)

namespace Circuit

variable (h : Circuit A G E z n x η)

include h

theorem exact_branch (s : Finset I) :
    sx (n*z.re) (branch A (fun i => trajectory (Fin n) (G i) z) s - heat (E s) (n*z)) ≤
      n*η*scale (E s) z n η := by
  have he : (s.piecewise (fun _ => 1) fun i => trajectory (Fin n) (G i) z) =
      fun i => tensor (fun _ : Fin n => if i ∈ sᶜ then heat (G i) z else 1) := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi,tensor_one,trajectory]
  rw [branch,he,connect_tensor,List.ofFn_const,List.prod_replicate]
  exact power_error n h.steps (h.expand _) h.time h.small h.budget

theorem atoms (s : Finset I) (Y : I → Op (Fin n → X))
    (hs : ∀ i ∈ s,history (Y i))
    (ht : ∀ i ∉ s,Y i = trajectory (Fin n) (G i) z) :
    sx (n*z.re) (connect A n Y) ≤ scale (E s) z n η := by
  have hx : z.re < 1 := (le_mul_of_one_le_left h.time.le (show (1:ℝ) ≤ n by
    exact_mod_cast h.steps)).trans_lt h.small
  have hu : ∀ i, ∃ P : Fin n → Op X,(∀ t,‖P t‖ ≤ 1) ∧
      Y i = tensor (fun t => if i ∈ s then P t else heat (G i) z) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨P,hp,he⟩ := hs i hi;exact ⟨P,hp,by simpa [hi]⟩
    exact ⟨fun _ => 1,by simp,by simpa [hi,trajectory] using ht _ hi⟩
  choose P hp he using hu
  rw [funext he,connect_tensor]
  let b t := A * tensor (s.piecewise (fun i => P i t) (fun i => heat (G i) z))
  have hb (t) : sx z.re (b t) ≤ exp (log (E s).Z*z.re+η) := by
    unfold b;rw [← mask_combine,← Matrix.mul_assoc]
    exact step_bound (h.expand _) h.time hx h.budget (mask_norm s (fun i _ => hp i t))
  have hg := product (List.ofFn b) h.time.le (by simpa using h.small.le)
    (y := log (E s).Z*z.re+η) fun M hm => by
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hm;exact hb t
  rw [List.length_ofFn,mul_add,mul_left_comm (n:ℝ)] at hg
  exact hg

theorem errors (F S : Finset I) (ha : 0 ≤ a)
    (Y : I → Op (Fin n → X)) (hs : ∀ i ∈ S,Bound history (Y i) a)
    (ht : ∀ i ∉ S,Y i = F.piecewise (fun _ => 1) (fun j => trajectory (Fin n) (G j) z) i) :
    sx (n*z.re) (connect A n Y) ≤ a^S.card * scale (E (F ∪ S)) z n η := by
  refine mixed_sx _ ha (mul_pos (by exact_mod_cast h.steps) h.time) h.small hs (exp_pos _).le ?_
  intro V hv hV
  apply h.atoms
  · intro i hi
    by_cases hj : i ∈ S
    · exact hv _ hj
    have hk := (mem_union.mp hi).resolve_right hj
    rw [hV i hj,ht i hj,piecewise_eq_of_mem _ _ _ hk]
    exact ⟨fun _ => 1,by simp,tensor_one.symm⟩
  · intro i hi
    simp only [mem_union,not_or] at hi
    rw [hV _ hi.2,ht _ hi.2,piecewise_eq_of_notMem _ _ _ hi.1]

end Circuit


end JointAreaLaws.Process
