import JointAreaLaws.Clock.Instructions

/-! Each allowed instruction transports its clock and work state.
At the end of a carry path it acts as a whole-register swap. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Tree Real
set_option synthInstance.maxSize 512

variable {R : Type} {m n : ℕ} [DecidableEq R]

def reverseGuard (e : Joint R m n) (x : Book R m n) :=
  guard e.2 (x (down e) (index e.2)) (x (up e) (index e.2))

theorem reverse_iff (e : Joint R m n) (x : Book R m n) :
    reverseGuard e (swapAt e x) ↔ rawGuard e x := by
  rw [reverseGuard,swap_down,swap_up];rfl

namespace Cmd

def tests (e : Joint R m n) (g : Cmd m) (z : Raw R m n) :=
  g.matchAt (z.1 e) g.fromClock ∧ (g.arm = true → free z.1 e) ∧
    (g = .finish → reverseGuard e z.2.1)

def replace (e : Joint R m n) (g : Cmd m) (y : World R m n) :=
  Function.update y e (g.rewrite (y e))

theorem replace_twice (e : Joint R m n) (g : Cmd m) : Function.Involutive (replace e g) := by
  intro y;simp only [replace,Function.update_self,Function.update_idem,g.rewrite_twice (y e),
    Function.update_eq_self]

def stepPerm (e : Joint R m n) (g : Cmd m) : Perm (Raw R m n) :=
  Equiv.prodCongr ((replace_twice e g).toPerm _) (lift e (g.use e.2))

theorem step_apply (e : Joint R m n) (g : Cmd m) (z) :
    stepPerm e g z = (replace e g z.1,lift e (g.use e.2) z.2) := rfl

def leftCoeff (q : ℝ) (g : Cmd m) := if g.arm then q else 1
def rightCoeff (e : Edge m n) (g : Cmd m) := if g = .finish then drag e else 1

def instruction (q : ℝ) (hq : |q| ≤ 1) (e : Joint R m n) (g : Cmd m) : Step (Raw R m n) where
  p := g.stepPerm e
  test := g.tests e
  a := g.leftCoeff q
  b := g.rightCoeff e.2
  small := by
    constructor
    · unfold leftCoeff; split; exact hq;norm_num
    unfold rightCoeff;split
    · rw [drag,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_le_one.mpr (ratio_le _)
    norm_num

def action (e : Joint R m n) (g : Cmd m) (x : Memory R m n) : Memory R m n :=
  if g = .finish then (swapAt e x.1,x.2) else x

end Cmd

variable [Fintype R]

def atControl (y : World R m n) (e : Joint R m n) (c : Control m) (x : Memory R m n) : Raw R m n :=
  encode R m n (Function.update y e c,x)

theorem atControl_eq (y : World R m n) (e c x) :
    atControl y e c x = (Function.update y e c, gauge (Function.update y e c) x) := rfl

theorem atControl_test {y : World R m n} {e} (h : free y e) (g : Cmd m)
    (x : Memory R m n) (ht : g = .finish → rawGuard e x.1) :
    g.tests e (atControl y e g.fromClock x) := by
  rw [Cmd.tests,atControl_eq]
  refine ⟨?_,fun _ => (free_update _ _ _).mpr h,?_⟩
  · simp [Cmd.matchAt]
  intro hg
  subst g
  let s := endStage m .carry
  change reverseGuard e (gauge (localTime y e s) x).1
  have he := fetch_time h s x
  rw [show program e.2 s = flipPair m from program_swap _] at he
  have ha : (gauge (localTime y e s) x).1 (up e) = x.1 (down e) := congrArg Prod.fst he
  have hb : (gauge (localTime y e s) x).1 (down e) = x.1 (up e) :=
    congrArg (fun p => p.2.1) he
  rw [reverseGuard,ha,hb]
  exact ht rfl

theorem atControl_guard {y : World R m n} {e} (h : free y e) (x : Memory R m n)
    (ht : Cmd.tests e .finish (atControl y e (Cmd.fromClock .finish) x)) :
    rawGuard e x.1 := by
  let s := endStage m .carry
  have he := fetch_time h s x
  rw [show program e.2 s = flipPair m from program_swap _] at he
  have ha : (gauge (localTime y e s) x).1 (up e) = x.1 (down e) := congrArg Prod.fst he
  have hb : (gauge (localTime y e s) x).1 (down e) = x.1 (up e) :=
    congrArg (fun p => p.2.1) he
  have hg := ht.2.2 rfl
  change reverseGuard e (gauge (localTime y e s) x).1 at hg
  rw [reverseGuard,ha,hb] at hg;exact hg

theorem atControl_step {y : World R m n} {e} (h : free y e) (g : Cmd m)
    (x : Memory R m n) :
    g.stepPerm e (atControl y e g.fromClock x) =
      atControl y e g.toClock (g.action e x) := by
  rw [Cmd.step_apply,atControl_eq,atControl_eq]
  apply Prod.ext
  · change g.replace e (Function.update y e g.fromClock) = _
    rw [Cmd.replace,Function.update_self,Cmd.rewrite_src,Function.update_idem]
  change lift e (g.use e.2) (gauge (Function.update y e g.fromClock) x) =
    gauge (localTime y e g.target) _
  cases g with
  | begin b =>
    rw [Cmd.target,time_gauge h,program_first,show (Cmd.begin b).use e.2 = 1 from rfl,lift_one,one_mul]
    rfl
  | fire b i =>
    change lift e (Cmd.use e.2 (.fire b i)) (gauge (localTime y e (b,i,false)) x) = _
    rw [time_gauge h,Cmd.target,time_gauge h,program_gate,lift_mul,
      mul_assoc,Perm.mul_apply]
    rfl
  | next b i =>
    change lift e (Cmd.use e.2 (.next b i)) (gauge (localTime y e (b,i.castSucc,true)) x) = _
    rw [time_gauge h,Cmd.target,time_gauge h,program_step,lift_mul,
      mul_assoc,Perm.mul_apply]
    rfl
  | finish =>
    change lift e 1 (gauge (localTime y e (endStage m .carry)) x) = _
    rw [lift_one,Perm.one_apply,swap_time h]
    rfl

end JointAreaLaws.Clock
