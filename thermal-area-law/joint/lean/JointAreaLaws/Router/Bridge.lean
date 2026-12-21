import JointAreaLaws.Router.Floor

/-! Each instruction uses one vertical pair or a pair of successive positions on an outgoing track. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Bridge (m : ℕ) := Pos m ⊕ Fin m
variable {m n : ℕ} {R : Type}

def front (e : Joint R m n) : Bridge m → Cell R m n
  | .inl i => upper e i
  | .inr j => upper e j.castSucc

def back (e : Joint R m n) : Bridge m → Cell R m n
  | .inl i => lower e i
  | .inr j => upper e j.succ

def dock : Bridge m := .inl 0

def pad : Penalty m → Bridge m
  | .sync | .block _ => dock
  | .finish | .reject => .inl (Fin.last m)
  | .initial i => .inl i
  | .pair j => .inr j

def span : Cmd m → Bridge m
  | .begin _ => dock
  | .fire _ i => .inl i
  | .next _ j => .inr j
  | .finish => .inl (Fin.last m)

def bridge : Item m → Bridge m := Sum.elim pad span

@[simp] theorem upper_zero (e : Joint R m n) : upper e 0 = (up e,0) := by simp [upper]
@[simp] theorem lower_zero (e : Joint R m n) : lower e 0 = (down e,0) := by simp [lower]
@[simp] theorem front_dock (e : Joint R m n) : front e dock = (up e,0) := upper_zero _
@[simp] theorem back_dock (e : Joint R m n) : back e dock = (down e,0) := lower_zero _

theorem bridge_ne (e : Joint R m n) (a : Bridge m) : front e a ≠ back e a := by
  cases a with
  | inl i => exact fun h => distinct e (congrArg Prod.fst h)
  | inr j => exact fun h => succ_ne j ((order e.2).injective (congrArg Prod.snd h.symm))

def Both (A : Cell R m n → Prop) (e : Joint R m n) (b : Bridge m) :=
  A (front e b) ∧ A (back e b)

variable {A : Cell R m n → Prop} {e : Joint R m n} {g : Cmd m} {z w : Raw R m n}

theorem Both.arm (h : Both A e (span g)) (ha : g.arm = true) : Both A e dock := by
  cases g <;> first | exact h | contradiction

theorem Both.source (h : Both A e dock) : A (up e,0) := (front_dock e) ▸ h.1
theorem Both.target (h : Both A e dock) : A (down e,0) := (back_dock e) ▸ h.2

theorem Both.incident (h : Both A e dock) {v : Slot R m n} (hv : Clock.incident e v) :
    A (v,0) := by rcases hv with rfl|rfl;exact h.source;exact h.target

theorem Both.track (h : Both A e (span g)) {i} (hi : i ∈ g.sites) : A (upper e i) := by
  cases g with
  | next b j =>
    rcases mem_insert.mp hi with rfl|h'
    · exact h.1
    rw [mem_singleton.mp h'];exact h.2
  | _ => rw [mem_singleton.mp hi];exact h.1

theorem Content.locked_iff (h : Content A z w) (f : Joint R m n) {v}
    (hv : A (v,0)) : locked f (z.1 f) v ↔ locked f (w.1 f) v := by
  refine or_congr (and_congr_right fun hl => ?_) (and_congr_right fun hl => ?_)
  · subst v;rw [h.symbol f 0 (by rwa [upper_zero])]
  subst v;rw [h.lock f hv]

theorem Content.free_iff (h : Content A z w) (hc : Both A e dock) : free z.1 e ↔ free w.1 e :=
  forall_congr' fun f => forall_congr' fun _ => forall_congr' fun _ => forall_congr'
    fun he => not_congr (h.locked_iff f (hc.incident he))

theorem tests_iff (h : Content A z w) (hc : Both A e (span g)) :
    g.tests e z ↔ g.tests e w := by
  rw [Cmd.tests,Cmd.tests,Cmd.matchAt,Cmd.matchAt]
  refine and_congr (and_congr (forall_congr' fun i => forall_congr' fun hi => ?_)
    (forall_congr' fun ha => ?_)) (and_congr (forall_congr' fun ha => h.free_iff (hc.arm ha))
    (forall_congr' fun hf => ?_))
  · rw [h.symbol e i (hc.track hi)]
  · rw [h.lock e (hc.arm ha).target]
  subst g
  have hu : A (up e,index e.2) := by simpa [span,front,upper] using hc.1
  have hv : A (down e,index e.2) := by simpa [span,back,lower] using hc.2
  rw [reverseGuard,reverseGuard,h.data _ _ hu,h.data _ _ hv]

theorem trigger_iff (h : Content A z w) (p : Penalty m) (hc : Both A e (pad p)) :
    trigger e z p ↔ trigger e w p := by
  cases p with
  | sync => rw [trigger,trigger,h.symbol e 0 hc.1,h.lock e hc.target]
  | pair j => rw [trigger,trigger,h.symbol e _ hc.1,h.symbol e _ hc.2]
  | initial i => rw [trigger,trigger,h.symbol e _ hc.1,h.work e _ hc.1]
  | finish => rw [trigger,trigger,h.symbol e _ hc.1]
  | reject => rw [trigger,trigger,h.symbol e _ hc.1,h.work e _ hc.1]
  | block b =>
    have ht : A (point e b,0) := by cases b;exact hc.target;exact hc.source
    rw [trigger,trigger,conflict,conflict,h.locked_iff e ht]
    exact and_congr Iff.rfl (exists_congr fun f => and_congr Iff.rfl (h.locked_iff f ht))


end JointAreaLaws.Router
