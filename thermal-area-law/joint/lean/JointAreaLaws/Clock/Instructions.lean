import JointAreaLaws.Clock.Step

/-! An instruction rewrites the consecutive clock pattern in its
support. A local test suffices to determine the source whenever the
clock is legal. This holds in the reverse direction as well. -/
noncomputable section
namespace JointAreaLaws.Clock
open Equiv Finset Rune
open Tree (Edge Joint)
set_option synthInstance.maxSize 512
variable {m n : ℕ}

inductive Cmd (m : ℕ)
  | begin (b : Branch)
  | fire (b : Branch) (i : Pos m)
  | next (b : Branch) (i : Fin m)
  | finish
  deriving Fintype, DecidableEq

namespace Cmd

def fromClock : Cmd m → Control m
  | .begin _ => idle m
  | .fire b i => showStage (b,i,false)
  | .next b i => showStage (b,i.castSucc,true)
  | .finish => showStage (endStage m .carry)

def target : Cmd m → Stage m
  | .begin b => (b,0,false)
  | .fire b i => (b,i,true)
  | .next b i => (b,i.succ,false)
  | .finish => endStage m .rest

def toClock (g : Cmd m) := showStage g.target

def arm : Cmd m → Bool
  | .begin _ => true
  | _ => false

def sites : Cmd m → Finset (Pos m)
  | .begin _ => {0}
  | .fire _ i => {i}
  | .next _ j => {j.castSucc,j.succ}
  | .finish => {Fin.last m}

def use (e : Edge m n) : Cmd m → Perm (Pair m)
  | .fire b i => (gate_twice e b i).toPerm _
  | .next b i => (advance_twice b i).toPerm _
  | _ => 1

def matchAt (g : Cmd m) (x y : Control m) :=
  (∀ i ∈ g.sites, x.1 i = y.1 i) ∧ (g.arm = true → x.2 = y.2)

def rewrite (g : Cmd m) (x : Control m) : Control m :=
  (fun i => Equiv.swap (g.fromClock.1 i) (g.toClock.1 i) (x.1 i),
   Equiv.swap g.fromClock.2 g.toClock.2 x.2)

theorem rewrite_twice (g : Cmd m) : Function.Involutive g.rewrite := by
  intro x
  simp [rewrite]

theorem rewrite_src (g : Cmd m) : g.rewrite g.fromClock = g.toClock := by simp [rewrite]

theorem rewrite_test (g : Cmd m) {x} (h : g.matchAt x g.fromClock) :
    g.matchAt (g.rewrite x) g.toClock := by
  constructor
  · intro i hi;rw [rewrite];simp only [h.1 _ hi,swap_apply_left]
  intro ha;rw [rewrite];simp only [h.2 ha,swap_apply_left]

theorem src_legal (g : Cmd m) : legal g.fromClock := by cases g <;> first | exact idle_ok _ | exact show_ok _
theorem dst_legal (g : Cmd m) : legal g.toClock := show_ok _

theorem away (g : Cmd m) {i : Pos m} (hi : i ∉ g.sites) :
    g.fromClock.1 i = g.toClock.1 i := by
  cases g with
  | begin b =>
    have he : i ≠ 0 := fun h => hi (mem_singleton.mpr h)
    simp [fromClock,toClock,target,idle,showStage,print,he]
  | fire b j =>
    have he : i ≠ j := fun h => hi (mem_singleton.mpr h)
    simp [fromClock,toClock,target,showStage,print,he]
  | next b j =>
    have he : i ≠ j.castSucc := fun h => hi (mem_insert.mpr (Or.inl h))
    have ht : i ≠ j.succ := fun h => hi (mem_insert_of_mem (mem_singleton.mpr h))
    have hl : i < j.castSucc ↔ i < j.succ := by
      have hn : i.val ≠ j.val := fun e => he (Fin.ext e)
      simp only [Fin.lt_def,Fin.val_succ,Fin.val_castSucc];omega
    simp only [fromClock,toClock,target,showStage,print,he,ht,hl,if_false]
  | finish =>
    have he : i ≠ Fin.last m := fun h => hi (mem_singleton.mpr h)
    simp [fromClock,toClock,target,endStage,showStage,print,he]

theorem unchanged (g : Cmd m) (x : Control m) {i} (hi : i ∉ g.sites) :
    (g.rewrite x).1 i = x.1 i := by simp [rewrite,g.away hi]

theorem keep_lock (g : Cmd m) (x : Control m) (h : g.arm = false) :
    (g.rewrite x).2 = x.2 := by
  have he : g.fromClock.2 = g.toClock.2 := by cases g <;> first | rfl | contradiction
  simp [rewrite,he]

theorem determine {x : Control m} (h : legal x) (b i a)
    (he : x.1 i = head b a) : x = showStage (b,i,a) := by
  rcases legal_decompose h with rfl|⟨s,rfl⟩
  · contradiction
  rw [(head_iff s _ _ _).mp he]

theorem source_match (g : Cmd m) {x : Control m} (h : legal x) (he : g.matchAt x g.fromClock) :
    x = g.fromClock := by
  cases g with
  | begin b =>
    rcases legal_decompose h with h|⟨s,h⟩
    · exact h
    have ht := he.2 rfl
    rw [h] at ht;contradiction
  | fire b i =>
    have ht := he.1 i (mem_singleton_self _)
    rw [fromClock,at_head] at ht
    exact determine h _ _ _ ht
  | next b j =>
    have ht := he.1 j.castSucc (mem_insert_self _ _)
    rw [fromClock,at_head] at ht
    exact determine h _ _ _ ht
  | finish =>
    have ht := he.1 (Fin.last m) (mem_singleton_self _)
    rw [fromClock,endStage,at_head] at ht
    exact determine h _ _ _ ht

theorem target_match (g : Cmd m) {x : Control m} (h : legal x) (he : g.matchAt x g.toClock) :
    x = g.toClock := by
  have hi : g.target.2.1 ∈ g.sites := by cases g <;> simp [target,sites,endStage]
  exact determine h g.target.1 _ g.target.2.2 ((he.1 _ hi).trans (at_head _ _ _))

end Cmd
end JointAreaLaws.Clock
