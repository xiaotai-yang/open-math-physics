import JointAreaLaws.Clock.Quiet

/-! The legal, coherently weighted placement state annihilates every
hard constraint. The proof applies to arbitrary input amplitudes. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Equiv Matrix Gibbs Real Tree Lower
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

def zeroWork (R : Type) (m n : ℕ) : Vault R m n := fun _ => clean m

def initial (q : ℝ) (n : ℕ) (f : (Address R m → Bool) → ℂ) (z : Raw R m n) : ℂ :=
  (worldWeight q z.1 : ℂ) *
    (if z.2.2 = zeroWork R m n then propagate (alphabet m) f n z.2.1 else 0)

theorem initial_in (q : ℝ) (f : (Address R m → Bool) → ℂ) {z : Raw R m n}
    (h : initial q n f z ≠ 0) :
    compatible z.1 ∧ z.2.2 = zeroWork R m n ∧ admissible (alphabet m) z.2.1 := by
  unfold initial worldWeight at h
  by_cases he : compatible z.1 <;> by_cases ht : z.2.2 = zeroWork R m n <;>
    simp only [he,ht,if_true,if_false,Complex.ofReal_zero,zero_mul,mul_zero,ne_eq,not_true_eq_false] at h
  exact ⟨he,ht,(admissible_iff _ _).mpr (propagate_sound _ f (right_ne_zero_of_mul h))⟩

omit [Fintype R] [DecidableEq R] in
theorem early (e : Edge m n) (s : Stage m) (x : Pair m) (i : Pos m)
    (h : (showStage s).1 i = .future) : (program e s x).2.2 i = x.2.2 i := by
  have ht : s.2.1 < i := by
    simp only [showStage,print] at h
    split_ifs at h; order
  obtain ⟨b,j,w⟩ := s
  cases b with
  | carry | rest => rfl
  | compare =>
    cases w
    · exact prior_clean _ _ _ _ ht
    exact after_clean _ _ _ _ ht

theorem current {y : World R m n} {e} (hy : compatible y) {s} (he : y e = showStage s)
    (x : Memory R m n) : fetch e (gauge y x) = program e.2 s (fetch e x) := by
  have hf := (hy e).2 (by rw [he];exact show_ne _)
  have ht := fetch_time hf s x
  rwa [localTime,← he,Function.update_eq_self] at ht

theorem initial_good (q : ℝ) (f : (Address R m → Bool) → ℂ) {z : Raw R m n}
    (h : initial q n f z ≠ 0) (e : Joint R m n) : ¬bad e (encode R m n z) := by
  obtain ⟨hc,hw,ht⟩ := initial_in q f h
  have hs := (hc e).1
  let x := gauge z.1 z.2
  rintro ⟨p,hp⟩
  change trigger e (z.1,x) p at hp
  cases p with
  | sync => exact hp hs.1
  | finish => exact hs.2.1 hp
  | pair j => exact hp (hs.2.2 _)
  | block b => exact no_conflict e hc b hp
  | initial j =>
    change (z.1 e).1 j = .future ∧ x.2 e j ≠ _ at hp
    apply hp.2
    rcases legal_decompose hs with he|⟨s,he⟩
    · exact congrFun ((gauge_work he z.2).trans (congrFun hw e)) j
    have hg := congrArg (fun p : Pair m => p.2.2 j) (current hc he z.2)
    exact hg.trans ((early e.2 s _ _ (he ▸ hp.1)).trans (congrFun (congrFun hw e) j))
  | reject =>
    change (z.1 e).1 (Fin.last m) = Rune.head .compare true ∧ _ at hp
    have he := Cmd.determine hs _ _ _ hp.1
    have hg := congrArg (fun p : Pair m => (p.2.2 (Fin.last m)).2) (current hc he z.2)
    exact no_equal ht.2 e ((program_test e z.2 (congrFun hw e)).mp (hg.symm.trans hp.2))

theorem initial_swap (f : (Address R m → Bool) → ℂ) (e : Joint R m n) (x : Book R m n)
    (h : rawGuard e x) : propagate (alphabet m) f n x =
    (drag e.2:ℂ)*propagate (alphabet m) f n (swapAt e x) := by
  by_cases hx : propagate (alphabet m) f n x = 0
  · by_cases hy : propagate (alphabet m) f n (swapAt e x) = 0
    · rw [hx,hy,mul_zero]
    have he := guard_backward (propagate_sound _ _ hy).1 h
    exact propagate_move _ _ he
  exact propagate_move _ _ (guard_forward (propagate_sound _ _ hx).1 h)

theorem initial_edge (f : (Address R m → Bool) → ℂ) (e : Joint R m n)
    (g : Cmd m) {x : Memory R m n} (h : g = .finish → rawGuard e x.1) :
    propagate (alphabet m) f n x.1 =
      (g.rightCoeff e.2:ℂ)*propagate (alphabet m) f n (g.action e x).1 ∧
      (g.action e x).2 = x.2 := by
  cases g with
  | finish => exact ⟨initial_swap f e x.1 (h rfl),rfl⟩
  | _ => simp [Cmd.rightCoeff,Cmd.action]

end JointAreaLaws.Clock
