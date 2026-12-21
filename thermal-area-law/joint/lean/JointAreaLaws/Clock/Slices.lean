import JointAreaLaws.Clock.Hard

/-! Charge arbitrary slices of the encoded configuration graph to the
physical Hamiltonian. All data and work bits remain in the sums. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Tree Lower Real
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

def paid (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ) :=
  form (hard e q hq) (v ∘ (encode R m n).symm)

def bases (e : Joint R m n) :=
  (univ : Finset (Raw R m n)).filter fun z => z.1 e = idle m ∧ free z.1 e

@[simp] theorem mem_bases {e : Joint R m n} {z : Raw R m n} :
    z ∈ bases e ↔ z.1 e = idle m ∧ free z.1 e := by simp [bases]

def splice (e : Joint R m n) (c : Control m) (z : Raw R m n) :=
  (Function.update z.1 e c,z.2)

omit [Fintype R] in
@[simp] theorem splice_here (e : Joint R m n) (c z) : (splice e c z).1 e = c := Function.update_self _ _ _
omit [Fintype R] in
@[simp] theorem splice_twice (e : Joint R m n) (c d z) : splice e c (splice e d z) = splice e c z := by
  simp [splice]
omit [Fintype R] in
@[simp] theorem splice_self (e : Joint R m n) (z) : splice e (z.1 e) z = z := by simp [splice]
theorem splice_back {e : Joint R m n} {z} (hz : z ∈ bases e) : splice e (idle m) z = z := by
  rw [← (mem_bases.mp hz).1,splice_self]

omit [Fintype R] in
theorem splice_inj {e : Joint R m n} {x y : Raw R m n} (c d)
    (hx : x.1 e = c) (hy : y.1 e = c) (h : splice e d x = splice e d y) : x = y := by
  have he := congrArg (splice e c) h
  rw [splice_twice,splice_twice,← hx,splice_self,hx,← hy,splice_self] at he
  exact he

variable (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ)

theorem paid_nn : 0 ≤ paid hq e v := hard_nn _ _ _

theorem penalty_le :
    (∑ z, if bad e (encode R m n z) then ‖v z‖^2 else 0) ≤ paid hq e v := by
  have h := hard_bad e hq (v ∘ (encode R m n).symm)
  rw [← Equiv.sum_comp (encode R m n)] at h
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at h
  exact h

theorem slice_penalty (s : Finset (Raw R m n)) (c : Control m) (hs : s ⊆ bases e)
    (ht : ∀ z ∈ s,bad e (encode R m n (splice e c z))) :
    (∑ z ∈ s,‖v (splice e c z)‖^2) ≤ paid hq e v := by
  apply le_trans _ (penalty_le hq e v)
  apply Lower.Tape.sum_embed (splice e c)
  · intro z;split;exact sq_nonneg _;exact le_rfl
  · exact fun _ _ => mem_univ _
  · exact fun _ hi _ hj => splice_inj (idle _) _ (mem_bases.mp (hs hi)).1 (mem_bases.mp (hs hj)).1
  intro z hz;rw [if_pos (ht z hz)]

theorem slice_step (g : Cmd m) (s : Finset (Raw R m n)) (hs : s ⊆ bases e)
    (ht : ∀ z ∈ s,g = .finish → rawGuard e z.2.1) :
    (∑ z ∈ s, ‖(g.leftCoeff q:ℂ) * v (splice e g.fromClock z) -
      (g.rightCoeff e.2:ℂ)*v (Function.update z.1 e g.toClock,g.action e z.2)‖^2) ≤ paid hq e v := by
  let f := fun z => encode R m n (splice e g.fromClock z)
  have hi : Set.InjOn f s := fun _ ha _ hb he => splice_inj (idle _) _
    (mem_bases.mp (hs ha)).1 (mem_bases.mp (hs hb)).1 ((encode _ _ _).injective he)
  have ha : ∀ z ∈ s,(g.instruction q hq e).test (f z) :=
    fun z hz => atControl_test (mem_bases.mp (hs hz)).2 g z.2 (ht _ hz)
  apply le_trans _ (((g.instruction q hq e).pay s f ha hi _).trans
    (hard_step e hq (v ∘ (encode R m n).symm) g))
  refine le_of_eq (sum_congr rfl fun z hz => ?_)
  have he : (g.instruction q hq e).p (f z) =
      encode R m n (Function.update z.1 e g.toClock,g.action e z.2) :=
    atControl_step (mem_bases.mp (hs hz)).2 g z.2
  rw [he]
  simp only [f,Function.comp_apply,Equiv.symm_apply_apply]
  exact rfl

end JointAreaLaws.Clock
