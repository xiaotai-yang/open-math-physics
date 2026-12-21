import JointAreaLaws.Tree.Sparse

/-! One- and two-site trial estimates, with no stochastic independence
assumption on the placements. -/
noncomputable section
namespace JointAreaLaws.Tree
open Core Finset Equiv
set_option synthInstance.maxSize 512

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {m n : ℕ}
  (D : Alphabet (Key m) C) (q : Address R m → Bool)

theorem placed {x : Data R C m n} (h : x ∈ placements D n q) : sound D x q := (sound_iff _ _ _).mp h

theorem placements_ne (h : 2^m ≤ n+1) : (placements D n q).Nonempty := by
  let e : Key m ↪ Fin (n+1) :=
    Function.Embedding.nonempty_of_card_le (by rw [key_card,Fintype.card_fin];exact h) |>.some
  exact ⟨seed D e q,(sound_iff _ _ _).mpr (seed_sound _ _ _)⟩

theorem free_move (v : Slot R m n) (p : Move R C m n) (hp : p ∈ moves D v (placements D n q)) :
    relocated v p ∈ placements D n q :=
  (sound_iff _ _ _).mpr (relocate_sound D (fun _ => placed D q) hp)

theorem preserve_other {v w : Slot R m n} (h : v ≠ w)
    (p : Move R C m n) (hp : p ∈ moves D v (occupiedAt D w (placements D n q))) :
    relocated v p ∈ occupiedAt D w (placements D n q) := by
  obtain ⟨ht,_,hw⟩ := move_mem D hp
  have hy := (mem_filter.mp ht).2
  have hn : w ≠ bankSlot v.1 p.2 := fun he => hy (by rw [he];exact hw)
  refine mem_filter.mpr ⟨(sound_iff _ _ _).mpr (relocate_sound D
    (fun _ hs => placed D q (mem_filter.mp hs).1) hp),?_⟩
  rw [relocated,exchange_at,swap_apply_of_ne_of_ne (Ne.symm h) hn];exact hy

variable {μ : Data R C m n → ℝ} {B r : ℝ}

theorem single_estimate (hg : Gentle D μ B) (hb : 0 ≤ B)
    (hr : B*2^m ≤ ((n+1-2^m:ℕ):ℝ)*r) (hn : 2^m < n+1) (v : Slot R m n) :
    ∑ x ∈ placements D n q, (if x v = D.blank then 0 else μ x) ≤
      r * ∑ x ∈ placements D n q, μ x := by
  simpa only [occupiedAt,sum_filter,ite_not] using
    sparse D (fun _ => placed D q) hg hb v (free_move D q v) hr hn

theorem double_estimate (hg : Gentle D μ B) (hb : 0 ≤ B) (hr' : 0 ≤ r)
    (hr : B*2^m ≤ ((n+1-2^m:ℕ):ℝ)*r) (hn : 2^m < n+1) {v w : Slot R m n} (h : v ≠ w) :
    ∑ x ∈ placements D n q, (if x v ≠ D.blank ∧ x w ≠ D.blank then μ x else 0) ≤
      r^2 * ∑ x ∈ placements D n q,μ x := by
  have h₁ := sparse D (fun _ => placed D q) hg hb w (free_move D q w) hr hn
  have h₂ := sparse D (fun _ hx => placed D q (mem_filter.mp hx).1)
    hg hb v (preserve_other D q h) hr hn
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ hr')
  rw [sq,mul_assoc]
  apply le_trans _ h₃
  simp only [occupiedAt,sum_filter,ite_and]
  exact le_of_eq (sum_congr rfl fun i _ => by split_ifs <;> rfl)

omit [Fintype C] in
theorem gentle_load (u : Data R C m n → ℝ) (h : ∀ x,0 ≤ u x)
    (hu : ∀ x v i,u x ≤ B * u (exchange v (bankSlot v.1 i) x)) :
    Gentle D (fun x => load D x * u x) B := by
  refine ⟨fun x => mul_nonneg (load_pos _ _).le (h x),fun v x i hv hw => ?_⟩
  have hn : v ≠ bankSlot v.1 i := fun he => hv (by rw [he];exact hw)
  have ht := load_exchange D x hn hv hw
  rw [show weightAt (bankSlot v.1 (m := m) i).2 = 1 from rfl,mul_one] at ht
  have he := mul_le_mul_of_nonneg_left (hu x v i) (load_pos D x).le
  rw [← ht] at he
  dsimp only
  rw [← ht]
  apply he.trans_eq
  ring

end JointAreaLaws.Tree
