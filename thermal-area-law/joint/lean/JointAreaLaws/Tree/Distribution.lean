import JointAreaLaws.Tree.Routing

/-! A normalized coherent state for each prescribed occupancy word.
The auxiliary clocks are independent of the word in the decoded basis. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Core Finset Equiv
set_option synthInstance.maxSize 512
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] {m n : ℕ}
  (D : Alphabet (Key m) C)

def admissible (x : Data R C m n) := proper D x ∧ unique D x
instance (x : Data R C m n) : Decidable (admissible D x) := by unfold admissible;infer_instance

def totalWeight (n : ℕ) (q : Address R m → Bool) :=
  ∑ x ∈ placements D n q,load D x

def density (x : Data R C m n) : ℝ :=
  if admissible D x then load D x / totalWeight D n (content D x) else 0

omit [Fintype R] [DecidableEq R] [Fintype C] in
theorem admissible_iff (x : Data R C m n) :
    admissible D x ↔ sound D x (content D x) :=
  ⟨fun h => ⟨h.1,h.2,rfl⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem totalWeight_pos (h : 2^m ≤ n+1) (q : Address R m → Bool) : 0 < totalWeight D n q :=
  sum_pos (fun _ _ => load_pos _ _) (placements_ne D q h)

theorem density_nn (x : Data R C m n) : 0 ≤ density D x := by
  unfold density;split
  · exact div_nonneg (load_pos _ _).le (sum_nonneg fun _ _ => (load_pos _ _).le)
  exact le_rfl

theorem density_in {q} {x : Data R C m n} (hx : x ∈ placements D n q) :
    density D x = load D x / totalWeight D n q := by
  have h := placed D q hx
  rw [density,if_pos (show admissible D x from ⟨h.1,h.2.1⟩),h.2.2]

theorem density_sum (h : 2^m ≤ n+1) (q : Address R m → Bool) :
    ∑ x : Data R C m n with content D x = q,density D x = 1 := by
  have he : ∑ x : Data R C m n with content D x = q,density D x =
      ∑ x ∈ placements D n q, load D x / totalWeight D n q := by
    rw [sum_filter,placements,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hs : content D x = q <;> simp only [sound,hs,density,admissible]
    · split_ifs <;> tauto
    simp
  rw [he,← sum_div]; exact div_self (totalWeight_pos _ h _).ne'

omit [Fintype R] [DecidableEq R] in
theorem unguarded {e : Joint R m n} (h : splitEdge e.2 = false) :
    weightAt (up e).2 = 1 ∧ weightAt (down e).2 = 1 ∧
    (∀ i,allowed (up e).2 i) ∧ (∀ i,allowed (down e).2 i) := by
  rcases e with ⟨r,i|(_|(_|u))⟩
  · exact ⟨rfl,rfl,fun _ => True.intro,fun _ => True.intro⟩
  · exact ⟨rfl,rfl,fun _ => True.intro,fun _ => True.intro⟩
  · exact ⟨rfl,weight_root _,fun _ => True.intro,belongs_root⟩
  contradiction

omit [Fintype R] [Fintype C] in
theorem admissible_unguarded {e : Joint R m n} (h : splitEdge e.2 = false)
    (x : Data R C m n) : admissible D x ↔ admissible D (swapAt e x) := by
  obtain ⟨_,_,h₁,h₂⟩ := unguarded h
  have ht (x : Data R C m n) (hx : admissible D x) : admissible D (swapAt e x) := by
    have he := (admissible_iff _ _).mp hx
    rw [admissible_iff,swapAt,content_eq D (v := up e) (w := down e) rfl]
    apply sound_exchange _ he (v := up e) (w := down e) rfl
    · rcases hx.1 (down e) with h|⟨i,h,_⟩
      · exact Or.inl h
      exact Or.inr ⟨_,h,h₁ _⟩
    rcases hx.1 (up e) with h|⟨i,h,_⟩
    · exact Or.inl h
    exact Or.inr ⟨_,h,h₂ _⟩
  exact ⟨ht _,fun he => by simpa using ht _ he⟩

omit [Fintype R] [Fintype C] in
theorem admissible_link {e : Joint R m n} (hs : splitEdge e.2 = true)
    {x : Data R C m n} (h : send D e x) : admissible D x ↔ admissible D (swapAt e x) := by
  obtain ⟨hw,i,hi,ht⟩ := h
  have hh : allowed (down e).2 i ∧ allowed (up e).2 i := by
    rcases e with ⟨r,a|(_|(_|u))⟩ <;> try contradiction
    exact ⟨ht,((belongs_child u i).mp ht).1⟩
  have hm : content D (swapAt e x) = content D x :=
    content_eq D (v := up e) (w := down e) rfl _
  rw [admissible_iff,admissible_iff,hm]
  constructor
  · intro hx
    exact sound_exchange _ hx (v := up e) (w := down e) rfl (Or.inl hw) (Or.inr ⟨_,hi,hh.1⟩)
  intro hx
  have hv : accepts D (up e).2 (swapAt e x (down e)) := by
    rw [swap_down];exact Or.inr ⟨_,hi,hh.2⟩
  have hw' : accepts D (down e).2 (swapAt e x (up e)) := by rw [swap_up];exact Or.inl hw
  simpa only [swapAt,exchange_twice] using
    sound_exchange _ hx (v := up e) (w := down e) rfl hv hw'

omit [Fintype C] in
theorem load_same {e : Joint R m n} (h : splitEdge e.2 = false) (x : Data R C m n) :
    load D (swapAt e x) = load D x := by
  obtain ⟨hl,hr,_⟩ := unguarded h
  refine prod_congr rfl fun i _ => ?_
  by_cases ha : i = up e
  · subst i;simp [hl]
  by_cases hb : i = down e
  · subst i;simp [hr]
  rw [swapAt,exchange_at,swap_apply_of_ne_of_ne ha hb]

omit [Fintype C] in
theorem load_send {e : Joint R m n} (hs : splitEdge e.2 = true)
    {x : Data R C m n} (h : send D e x) : load D (swapAt e x) = 2 * load D x := by
  obtain ⟨hw,i,hi,ht⟩ := h
  have hu : x (up e) ≠ D.blank := by rw [← hi];exact D.ne _
  have he := load_exchange D x (distinct e) hu hw
  have hr : weightAt (down e).2 = 2 * weightAt (up e).2 :=
    (div_eq_iff (at_pos (up e).2).ne').mp ((relative_eq _).trans (if_pos hs))
  rw [hr] at he
  exact mul_right_cancel₀ (at_pos (up e).2).ne' (he.trans (by ring))

theorem density_swap {x : Data R C m n} {e} (h : openEdge D e x) :
    density D x = ratio e.2 * density D (swapAt e x) := by
  have hm : content D (swapAt e x) = content D x :=
    content_eq D (v := up e) (w := down e) rfl _
  cases hs : splitEdge e.2 with
  | false => simp only [density,hm,load_same D hs,← admissible_unguarded D hs,ratio,hs,
      Bool.false_eq_true,if_false,one_mul]
  | true =>
    have ht := h.resolve_left (by simp [hs])
    simp only [density,hm,load_send D hs ht,← admissible_link D hs ht,ratio,hs,if_true]
    split <;> ring

theorem balanced {x : Data R C m n} {e} (h : openEdge D e x) :
    √(density D x) = drag e.2 * √(density D (swapAt e x)) := by
  rw [density_swap D h,Real.sqrt_mul (ratio_pos _).le];rfl

end JointAreaLaws.Tree
