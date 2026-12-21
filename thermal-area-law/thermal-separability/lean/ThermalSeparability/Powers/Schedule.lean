import ThermalSeparability.Powers.Budget

/-! One transfer step. Powers to the left have already moved. Powers
to the right still include the spectator. Only at the active cut are
both supports present. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {L R J : List (Cut A)} {D : Cut A} {t a w K : ℝ}

def grows (D E : Cut A) := D.small.Before E.small ∧ D.big.Before E.big
def Growing (L : List (Cut A)) := L.Pairwise grows

def moved (w : ℝ) (L : List (Cut A)) := L.map fun D => fixed D.small w
def waiting (w : ℝ) (R : List (Cut A)) := R.map fun D => fixed D.big w
def rise (a : ℝ) (D : Cut A) : Slot A :=
  ⟨D.small,fun t => t-a,1,fun t => (hasDerivAt_id' t).sub_const _⟩
def fall (a w : ℝ) (D : Cut A) : Slot A :=
  ⟨D.big,fun t => a+w-t,-1,fun t => (hasDerivAt_id' t).const_sub _⟩
def transfer (L : List (Cut A)) (D : Cut A) (R : List (Cut A)) (a w : ℝ) :=
  moved w L ++ rise a D :: fall a w D :: waiting w R

theorem waiting_layout (R : List (Cut A)) (t w : ℝ) : Layout t w R (waiting w R) := by
  induction R with
  | nil => exact .nil
  | cons D R ih =>
    exact Layout.cons (S := [fixed D.big w]) (.single D.sub (.refl _) rfl) ih

theorem moved_layout {T : Plan A} (L : List (Cut A)) (h : Layout t w R T) :
    Layout t w (L++R) (moved w L ++ T) := by
  induction L with
  | nil => exact h
  | cons D L ih =>
    exact Layout.cons (S := [fixed D.small w]) (.single (.refl _) D.sub rfl) ih

theorem transfer_layout (L : List (Cut A)) (D : Cut A) (R : List (Cut A))
    (ht : t ∈ Set.Icc a (a+w)) :
    Layout t w (L ++ D::R) (transfer L D R a w) :=
  moved_layout L (Layout.cons (S := [rise a D,fall a w D])
    (.double rfl rfl (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
      (show t-a+(a+w-t)=w by ring)) (waiting_layout _ _ _))

theorem transfer_nested (h : Growing (L++D::R)) (a w : ℝ) :
    Nested (transfer L D R a w) := by
  rw [Growing,List.pairwise_append,List.pairwise_cons] at h
  rw [Nested,transfer,List.pairwise_append,List.pairwise_cons,List.pairwise_cons,
    moved,waiting,List.pairwise_map,List.pairwise_map]
  refine ⟨h.1.imp (fun v => v.1),⟨?_,?_,?_⟩,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact D.sub
    obtain ⟨E,e,rfl⟩ := List.mem_map.mp hb
    exact D.sub.trans (h.2.1.1 E e).2
  · intro b hb
    obtain ⟨E,e,rfl⟩ := List.mem_map.mp hb
    exact (h.2.1.1 E e).2
  · exact h.2.1.2.imp (fun v => v.2)
  · intro b hb c hc
    obtain ⟨E,e,rfl⟩ := List.mem_map.mp hb
    have k := h.2.2 E e D List.mem_cons_self
    rcases List.mem_cons.mp hc with rfl|hc
    · exact k.1
    rcases List.mem_cons.mp hc with rfl|hc
    · exact k.1.trans D.sub
    obtain ⟨B,v,rfl⟩ := List.mem_map.mp hc
    exact E.sub.trans (h.2.2 E e B (List.mem_cons_of_mem _ v)).2

theorem transfer_weights (L : List (Cut A)) (D : Cut A) (R : List (Cut A))
    (s : Slot A) (hs : s ∈ transfer L D R a w) (t : ℝ) :
    s.u t = w ∨ s.u t = t-a ∨ s.u t = a+w-t := by
  rcases List.mem_append.mp hs with hl|hr
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact Or.inl rfl
  rcases List.mem_cons.mp hr with rfl|hr
  · exact Or.inr (Or.inl rfl)
  rcases List.mem_cons.mp hr with rfl|hr
  · exact Or.inr (Or.inr rfl)
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact Or.inl rfl

theorem transfer_segment (h : Growing (L++D::R)) (ha : 0 ≤ a) (hw : 0 < w) :
    Segment (transfer L D R a w) a (a+w) where
  nonneg := ha
  lt := lt_add_of_pos_right _ hw
  nested := transfer_nested h _ _
  weights t ht s hs := by
    obtain ⟨x,y⟩ := ht
    rcases transfer_weights _ _ _ s hs t with e|e|e <;> linarith
  active t ht s hs := by
    obtain ⟨x,y⟩ := ht
    rcases transfer_weights _ _ _ s hs t with e|e|e <;> linarith

theorem transfer_rate (L : List (Cut A)) (D : Cut A) (R : List (Cut A))
    (a w : ℝ) (ρ : State A) :
    rate (transfer L D R a w) ρ = S (D.small.red ρ) - S (D.big.red ρ) := by
  have e (L : List (Cut A)) : rate (moved w L) ρ = 0 := by
    induction L with
    | nil => rfl
    | cons d L ih => change 0 * _ + rate (moved w L) ρ = 0; rw [ih,zero_mul,add_zero]
  have b (R : List (Cut A)) : rate (waiting w R) ρ = 0 := by
    induction R with
    | nil => rfl
    | cons d R ih => change 0 * _ + rate (waiting w R) ρ = 0; rw [ih,zero_mul,add_zero]
  rw [rate,transfer,List.map_append,List.sum_append]
  change rate (moved w L) ρ + (1 * _ + (-1 * _ + rate (waiting w R) ρ)) = _
  simp [e,b,rise,fall,sub_eq_add_neg]
  rfl

def entropyCondition (X : Op A) (D : Cut A) :=
  ∀ ρ : State A, ρ.Faithful →
    S (D.small.red ρ) - S (D.big.red ρ) + ((ρ.mean X).re + S ρ) ≤ 0

theorem transfer_limit (h : Growing (L++D::R)) (hx : X.IsHermitian)
    (he : entropyCondition X D) (hk : Budget (L ++ D::R) X K) (hw : 0 < w) (hb : w ≤ 1/2)
    (a : ℝ) :
    SpeedLimit (transfer L D R a w) X a (a+w) (16*K*w^2) := by
  intro t ht ρ hp F hf hm
  have m := hk t w hw _ (transfer_layout L D R (Set.Ioo_subset_Icc_self ht))
    (transfer_nested h _ _)
  have z := (abs_le.mp (m.price hx hp hm hf hw hb)).2
  rw [speed,hf,transfer_rate]
  linarith only [he ρ hp,z]

end ThermalSeparability.Powers
