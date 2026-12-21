import JointAreaLaws.Plan.Bands

/-! Vertical lanes are distinguished by their endpoint, the outgoing clock lane and the control index. Horizontal lanes have distinct heights. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {m n s : ℕ} {e : Trace m}
abbrev PinAt (m n s : ℕ) := Pins (duration (m := m) n s)
abbrev Lane := Route.Piece × (Bool × Bool) × Cells.Piece siteDim
/-- This fixed cardinal is kept symbolic so reduction never enumerates the lanes. -/
private theorem finite_lanes : ∃ k : ℕ, Fintype.card Lane = k := ⟨_,rfl⟩
def laneCount := Classical.choose finite_lanes
theorem laneCount_eq : Fintype.card Lane = laneCount := Classical.choose_spec finite_lanes

def colorAt (a : PinAt m n s) : Lane :=
  ((route n s a.1).part a.2.val,Router.tag (arc n a.1.1),a.1.2)

def atPin (a : PinAt m n s) := travel n s a.1 a.2

theorem rise_range {t : ℕ} (h : (route n s e).part t = .rise) :
    row m s (depthAt e) ≤ ((route n s e).path t).2 ∧
    ((route n s e).path t).2 < row m s (depthAt e+1) := by
  have ht := Route.rise_iff.mp h
  rw [Route.first_part ht]
  change row m s (depthAt e) ≤ (begins n s e).2+t ∧ _+_ < _
  change t ≤ crossY s e - (begins n s e).2 at ht
  rw [begin_y] at ht
  simp only [route,begin_y]
  have := cross_lo s e
  have := cross_hi s e
  omega

theorem final_range {t : ℕ} (ht : t ≤ duration n s e) (h : (route n s e).part t = .drop) :
    let y := ((route n s e).path t).2
    (climbs e = true → row m s (depthAt e) < y ∧ y ≤ row m s (depthAt e+1)) ∧
      (climbs e = false → row m s (depthAt e) ≤ y ∧ y < row m s (depthAt e+1)) := by
  let W := route n s e
  have hl := (Route.drop_iff.mp h).le
  have hu : t-(W.d1+W.d2) ≤ W.d3 := by
    change t ≤ W.d1+W.d2+W.d3 at ht;omega
  have hi := walk_range (x := W.height) (y := W.b.2) hu
  have he := cross_lo s e
  have hg := cross_hi s e
  rw [Route.final_part hl]
  change (climbs e = true → _ < walk W.height W.b.2 (t-(W.d1+W.d2)) ∧ _)
    ∧ (climbs e = false → _ ∧ _)
  have eqb : W.b.2 = if climbs e then row m s (depthAt e+1) else row m s (depthAt e) := end_y _ _ _
  change row m s (depthAt e) < W.height at he
  change W.height < row m s (depthAt e+1) at hg
  change (climbs e = true → row m s (depthAt e) < walk W.height W.b.2 (t-(W.d1+W.d2)) ∧
    walk W.height W.b.2 (t-(W.d1+W.d2)) ≤ row m s (depthAt e+1)) ∧
    (climbs e = false → row m s (depthAt e) ≤ walk W.height W.b.2 (t-(W.d1+W.d2)) ∧
    walk W.height W.b.2 (t-(W.d1+W.d2)) < row m s (depthAt e+1))
  cases hb : climbs e <;> simp [hb] at eqb ⊢ <;> omega

theorem band_contains (a : PinAt m n s) :
    s < (atPin a).2 ∧ (atPin a).2 ≤ row m s m := by
  rcases a with ⟨e,t⟩
  have he := row_gt m s (depthAt e)
  have hu := (row_strict m s).monotone (show depthAt e + 1 ≤ m from depth_lt e)
  change s < ((route n s e).path t.val).2 ∧ ((route n s e).path t.val).2 ≤ _
  cases h : (route n s e).part t.val with
  | rise =>
    have hb := rise_range h;omega
  | across =>
    obtain ⟨h₁,h₂⟩ := Route.across_iff.mp h
    rw [Route.middle_part h₁.le h₂]
    exact ⟨he.trans (cross_lo _ _),(cross_hi s e).le.trans hu⟩
  | drop =>
    have hb := final_range (Nat.le_of_lt_succ t.isLt) h
    cases hc : climbs e
    · have := hb.2 hc;omega
    have := hb.1 hc;omega

theorem route_id (hn : n+1 ≤ s) {a b : Trace m}
    {t : Fin (duration n s a + 1)} {u : Fin (duration n s b + 1)}
    (h : travel n s a t = travel n s b u)
    (ha : colorAt (n := n) (s := s) ⟨a,t⟩ = colorAt ⟨b,u⟩) : a = b := by
  have he : (route n s a).path t.val = (route n s b).path u.val := h
  obtain ⟨hp,ht,hw⟩ := show (route n s a).part t.val = (route n s b).part u.val ∧
      Router.tag (arc n a.1) = Router.tag (arc n b.1) ∧ a.2 = b.2 from
    ⟨(Prod.mk.inj ha).1,(Prod.mk.inj (Prod.mk.inj ha).2)⟩
  cases hx : (route n s b).part u.val with
  | rise =>
    have hA := rise_range (hp.trans hx)
    have hB := rise_range hx
    rw [he] at hA
    have hd := left_band hA.1 hA.2 hB.1 hB.2
    rw [Route.first_part (Route.rise_iff.mp (hp.trans hx)),Route.first_part (Route.rise_iff.mp hx)] at he
    have hey : begins n s a = begins n s b := Prod.ext (Prod.mk.inj he).1 (by rw [begin_y,begin_y,hd])
    exact Prod.ext ((arc_inj n) (first_tag _ _ (pos_inj hn hey) ht)) hw
  | across =>
    obtain ⟨h₁,h₂⟩ := Route.across_iff.mp (hp.trans hx)
    obtain ⟨h₃,h₄⟩ := Route.across_iff.mp hx
    rw [Route.middle_part h₁.le h₂,Route.middle_part h₃.le h₄] at he
    exact unique_height s (Prod.mk.inj he).2
  | drop =>
    have hA := final_range (Nat.le_of_lt_succ t.isLt) (hp.trans hx)
    have hB := final_range (Nat.le_of_lt_succ u.isLt) hx
    rw [he] at hA
    have hc : climbs a = climbs b := (Prod.mk.inj ht).2
    have hd : depthAt a = depthAt b := by
      cases hC : climbs b
      · exact left_band (hA.2 (hc.trans hC)).1 (hA.2 (hc.trans hC)).2 (hB.2 hC).1 (hB.2 hC).2
      exact right_band (hA.1 (hc.trans hC)).1 (hA.1 (hc.trans hC)).2 (hB.1 hC).1 (hB.1 hC).2
    rw [Route.final_part (Route.drop_iff.mp (hp.trans hx)).le,Route.final_part (Route.drop_iff.mp hx).le] at he
    have hey : ends n s a = ends n s b := Prod.ext (Prod.mk.inj he).1 (by rw [end_y,end_y,hd,hc])
    exact Prod.ext ((arc_inj n) (second_tag _ _ (pos_inj hn hey) ht)) hw

theorem pin_inj (hn : n+1 ≤ s) (a b : PinAt m n s) (h : atPin a = atPin b)
    (ht : colorAt a = colorAt b) : a = b := by
  rcases a with ⟨a,t⟩;rcases b with ⟨b,u⟩
  have he := route_id hn (a := a) (b := b) (t := t) (u := u) h ht
  subst b
  have hp : (route n s a).part t.val = (route n s a).part u.val := (Prod.mk.inj ht).1
  have hu := Route.unique (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ u.isLt) hp h
  rw [Fin.ext hu]


end JointAreaLaws.Plan
