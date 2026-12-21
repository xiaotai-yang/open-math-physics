import JointAreaLaws.Interlace.Sites

/-! Each routed interaction uses a vertical segment, its assigned horizontal row, and another vertical segment. Only the horizontal segment can leave this color’s columns. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}
namespace Color
variable (C : Color m D)

def path (C : Color m D) (n s : ℕ) (e : Trace m) : Route where
  a := C.map s (begins n s e)
  b := C.map s (ends n s e)
  height := C.high s e
  rise := by
    change spread D s (begins n s e).2 ≤ _
    rw [begin_y];exact (C.high_lo _ _).le

def travel (C : Color m D) (n s : ℕ) (e : Trace m) := (C.path n s e).n
abbrev Pin (C : Color m D) (n s : ℕ) := Pins (C.travel n s)
def whereAt (C : Color m D) (n s : ℕ) (x : C.Pin n s) := (C.path n s x.1).path x.2.val
def marking (C : Color m D) (n s : ℕ) (x : C.Pin n s) : Plan.Lane :=
  ((C.path n s x.1).part x.2.val,Router.tag (arc n x.1.1),x.1.2)

theorem start (n s : ℕ) (e : Trace m) :
    (C.path n s e).a.2 = line D m s (depthAt e) := by
  simp only [path,map,begin_y,line]

theorem finish (n s : ℕ) (e : Trace m) :
    (C.path n s e).b.2 =
      if climbs e then line D m s (depthAt e+1) else line D m s (depthAt e) := by
  simp only [path,map,end_y,line];split <;> rfl

theorem colored (n s : ℕ) (x : C.Pin n s) :
    (C.whereAt n s x).1 / D % D = C.index.val ∨
      ((C.whereAt n s x).2-(s+1)) % D = C.index.val := by
  rcases x with ⟨e,t⟩
  unfold whereAt
  dsimp only
  cases h : (C.path n s e).part t.val with
  | rise =>
    rw [Route.first_part (Route.rise_iff.mp h)]
    exact .inl (C.column_tag _)
  | across =>
    obtain ⟨h₁,h₂⟩ := Route.across_iff.mp h
    rw [Route.middle_part h₁.le h₂]
    exact .inr (C.high_tag s e)
  | drop =>
    rw [Route.final_part (Route.drop_iff.mp h).le]
    exact .inl (C.column_tag _)

variable {C} {e : Trace m}

theorem rise_range {t : ℕ} (h : (C.path n s e).part t = .rise) :
    line D m s (depthAt e) ≤ ((C.path n s e).path t).2 ∧
      ((C.path n s e).path t).2 < line D m s (depthAt e+1) := by
  have ht := Route.rise_iff.mp h
  rw [Route.first_part ht]
  simp only [Route.d1,start] at ht ⊢
  have he : (C.path n s e).height < line D m s (depthAt e+1) := C.high_hi _ _
  have hh : line D m s (depthAt e) < (C.path n s e).height := C.high_lo _ _
  omega

theorem final_range {t : ℕ} (ht : t ≤ C.travel n s e) (h : (C.path n s e).part t = .drop) :
    let y := ((C.path n s e).path t).2
    (climbs e = true → line D m s (depthAt e) < y ∧ y ≤ line D m s (depthAt e+1)) ∧
    (climbs e = false → line D m s (depthAt e) ≤ y ∧ y < line D m s (depthAt e+1)) := by
  let W := C.path n s e
  have hl := (Route.drop_iff.mp h).le
  have hu : t-(W.d1+W.d2) ≤ W.d3 := by
    change t ≤ W.d1+W.d2+W.d3 at ht;omega
  have hi := walk_range (x := W.height) (y := W.b.2) hu
  have he : line D m s (depthAt e) < W.height := C.high_lo _ _
  have hg : W.height < line D m s (depthAt e+1) := C.high_hi _ _
  have eqb : W.b.2 = if climbs e then line D m s (depthAt e+1) else line D m s (depthAt e) :=
    C.finish _ _ _
  rw [Route.final_part hl]
  change (climbs e = true → line D m s (depthAt e) < walk W.height W.b.2 (t-(W.d1+W.d2)) ∧
    walk W.height W.b.2 (t-(W.d1+W.d2)) ≤ line D m s (depthAt e+1)) ∧
    (climbs e = false → line D m s (depthAt e) ≤ walk W.height W.b.2 (t-(W.d1+W.d2)) ∧
    walk W.height W.b.2 (t-(W.d1+W.d2)) < line D m s (depthAt e+1))
  cases hb : climbs e <;> simp [hb] at eqb ⊢ <;> omega

theorem band_contains (C : Color m D) (n s : ℕ) (a : C.Pin n s) :
    s < (C.whereAt n s a).2 ∧ (C.whereAt n s a).2 ≤ line D m s m := by
  rcases a with ⟨e,t⟩
  have he := line_gt D m s (depthAt e)
  have hu := (line_strict C.pos m s).monotone (show depthAt e + 1 ≤ m from depth_lt e)
  change s < ((C.path n s e).path t.val).2 ∧ ((C.path n s e).path t.val).2 ≤ _
  cases h : (C.path n s e).part t.val with
  | rise =>
    have hb := rise_range h;omega
  | across =>
    obtain ⟨h₁,h₂⟩ := Route.across_iff.mp h
    rw [Route.middle_part h₁.le h₂]
    exact ⟨he.trans (C.high_lo _ _),(C.high_hi s e).le.trans hu⟩
  | drop =>
    have hb := final_range (Nat.le_of_lt_succ t.isLt) h
    cases hc : climbs e
    · have := hb.2 hc;omega
    have := hb.1 hc;omega
end Color


end JointAreaLaws.Interlace
