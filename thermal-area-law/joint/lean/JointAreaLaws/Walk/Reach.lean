import JointAreaLaws.Walk.Machine

/-! The numerical score program is required only on trials that can occur. The descent inequality certifies the two field norm bounds for every such trial. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I H : Type} {C : Context I} {D : Context H} {f : H → I}
    {J : I → Type} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
    {e : ∀ i,Code.Order (J i)} {x y : ∀ i,Counts (J i)}
    {s : ∀ i,Counts (J i) → ℤ} {n r : I → ℕ}

theorem compute (hw : Width C J) (hn : Calc C n) (hs : Small C.r n)
    (e : ∀ i,Code.Order (J i)) (s : ∀ i,Counts (J i) → ℤ)
    (score : ∀ (H : Type) (D : Context H) (f : H → I) (v : ∀ j,Counts (J (f j))),
      Extension C D f → (∀ j,Asked (menu (e (f j))) (s (f j)) (n (f j)) (v j)) →
      Coordinates D (fun j => e (f j)) v → Calc D (fun j => s (f j) (v j))) :
    Coordinates C e (fun i => state (menu (e i)) (s i) (n i)) := by
  let x i k := state (menu (e i)) (s i) k
  apply hn.counted hs (fun i k => Code.table (e i) (x i k)) (Coordinates.zero hw e)
  · exact Coordinates.size (x := fun j : Time n => x (owner j) (turn j)) (hw.size.reindex owner)
      (fun j => e (owner j)) (hs.encoded.reindex owner) fun j =>
      (state_bound _ _ (turn j)).mono j.property
  intro H D f k he hk hc hv
  have hm : Evaluation D (fun j => e (f j)) (fun j => s (f j)) (fun j => x (f j) (k j)) := by
    intro K E u v hu ha hw
    exact score _ E (f ∘ u) v (he.trans hu) (fun l => ⟨_,hk (u l),ha l⟩) hw
  exact Calc.congr (local_step (hw.pull he) hv hm) (fun _ => congrArg _ (state_next ..).symm)

open Conditioning Field Stitch
variable {A X Y Z : Type} [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {H : Line A X Y Z} {i : A} {w g : ℝ} {q : Params Y Z}
    {s : Counts (Axis Y Z) → ℤ} {P : A → Field.Pair Y Z}

theorem eligible (hq : q.Valid) (hw : 0 < w) (h : Splittable H w q.bound g P i)
    (hs : q.queries H w P i s) {v : Counts (Axis Y Z)} (hv : Asked q.axes s q.steps v) :
    (q.fields v).small (2*q.bound+1) := by
  obtain ⟨B,C,_,_,_,_,_,_,L,N,R,S,c,d,E,G,h₁,h₂,hk,hu,hb,hg⟩ := h
  have he := Params.near_score hu hw hs
  rw [hk] at he
  let F := (two q.y q.z).objective (outside L N) (center R S) q.mesh
  have hl := outside_h h₁.1 h₂.1
  have hr := center_h h₁.2.1 h₂.2.1
  have hb' : radius (outside L N) (center R S) E G ≤ q.bound :=
    le_trans (by linarith [radius_nonneg (outside L N) (center R S) E G]) hb
  have hh (x y) (hx : F x ≤ F 0) (hy : y = x ∨ y ∈ neighbors q.axes x) :
      ‖(two q.y q.z).point q.mesh y‖ ≤ 2*q.bound+1 :=
    ((two q.y q.z).neighbor_bound hl hr E G q.axes hq.pos hq.small hx hy).trans (by linarith)
  have ha : Accurate (neighbors q.axes) s F (F 0) (q.mesh^2) := by
    intro x hx y hy
    obtain ⟨hp,ht⟩ := sizes q.y q.z q.mesh y (hh x y hx hy)
    unfold F;rw [Mesh.objective,two_point]
    exact he _ hp ht
  obtain ⟨k,_,hv⟩ := hv
  have h₀ : F (state q.axes s k) ≤ F 0 := (progress (sq_pos_of_pos hq.pos) ha k 0 le_rfl).1
  exact sizes _ _ _ _ (hh _ _ h₀ hv)


end JointAreaLaws.Walk
