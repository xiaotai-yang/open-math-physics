import JointAreaLaws.Router.Load

/-! Bounding all instructions retained on the grid. Each bridge uses one of four possible labels at each endpoint. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {D d : ℕ} {Λ : Box D d} {I J X : Type} [Fintype I] [Fintype J]
  [Fintype X] [DecidableEq X] {e : X ≃ Λ.Config}

theorem listed (p q : I → Λ.Point) (f : I → J)
    (hp : ∀ i j,p i = p j → f i = f j → i = j)
    (hq : ∀ i j,q i = q j → f i = f j → i = j)
    (s : I → ℝ) (u v : Λ.Point → ℝ)
    (hu : ∀ z,0 ≤ u z) (hv : ∀ z,0 ≤ v z)
    (hu' : ∀ i,s i ≤ u (p i)) (hv' : ∀ i,s i ≤ v (q i))
    (T : I → Op X)
    (h : ∀ i,Supply e (T i) (fun z => atSite (p i) (s i) z + atSite (q i) (s i) z)) :
    Supply e (∑ i,T i) (fun z => Fintype.card J*(u z+v z)) := by
  refine (Supply.sum univ T
    (fun i z => atSite (p i) (s i) z + atSite (q i) (s i) z) (fun i _ => h i)).mono ?_
  intro z
  rw [sum_add_distrib,mul_add]
  exact add_le_add (toll_sum _ _ hp _ u hu hu' z) (toll_sum _ _ hq _ v hv hv' z)

theorem serial (p q : I → Λ.Point) (hp : Function.Injective p) (hq : Function.Injective q)
    (s : ℝ) (u v : Λ.Point → ℝ)
    (hu : ∀ z,0 ≤ u z) (hv : ∀ z,0 ≤ v z)
    (hu' : ∀ i,s ≤ u (p i)) (hv' : ∀ i,s ≤ v (q i))
    (T : I → Op X)
    (h : ∀ i,Supply e (T i) (fun z => atSite (p i) s z + atSite (q i) s z)) :
    Supply e (∑ i,T i) (fun z => u z+v z) := by
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul] using
    listed p q (fun _ => ()) (fun _ _ he _ => hp he) (fun _ _ he _ => hq he)
      (fun _ => s) u v hu hv hu' hv' T h

variable {R : Type} [Fintype R] [DecidableEq R] {m n l : ℕ}
  {P : Floor R m n l} {T q : ℝ} (hq : |q| ≤ 1)

def toll (T : ℝ) (a : Arc R m n) :=
  if splitEdge a.1.2 then 0 else 100*(m+1:ℝ)*T*Clock.rate a.1.2

theorem Adjacent.edge (hp : Adjacent P) (a : Arc R m n) (h : splitEdge a.1.2 = false) :
    P.grid.distance (P.cell (first a)) (P.cell (second a)) ≤ 1 := by
  rcases a with ⟨e,i|j⟩
  · exact hp.column e h (order e.2 i)
  change splitEdge e.2 = false at h
  change P.grid.distance (P.cell (upper e j.castSucc)) (P.cell (upper e j.succ)) ≤ 1
  rw [upper,upper,order_plain h]
  exact hp.row _ _

theorem local_edge (hp : Adjacent P) (hT : 1 ≤ T) (a : Arc R m n) :
    Supply P.pack (localEdge hq T l a) (fun z =>
      atSite (P.cell (first a)) (toll T a) z + atSite (P.cell (second a)) (toll T a) z) := by
  rw [localEdge]
  cases h : splitEdge a.1.2
  · simp only [toll,h,Bool.false_eq_true,if_false]
    exact Supply.pair (e := P.pack) _ _ (chunk_acts hq T P _ _) (chunk_star _ _ _ _ _)
      (hp.edge a h) (chunk_norm hq T hT _ _ _)
  simp only [toll,h,if_true,atSite,ite_self,add_zero]
  exact Supply.zero _

theorem solid (hp : Adjacent P) (hT : 1 ≤ T) :
    Supply P.pack (∑ a : Arc R m n,localEdge hq T l a)
      (fun z => 800*(m+1:ℝ)*T*P.dataCost z) := by
  let u z := 100*(m+1:ℝ)*T*P.dataCost z
  have ht : 0 ≤ T := by linarith
  have hu (z) : 0 ≤ u z := mul_nonneg (by positivity) (P.data_nn z)
  have hl (a : Arc R m n) : toll T a ≤ u (P.cell (first a)) := by
    unfold toll;split
    · exact hu _
    unfold u; rw [Floor.data_here]
    exact mul_le_mul_of_nonneg_left (rating_first a) (by positivity)
  have hr (a : Arc R m n) : toll T a ≤ u (P.cell (second a)) := by
    unfold toll;split
    · exact hu _
    rename_i hh
    unfold u;rw [Floor.data_here]
    exact mul_le_mul_of_nonneg_left (rating_second a (by simpa using hh)) (by positivity)
  have he := listed (e := P.pack) (fun a => P.cell (first a)) (fun a => P.cell (second a)) tag
    (fun a b h => first_tag _ _ (P.cell_inj h)) (fun a b h => second_tag _ _ (P.cell_inj h))
    (toll T) u u hu hu hl hr (localEdge hq T l) (local_edge hq hp hT)
  apply he.mono
  intro z;unfold u;rw [show Fintype.card (Bool × Bool) = 4 by decide]
  push_cast;exact le_of_eq (by ring)


end JointAreaLaws.Router
