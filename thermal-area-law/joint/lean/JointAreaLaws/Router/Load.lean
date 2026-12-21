import JointAreaLaws.Router.Terms

/-! Site-dependent budgets. A tree row touches only the weak scales, even next to the core or a lead. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {D d : ℕ} {Λ : Box D d} {I J : Type} [Fintype I] [Fintype J]

theorem toll_sum (p : I → Λ.Point) (f : I → J)
    (hf : ∀ i j,p i = p j → f i = f j → i = j) (s : I → ℝ) (v : Λ.Point → ℝ)
    (hv : ∀ z,0 ≤ v z) (hs : ∀ i,s i ≤ v (p i)) (z : Λ.Point) :
    ∑ i,atSite (p i) (s i) z ≤ Fintype.card J * v z := by
  refine le_trans (b := ∑ i,atSite (p i) (v z) z) (sum_le_sum fun i _ => ?_)
    (site_bound p (hv _) _ (degree _ _ hf) _)
  unfold atSite
  split
  · subst z;exact hs i
  exact le_rfl

theorem toll_inj (p : I → Λ.Point) (hp : Function.Injective p) (s : I → ℝ)
    (v : Λ.Point → ℝ) (hv : ∀ z,0 ≤ v z) (hs : ∀ i,s i ≤ v (p i)) (z : Λ.Point) :
    ∑ i,atSite (p i) (s i) z ≤ v z := by
  simpa using toll_sum p (fun _ => ()) (fun _ _ h _ => hp h) s v hv hs z

variable {R : Type} {m n l : ℕ}

def rating : Vertex m n → ℝ
  | .inr (some u) => quota (amount n) u
  | _ => amount n ^ 2

theorem amount_sq (n : ℕ) : amount n ≤ amount n ^ 2 := le_self_pow₀ (one_amount n) (by decide)

theorem rating_level (i : Vertex m n) : level i ≤ rating i := by
  rcases i with i|(_|u)
  · exact le_rfl
  · exact amount_sq _
  exact le_rfl

theorem rating_pos (i : Vertex m n) : 0 < rating i := (level_pos _).trans_le (rating_level _)
theorem rating_le (i : Vertex m n) : rating i ≤ amount n^2 := by
  rcases i with i|(_|u) <;> try exact le_rfl
  exact (div_le_self (amount_pos _).le (weight_ge _)).trans (amount_sq _)

theorem rating_dest (e : Edge m n) (h : splitEdge e = false) : Clock.rate e ≤ rating (dst e) := by
  rcases e with j|(_|(_|u))
  · exact le_rfl
  · exact le_rfl
  · change amount n ≤ quota (amount n) (root m);rw [quota,weight_root,div_one]
  contradiction

theorem rating_first (a : Arc R m n) : Clock.rate a.1.2 ≤ rating (first a).1.2 := by
  rcases a with ⟨e,j|j⟩ <;> exact rating_level (src e.2)

theorem rating_second (a : Arc R m n) (h : splitEdge a.1.2 = false) :
    Clock.rate a.1.2 ≤ rating (second a).1.2 := by
  rcases a with ⟨e,j|j⟩
  · exact rating_dest _ h
  exact rating_level (src e.2)

theorem entry_rating (w : Weak R m) : rating (entryPoint n w).1.2 = traffic n w := by
  rcases w with ⟨r,u,j|j⟩ <;> rfl

theorem exit_rating (w : Weak R m) : rating (exitPoint n w).1.2 ≤ traffic n w := by
  rcases w with ⟨r,u,j|j⟩
  · exact dst_rate (link u : Edge m n)
  exact le_rfl

theorem leaf_rating (a : Address R m) : rating (startAt n a).1.2 = ratio m n := by
  change quota (amount n) (leaf a.2) = _
  rw [ratio,quota,weight_leaf]

variable [Fintype R] [DecidableEq R]

structure Adjacent (P : Floor R m n l) : Prop where
  row : ∀ v (j : Fin m),P.grid.distance (P.cell (v,j.castSucc)) (P.cell (v,j.succ)) ≤ 1
  column : ∀ e,splitEdge e.2 = false → ∀ j,P.grid.distance (P.cell (up e,j)) (P.cell (down e,j)) ≤ 1
  path : ∀ a (j : Fin l),P.grid.distance (P.lead (a,j.castSucc)) (P.lead (a,j.succ)) ≤ 1
  contact : ∀ a,P.grid.distance (P.cell (startAt n a)) (P.lead (a,0)) ≤ 1

namespace Floor
variable (P : Floor R m n l)

open Classical in
def dataCost (z : P.grid.Point) :=
  if h : ∃ c,P.cell c = z then rating h.choose.1.2 else 0

open Classical in
def leadCost (z : P.grid.Point) : ℝ := if ∃ a,P.lead a = z then 1 else 0

theorem data_here (c) : P.dataCost (P.cell c) = rating c.1.2 := by
  have h : ∃ v,P.cell v = P.cell c := ⟨c,rfl⟩
  rw [dataCost,dif_pos h,P.cell_inj h.choose_spec]

theorem lead_here (a) : P.leadCost (P.lead a) = 1 := if_pos ⟨a,rfl⟩

theorem lead_off (c) : P.leadCost (P.cell c) = 0 :=
  if_neg fun ⟨a,ha⟩ => P.apart c a ha.symm

theorem data_nn (z) : 0 ≤ P.dataCost z := by
  unfold dataCost;split;exact (rating_pos _).le;exact le_rfl
theorem lead_nn (z) : 0 ≤ P.leadCost z := by unfold leadCost;split <;> norm_num
theorem data_top (z) : P.dataCost z ≤ amount n ^ 2 := by
  unfold dataCost;split;exact rating_le _;exact sq_nonneg _
theorem lead_top (z) : P.leadCost z ≤ 1 := by unfold leadCost;split <;> norm_num

def price (T t : ℝ) (z : P.grid.Point) :=
  1000*(m+1:ℝ)*T*P.dataCost z + 3*t*P.leadCost z
def mulRate (m : ℕ) (T : ℝ) := 2000*(m+1:ℝ)*T

theorem price_top {T t : ℝ} (hT : 0 ≤ T) (ht : 1000*(m+1:ℝ)*T*amount n^2 ≤ t) (z) :
    P.price T t z ≤ 4*t := by
  have ht' := le_trans (by positivity) ht
  unfold price
  linarith [mul_le_mul_of_nonneg_left (P.data_top z) (by positivity : 0 ≤ 1000*(m+1:ℝ)*T),
    mul_le_mul_of_nonneg_left (P.lead_top z) ht']

theorem price_weak {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (w : Weak R m) :
    P.price T t (P.cell (entryPoint n w)) + P.price T t (P.cell (exitPoint n w)) ≤
      mulRate m T * traffic n w := by
  rw [price,price,data_here,data_here,lead_off,lead_off,entry_rating,mulRate]
  linarith [mul_le_mul_of_nonneg_left (exit_rating (n := n) w) (by positivity : 0 ≤ 1000*(m+1:ℝ)*T)]

end Floor

end JointAreaLaws.Router
