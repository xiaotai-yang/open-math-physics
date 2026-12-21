import JointAreaLaws.Tree.Source

/-! Combine the transfer bounds for all copies. The physical output
depends only on the leaf positions. -/
noncomputable section
namespace JointAreaLaws.Tree
open Finset Matrix Gibbs Core Real
set_option synthInstance.maxSize 512
variable {R C E : Type} {m n : ℕ} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (O : Address R m → Test E) (v : Data R C m n → E)

def idealValue (O : Address R m → Test E) (q : Address R m → Bool) (u : E) :=
  ∑ a,if q a then (O a).value u else 0

def leafAt (n : ℕ) (a : Address R m) : Slot R m n := (a.1,external (leaf a.2))

def tip (x : Data R C m n) (u : E) :=
  amount n / 2^m * ∑ a, if x (leafAt n a) = D.code a.2 then (O a).value u else 0

def extra (x : Data R C m n) := ∑ r, away D x r
def lost (x : Data R C m n) := ∑ r,(D.junk (bank x r):ℝ)

def dilution (R : Type) [Fintype R] (m n : ℕ) (b : ℝ) :=
  Fintype.card R*(6+4*(m:ℝ))*amount n/b

def expense (b : ℝ) := ∑ e,energy D v b e

theorem routing_eq : ∑ x, tip D O x (v x) = ∑ r,output D O v r := by
  unfold tip output nodeRead meter
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,leafAt,select_leaf]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem core_eq (r : R) : coreRead D O v r = ∑ x, occupants D O x r (v x) := by
  rw [coreRead]
  unfold samples meter
  exact sum_comm

theorem route_any {b : ℝ} (hb : 0 < b) (f : Data R C m n → Address R m → Bool)
    (d : Data R C m n → R → ℝ)
    (hd : ∀ x r, |occupants D O x r (v x) - desired O (f x) r (v x)| ≤ d x r * ‖v x‖^2) :
    |(∑ x, idealValue O (f x) (v x)) - ∑ x, tip D O x (v x)| ≤
      expense D v b + dilution R m n b * mass v + ∑ x, (∑ r,d x r)*‖v x‖^2 := by
  have he : (∑ x,idealValue O (f x) (v x)) = ∑ r,∑ x,desired O (f x) r (v x) := by
    simp only [idealValue,Fintype.sum_prod_type,desired]
    rw [sum_comm]
  rw [routing_eq,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (r : R) :
      |(∑ x,desired O (f x) r (v x)) - output D O v r| ≤
        ((∑ e : Edge m n,energy D v b (r,e)) + (6+4*m)*amount n*mass v/b) +
        ∑ x,d x r*‖v x‖^2 := by
    rw [abs_sub_comm]
    apply (abs_sub_le _ (coreRead D O v r) _).trans
    rw [abs_sub_comm (output _ _ _ _)]
    refine add_le_add (transfer _ _ _ hb _) ?_
    rw [core_eq,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hd _ _)
  apply (sum_le_sum (fun r _ => hi r)).trans_eq
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    expense,Fintype.sum_prod_type, sum_comm (f := fun r x => d x r * ‖v x‖^2)]
  simp only [sum_mul,dilution]
  ring

theorem route {b : ℝ} (hb : 0 < b) :
    |(∑ x, idealValue O (read D x) (v x)) - ∑ x,tip D O x (v x)| ≤
      expense D v b + dilution R m n b * mass v + ∑ x,lost D x*‖v x‖^2 :=
  route_any D O v hb (read D) (fun x r => (D.junk (bank x r):ℝ)) (fun _ _ => counted _ _ _ _ _)

theorem trial_route {b : ℝ} (hb : 0 < b)
    (h : ∀ x, v x ≠ 0 → sound D x (content D x)) :
    |(∑ x, idealValue O (content D x) (v x)) - ∑ x,tip D O x (v x)| ≤
      expense D v b + dilution R m n b * mass v + ∑ x,extra D x * ‖v x‖^2 := by
  apply route_any D O v hb (content D) (away D)
  intro x r
  by_cases hv : v x = 0
  · have ho (T : Test E) : T.value 0 = 0 := abs_nonpos_iff.mp (by simpa using T.bound 0)
    simp [hv,occupants,desired,ho]
  rw [abs_sub_comm]
  exact placement_read D O (h _ hv) _ _

end JointAreaLaws.Tree
