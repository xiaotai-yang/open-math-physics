import JointAreaLaws.Stitch.Channels

/-! A three-part system and its endpoint observables. Pulling back the two exterior variables preserves positivity of the combined energy. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y T V W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def placeL (A B T : Type) [Fintype A] [Fintype B] [Fintype T]
    [DecidableEq A] [DecidableEq B] [DecidableEq T] :=
  onFactor (move A B T)
def placeR (A B T : Type) [Fintype A] [Fintype B] [Fintype T]
    [DecidableEq A] [DecidableEq B] [DecidableEq T] :=
  onFactor ((prodCongr (prodComm A B) (Equiv.refl T)).trans (move B A T))

def total (L : Op (A × T)) (R : Op (B × T)) (M : Op T) :=
  placeL A B T L + placeR A B T R + Cells.rightOp (A × B) T M

def extend (A : Type) [Fintype A] [DecidableEq A] (e : T ≃ X × Y) :=
  onFactor ((prodCongr (Equiv.refl A) e).trans (prodAssoc _ _ _).symm)

theorem extend_pair (e : T ≃ X × Y) (P : Op A) (Q : Op X) :
    extend A e (P ⊗ₖ Q) = P ⊗ₖ onFactor e Q := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact mul_assoc (P a b) (Q (e i).1 (e j).1) ((1:Op Y) (e i).2 (e j).2)

theorem placeL_pair (B : Type) [Fintype B] [DecidableEq B] (P : Op A) (M : Op T) :
    placeL A B T (P ⊗ₖ M) = leftOp A B P ⊗ₖ M := left_factor _ _ _

theorem placeR_pair (A : Type) [Fintype A] [DecidableEq A] (P : Op B) (M : Op T) :
    placeR A B T (P ⊗ₖ M) = Cells.rightOp A B P ⊗ₖ M := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  exact mul_right_comm (P b d) (M x y) ((1:Op A) a c)

namespace Lift
variable (U : Lift V A X) (J : Lift W B Y)

theorem product_left (L : Op (A × T)) :
    (U.pair J).withTail (placeL A B T L) = placeL V W T (U.withTail L) := by
  obtain ⟨P,Q,he,_⟩ := schmidt_decomposition L
  rw [he,map_sum,Lift.sum,Lift.sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [placeL_pair,tensor,tensor,placeL_pair,Cells.left_eq,Cells.left_eq,pair_pull,pull_one]

theorem product_right (R : Op (B × T)) :
    (U.pair J).withTail (placeR A B T R) = placeR V W T (J.withTail R) := by
  obtain ⟨P,Q,he,_⟩ := schmidt_decomposition R
  rw [he,map_sum,Lift.sum,Lift.sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [placeR_pair,tensor,tensor,placeR_pair,Cells.right_eq,Cells.right_eq,pair_pull,pull_one]

theorem product_total (L : Op (A × T)) (R : Op (B × T)) (M : Op T) :
    (U.pair J).withTail (total L R M) = total (U.withTail L) (J.withTail R) M := by
  rw [total,total,add,add,product_left,product_right,Cells.right_eq,tensor,pull_one,Cells.right_eq]

theorem pull_extend {Z : Type} [Fintype Z] [DecidableEq Z] (e : T ≃ Y × Z) (M : Op (A × Y)) :
    U.withTail (extend A e M) = extend V e (U.withTail M) := by
  obtain ⟨P,Q,he,_⟩ := schmidt_decomposition M
  rw [he,map_sum,Lift.sum,Lift.sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [extend_pair,tensor,tensor,extend_pair]

end Lift

theorem pull_positive {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (e : T ≃ X × Z) (g : T ≃ Y × Z') (U : Lift T A V) (J : Lift T B W)
    {L : Op (A × X)} {R : Op (B × Y)} {M : Op T}
    (hp : 0 ≤ total (extend A e L) (extend B g R) M) :
    0 ≤ total (extend T e (U.withTail L)) (extend T g (J.withTail R)) M := by
  have h := (U.pair J).nonneg hp
  rwa [Lift.product_total,Lift.pull_extend,Lift.pull_extend] at h


end JointAreaLaws.Stitch
