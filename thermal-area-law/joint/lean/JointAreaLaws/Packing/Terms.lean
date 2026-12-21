import JointAreaLaws.Packing.Localize

/-! Producing the ordered list of rationally weighted matrix factors in each bin. Summing the list restores a finite sum over supports and pairs of basis vectors. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower Bits
variable {d R k m q : ℕ} {A : Type}

abbrev Pair (d R : ℕ) := Pairing d (regionCap R)
abbrev Item (d R : ℕ) := Table × Pair d R

def pairs (d R : ℕ) : List (Pair d R) := univ.toList
def items (d R : ℕ) (L : List Table) : List (Item d R) :=
  L.flatMap fun T => (pairs d R).map (Prod.mk T)

theorem items_size (d R : ℕ) (L : List Table) :
    (items d R L).length = L.length * components d (regionCap R) := by
  simp only [items,List.length_flatMap,List.length_map,pairs,length_toList,card_univ,
    pair_card,List.map_const',List.sum_replicate,smul_eq_mul]

theorem member {L : List Table} {e : Item d R} (h : e ∈ items d R L) : e.1 ∈ L := by
  obtain ⟨T,ht,he⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he;exact ht

theorem pair_sum [AddCommMonoid A] {X : Type} (d R : ℕ) (L : List X) (g : X → Table)
    (f : Item d R → A) :
    ((items d R (L.map g)).map f).sum = (L.map fun x => ∑ u,f (g x,u)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have he : ((pairs d R).map (fun u => f (g x,u))).sum = ∑ u,f (g x,u) := by
      rw [pairs,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
    change (List.map f _).sum = _
    simp only [List.map_cons,items,List.flatMap_cons,List.map_append,List.sum_append,
      List.sum_cons] at ih ⊢
    rw [ih,List.map_map];exact congrArg (· + _) he

abbrev Func (d R k m : ℕ) (A : Type) := Family (Letter d R) k m → Op A

def weight (d R p : ℕ) (b : ℚ) (e : Item d R) := value (e.1.energy d p b e.2)
def draw (Λ : Box 1 d) (e : Item d R) (F : Func d R k m A) :=
  F (family Λ e.2 e.1.1 R k m)

variable (S : Source d R)
def tables (S : Source d R) (k m q : ℕ) := (bin S k m q).map S.table

def terms (q : ℕ) (F : Func d R k m A) : Step.Terms A :=
  (items d R (tables S k m q)).map fun e => (weight d R S.p S.B e,draw S.Λ e F)

theorem sum_items [AddCommMonoid A] (k m q : ℕ) (f : Item d R → A) :
    ((items d R (tables S k m q)).map f).sum =
      ∑ Z ∈ (bin S k m q).toFinset,∑ u, f (S.table Z,u) := by
  rw [tables,pair_sum,List.sum_toFinset _ (show (bin S k m q).Nodup from S.once.filter _)]

def scalar (Z : S.Λ.Region) (u : Pair d R) := value ((S.table Z).energy d S.p S.B u)

theorem matrix (q : ℕ) (F : Func d R k m A) :
    Step.mat (terms S q F) = ∑ Z ∈ (bin S k m q).toFinset,∑ u : Pair d R,
      scalar S Z u • F (family S.Λ u (sites Z) R k m) := by
  rw [Step.mat,terms,List.map_map,sum_items];rfl

theorem amount (q : ℕ) (F : Func d R k m A) :
    Step.mass (terms S q F) = ∑ Z ∈ (bin S k m q).toFinset,∑ u : Pair d R,
      ‖scalar S Z u‖ := by
  rw [Step.mass,terms,List.map_map,sum_items];rfl

theorem contribution_of (h : Shape R k S.Λ.length m)
    (F : Func d R k m A) [Fintype A] [DecidableEq A]
    (G : Op A →⋆ₐ[ℂ] Op (Padded d R k m))
    (he : ∀ V : Family (Letter d R) k m,confined q V → G (F V) = full V) :
    G (Step.mat (terms S q F)) =
      ∑ Z ∈ (bin S k m q).toFinset,onFactor (layout S.Λ h) (S.part Z) := by
  rw [matrix,map_sum]
  apply sum_congr rfl
  intro Z hz
  obtain ⟨ht,hq⟩ := (in_bin S).mp (List.mem_toFinset.mp hz)
  rw [S.part_eq Z ht,map_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul,map_smul,physical_unit,he _ (confined_family S.Λ _ h (short S ht) hq)];rfl


end JointAreaLaws.Packing
