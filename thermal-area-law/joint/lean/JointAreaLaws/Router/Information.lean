import JointAreaLaws.Router.Supply
import JointAreaLaws.Router.Division

/-! Information in the actual Gibbs state on the enlarged two-dimensional lattice. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Passage (R : Type) (m : ℕ) := Links (Weak R m) siteDim

def multiplier (k : ℕ) : ℝ := 4+6*k
def linkCost (R : Type) [Fintype R] (m n k : ℕ) (ε T g u : ℝ) :=
  Paths.fee k ε (Floor.mulRate m T) g u *
    (width siteDim * ((2*m+1:ℝ) * branchSum R m n))

def delivered (R : Type) [Fintype R] (m n l k : ℕ) (t q b h T s ε g u a : ℝ) :=
  (Fintype.card (Address R m):ℝ) * (Decode.perLead l t - 16*a) -
    4*(linkCost R m n k ε T g u + Device.error R m n q b h s + tax R m n h)/a^4

variable {R : Type} [Fintype R] [DecidableEq R] {m n l k : ℕ}
  {P : Floor R m n l} {A Z : P.grid.Region} {L : Passage R m → ℕ} (Q : Paths P.grid L k)

def joins :=
  Board.connects Q (fun w : Weak R m => P.cell (entryPoint n w))
    (fun w : Weak R m => P.cell (exitPoint n w))

variable {B t q b h T s ε g u a : ℝ} {r : ℕ}

structure Ready (m n k : ℕ) (B t q b h T s ε g u a : ℝ) : Prop where
  scale : Device.Scale m n q b h T s
  thermal : amount n ≤ t
  running : h ≤ T
  norm : 1000*(m+1:ℝ)*T*amount n^2 ≤ t
  budget : multiplier k*t ≤ B
  error_nn : 0 ≤ ε
  error_le : ε ≤ 1/4
  read_pos : 0 < a
  read_le : a ≤ 1

theorem information (hp : Adjacent P) (hd : Division P A Z) (hj : joins Q)
    (ha : ∀ i,Q.extra.loc i ∉ A ∪ Z)
    (hv : Ready m n k B t q b h T s ε g u a)
    (hz : ∀ j,Board.admissible t ε g u (L j) (Floor.mulRate m T * traffic n j.1) (traffic n j.1))
    (hl : l = 4*r) (hr : 1 ≤ r) :
    ∃ H : Q.site.Local 1 B,
      delivered R m n l k t q b h T s ε g u a ≤ Q.site.cmi H.σ A Z := by
  have ht := (amount_pos _).trans_le hv.thermal
  have hh := hv.scale.overhead
  have hT := hh.trans hv.running
  let C := board hp hv.scale.small hT (zero_le_one.trans hh) hv.running hv.scale.large.le hv.thermal
  have hB (z) : P.price T t z + 6*k*t ≤ B := by
    exact (add_le_add (P.price_top (zero_le_one.trans hT) hv.norm z) le_rfl).trans
      ((le_of_eq (by unfold multiplier;ring : 4*t + 6*k*t = multiplier k*t)).trans hv.budget)
  obtain ⟨ρ,H,hρ,hrho,hw⟩ := C.install Q ht hv.error_nn hv.error_le hj hB
    (P.price_weak (zero_le_one.trans hT) t) (fun _ => le_rfl) hz
  rw [traffic_total] at hw
  refine ⟨H,?_⟩
  rw [hρ,hd.transfer Q.extra ha]
  exact (cut R m n).device_information ρ hrho hv.scale hl ht hv.read_pos hv.read_le
    (Device.bank _ _ _ _) (ideal_eq _ _ (by omega) _) hw


end JointAreaLaws.Router
