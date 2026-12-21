import JointAreaLaws.Serialize.Neighbors

/-! Recovering all four local coordinates of an original site using integer division. In particular the dimension lookup for actual output sites never hits a blank slot. -/
noncomputable section
namespace JointAreaLaws.Serialize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap Ribbon Unroll
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

variable (j : Job M d R t) (hr : 0 < R) (s : Fin j.n)

theorem side_mod : side (width j) (level R (width j) j.n (rows j) s) % 3 =
    (coord j hr s).1.val := by
  change side _ (level _ _ j.Λ.length _ _) % _ = _
  rw [(geometry j hr).side_placed s,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (Fin.isLt _)];rfl

theorem layer_mod : level R (width j) j.n (rows j) s % (width j+2) =
    (coord j hr s).2.1.val := by
  unfold level
  change Packing.rank (Packing.extra _ _ j.Λ.length _) _ / _ % _ = _
  rw [(geometry j hr).slab_of s,slab,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (Fin.isLt _)];rfl

theorem lane_mod : Packing.rank (Packing.extra R (width j) j.n (rows j)) s % R =
    (coord j hr s).2.2.1.val := by
  let h := geometry j hr
  change Packing.rank (Packing.extra _ _ j.Λ.length _) _ % _ = _
  rw [← h.code s,linear_slab,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (Fin.isLt _)];rfl

theorem bit_eq : (Packing.sub (Packing.extra R (width j) j.n (rows j)) s).val =
    (coord j hr s).2.2.2.val :=
  congrArg Fin.val ((geometry j hr).part s).symm

variable {s : ∀ i,Fin (f i).n}
theorem coordinates (h : Basics C f) (hs : Calc C fun i => (s i).val) :
    Coordinate C (f := f) fun i => coord (f i) hr (s i) := by
  have hu := h.position hs
  have ht := hu.div (Calc.const C R)
  have hb := (Check.lt hs ((Calc.const C 2).mul h.excess)).select (hs.mod (Calc.const _ 2))
    (Calc.const _ 0)
  refine ⟨((h.cell_at hs).mod (Calc.const _ 3)).congr (fun i => side_mod _ _ _),
    (ht.mod h.k.succ.succ).congr (fun i => layer_mod _ _ _),
    (hu.mod (Calc.const _ R)).congr (fun i => lane_mod _ _ _),hb.congr ?_⟩
  intro i
  refine Eq.trans ?_ (bit_eq _ _ _)
  unfold Packing.sub;split <;> rfl

variable {a : ∀ i,Place (f i)}
theorem site_dimension (h : Directory C f a) (hs : Calc C fun i => (s i).val)
    (ha : ∀ i,group (f i) hr (s i) = a i) :
    Calc C fun i => (f i).Λ.spin ((f i).Λ.site (s i))+1 := by
  apply (lookup_code h.labels hs).congr
  intro i
  apply found
  exact ((geometry (f i) hr).row_of (s i)).trans (congrArg Fin.val (ha i))

theorem start_code (h : Directory C f a) :
    Calc C fun i => start (f i) (a i) := h.edge h.address

theorem stop_code (h : Directory C f a) :
    Calc C fun i => stop (f i) (a i) := h.edge h.address.succ

theorem length_code (h : Directory C f a) :
    Calc C fun i => Unroll.length (f i) (a i) := (stop_code h).sub (start_code h)

theorem length_small (h : Directory C f a) :
    Code.Small C.r fun i => Unroll.length (f i) (a i) :=
  ((h.size.trans (small_span f)).scale 2).mono fun _ => length_bound _ _


end JointAreaLaws.Serialize
