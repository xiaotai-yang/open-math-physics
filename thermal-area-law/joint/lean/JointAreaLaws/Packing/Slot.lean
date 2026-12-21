import JointAreaLaws.Packing.Shape

/-! Numbering the two sites in each potential slot, across the left, central and reversed right cells. The slot numbers precede the reversal of the right cell. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Local (R k : ℕ) := Fin 3 × Fin (k+2) × Fin R × Fin 2
abbrev Slot (R k m : ℕ) := Fin m × Local R k

variable {R k n m : ℕ}

def linear (R k m : ℕ) : Slot R k m ≃ Fin (m*span R k) × Fin 2 :=
  let e₁ : (Fin (k+2) × Fin R × Fin 2) ≃ (Fin (k+2) × Fin R) × Fin 2 :=
    (prodAssoc _ _ _).symm
  let e₂ := e₁.trans (prodCongr finProdFinEquiv (Equiv.refl _))
  let e₃ := (prodCongr (Equiv.refl (Fin 3)) e₂).trans (prodAssoc _ _ _).symm
  let e₄ := e₃.trans (prodCongr (finProdFinEquiv.trans
    (finCongr (show 3*((k+2)*R)=span R k from (mul_assoc ..).symm))) (Equiv.refl _))
  ((prodCongr (Equiv.refl (Fin m)) e₄).trans (prodAssoc _ _ _).symm).trans
    (prodCongr finProdFinEquiv (Equiv.refl _))

def slab (j : Fin m) (s : Fin 3) (a : Fin (k+2)) :=
  (j.val*3 + s.val)*(k+2) + a.val

def offset (x : Local R k) := (x.1.val*(k+2)+x.2.1.val)*R+x.2.2.1.val

theorem offset_lt (x : Local R k) : offset x < span R k := by
  have ht : x.1.val*(k+2)+x.2.1.val < 3*(k+2) :=
    (Nat.add_lt_add_left x.2.1.isLt _).trans_le (by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ x.1.isLt)
  exact (Nat.add_lt_add_left x.2.2.1.isLt _).trans_le (by
    rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ ht)

theorem linear_num (j : Fin m) (x : Local R k) :
    ((linear R k m (j,x)).1).val = j.val*span R k + offset x := by
  simp only [linear,prodCongr_apply,Prod.map,Equiv.trans_apply,prodAssoc_symm_apply,
    Equiv.refl_apply,finProdFinEquiv_apply_val,finCongr_apply,Fin.val_cast]
  unfold span offset;ring

theorem linear_slab (j : Fin m) (s : Fin 3) (a : Fin (k+2)) (r : Fin R) (b : Fin 2) :
    ((linear R k m (j,s,a,r,b)).1).val = slab j s a * R + r.val := by
  rw [linear_num];unfold slab span offset;dsimp only;ring

theorem linear_bit (j : Fin m) (x : Local R k) : (linear R k m (j,x)).2 = x.2.2.2 := rfl

def extra (R k n m : ℕ) := n - m*span R k
def source (n : ℕ) (j : Fin m) (x : Local R k) :=
  label (extra R k n m) (j.val*span R k + offset x) x.2.2.2
def used (n : ℕ) (j : Fin m) (x : Local R k) :=
  live (extra R k n m) n (j.val*span R k + offset x) x.2.2.2

instance (n : ℕ) (j : Fin m) (x : Local R k) : Decidable (used n j x) := by unfold used;infer_instance

namespace Shape
variable (h : Shape R k n m)

def place (h : Shape R k n m) (s : Fin n) :=
  (linear R k m).symm (⟨rank (extra R k n m) s,rank_lt s.isLt h.upper⟩,sub (extra R k n m) s)

theorem code (s : Fin n) :
    ((linear R k m (h.place s)).1).val = rank (extra R k n m) s.val := by
  rw [place,Equiv.apply_symm_apply]
theorem part (s : Fin n) :
    (linear R k m (h.place s)).2 = sub (extra R k n m) s.val := by
  rw [place,Equiv.apply_symm_apply]

theorem assigned (s : Fin n) :
    used n (h.place s).1 (h.place s).2 ∧ source n (h.place s).1 (h.place s).2 = s.val := by
  unfold used source
  rw [← linear_num,← linear_bit,Prod.mk.eta,h.code,h.part]
  exact ⟨live_rank _ s.isLt,label_rank _ _⟩

theorem injective : Function.Injective h.place := by
  intro s t he
  apply Fin.ext;rw [← (h.assigned s).2,← (h.assigned t).2,he]

theorem back {j : Fin m} {x : Local R k} (hs : used n j x) :
    h.place ⟨source n j x,hs.2⟩ = (j,x) := by
  apply (linear R k m).injective
  have he := rank_label hs
  apply Prod.ext
  · apply Fin.ext;rw [h.code,linear_num];exact he.1
  rw [h.part,linear_bit];exact he.2

theorem number (s : Fin n) :
    (h.place s).1.val * span R k + offset (h.place s).2 = rank (extra R k n m) s := by
  rw [← linear_num,Prod.mk.eta,h.code]

theorem slab_of (s : Fin n) :
    rank (extra R k n m) s / R = slab (h.place s).1 (h.place s).2.1 (h.place s).2.2.1 := by
  have e := h.code s
  rw [← e,linear_slab,mul_comm _ R,Nat.mul_add_div h.range,
    Nat.div_eq_of_lt (h.place s).2.2.2.1.isLt,Nat.add_zero]
end Shape


end JointAreaLaws.Packing
