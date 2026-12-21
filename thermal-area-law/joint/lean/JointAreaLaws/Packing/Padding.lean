import JointAreaLaws.Packing.Digits

/-! Division by each actual site dimension splits the uniform letters into physical coordinates and independent auxiliary coordinates. Unused slots contribute only auxiliary degrees of freedom. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input
variable {d R k m : ℕ} (Λ : Box 1 d)

def sizeAt (z : Slot R k m) :=
  if h : used Λ.length z.1 z.2 then Λ.spin (Λ.site ⟨source Λ.length z.1 z.2,h.2⟩)+1 else 1

theorem size_pos (z : Slot R k m) : 0 < sizeAt Λ z := by unfold sizeAt;split <;> omega

theorem size_le (z : Slot R k m) : sizeAt Λ z ≤ d := by
  unfold sizeAt;split
  · exact Λ.bound _
  exact le_trans (Nat.succ_pos _) (Λ.bound (fun _ => 0))

theorem divides (z : Slot R k m) : sizeAt Λ z ∣ d.factorial :=
  Nat.dvd_factorial (size_pos _ _) (size_le _ _)

theorem used_size {j : Fin m} {l : Local R k} (hs : used Λ.length j l) :
    sizeAt Λ (j,l) = Λ.spin (Λ.site ⟨source Λ.length j l,hs.2⟩)+1 := by
  unfold sizeAt;rw [dif_pos hs]

theorem placed_size (h : Shape R k Λ.length m) (x : Λ.Point) :
    sizeAt Λ (h.place (x 0)) = Λ.spin x + 1 := by
  have he := used_size Λ (h.assigned (x 0)).1
  rw [Prod.mk.eta] at he
  rw [he,show Λ.site ⟨source Λ.length (h.place (x 0)).1 (h.place (x 0)).2,(h.assigned (x 0)).1.2⟩ = x from
    pos_injective Λ (h.assigned (x 0)).2]

abbrev Spare (R k m : ℕ) (j : Fin m) :=
  (x : Local R k) → Fin (d.factorial / sizeAt Λ (j,x))
abbrev Aux (R k m : ℕ) := (j : Fin m) → Spare Λ R k m j
abbrev Active (R k m : ℕ) := (z : Slot R k m) → Fin (sizeAt Λ z)

instance spare_ne (j : Fin m) : Nonempty (Spare Λ R k m j) :=
  ⟨fun l => ⟨0,Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (divides Λ (j,l)))
    (size_pos _ _)⟩⟩

def splitDigit {q : ℕ} (hq : q ∣ d.factorial) :
    Glyph d ≃ Fin (d.factorial / q) × Fin q :=
  (finCongr (Nat.div_mul_cancel hq).symm).trans finProdFinEquiv.symm

def separate (R k m : ℕ) : (Slot R k m → Glyph d) ≃ Active Λ R k m × Aux Λ R k m where
  toFun f := (fun z => (splitDigit (divides Λ z) (f z)).2,
    fun j x => (splitDigit (divides Λ (j,x)) (f (j,x))).1)
  invFun x z := (splitDigit (divides Λ z)).symm (x.2 z.1 z.2,x.1 z)
  left_inv f := by
    funext z;exact (splitDigit (divides Λ z)).symm_apply_apply _
  right_inv x := by
    apply Prod.ext
    · funext z;exact congrArg Prod.snd ((splitDigit (divides Λ z)).apply_symm_apply _)
    funext j l;exact congrArg Prod.fst ((splitDigit (divides Λ (j,l))).apply_symm_apply _)

def atSlot (f : Λ.Config) (z : Slot R k m) : Fin (sizeAt Λ z) :=
  if hs : used Λ.length z.1 z.2 then
    ⟨(f (Λ.site ⟨source Λ.length z.1 z.2,hs.2⟩)).val,by
      rw [sizeAt,dif_pos hs];exact Fin.isLt _⟩
  else ⟨0,size_pos _ _⟩

theorem at_used (f : Λ.Config) (z : Slot R k m) (hs : used Λ.length z.1 z.2) :
    (atSlot Λ f z).val = (f (Λ.site ⟨source Λ.length z.1 z.2,hs.2⟩)).val := by
  rw [atSlot,dif_pos hs]

def extract (h : Shape R k Λ.length m) (y : Active Λ R k m) : Λ.Config :=
  fun i => ⟨(y (h.place (i 0))).val,by rw [← placed_size Λ h i];exact Fin.isLt _⟩

def physical (h : Shape R k Λ.length m) : Active Λ R k m ≃ Λ.Config where
  toFun := extract Λ h
  invFun f := atSlot Λ f
  left_inv y := by
    funext z
    apply Fin.ext
    by_cases hs : used Λ.length z.1 z.2
    · rw [at_used _ _ _ hs]
      change (y (h.place ⟨source Λ.length z.1 z.2,hs.2⟩)).val = _
      rw [h.back hs,Prod.mk.eta]
    have ht : sizeAt Λ z = 1 := by rw [sizeAt,dif_neg hs]
    have hv := (y z).isLt
    have hw := (atSlot Λ (extract Λ h y) z).isLt
    change (atSlot Λ (extract Λ h y) z).val = _;omega
  right_inv f := by
    funext i
    apply Fin.ext
    have hv := h.assigned (i 0)
    exact (at_used _ _ _ hv.1).trans (congrArg (fun x => (f x).val) (pos_injective Λ hv.2))

def layout (h : Shape R k Λ.length m) : Padded d R k m ≃ Λ.Config × Aux Λ R k m :=
  ((digitMap _ _ _ _).trans (separate Λ _ _ _)).trans
    (prodCongr (physical Λ h) (Equiv.refl _))

theorem layout_digit (h : Shape R k Λ.length m) (f : Padded d R k m) (i : Λ.Point) :
    ((layout Λ h f).1 i).val =
    (digitMap d R k m f (h.place (i 0))).val % sizeAt Λ (h.place (i 0)) := rfl

theorem layout_aux (h : Shape R k Λ.length m) (f : Padded d R k m) (j : Fin m) (l : Local R k) :
    ((layout Λ h f).2 j l).val = (readAt (f j) l).val / sizeAt Λ (j,l) := rfl


end JointAreaLaws.Packing
