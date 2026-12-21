import JointAreaLaws.Router.Bits

/-! Split the physical memory at the top of the buffer row. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {R : Type} {m n : ℕ}

def inside (p : Pin R m n) := interior (room p).1.2
instance (p : Pin R m n) : Decidable (inside p) := by unfold inside;infer_instance
abbrev Inner (R : Type) (m n : ℕ) := {p : Pin R m n // inside p} → Bool
abbrev Outer (R : Type) (m n : ℕ) := {p : Pin R m n // ¬ inside p} → Bool

def halves (R : Type) (m n : ℕ) : Raw R m n ≃ Inner R m n × Outer R m n where
  toFun z := (fun i => writeBits z i.val,fun i => writeBits z i.val)
  invFun u := (bits R m n).symm fun p => if h : inside p then u.1 ⟨p,h⟩ else u.2 ⟨p,h⟩
  left_inv z := by
    apply (bits R m n).injective
    rw [apply_symm_apply]; funext p;split <;> rfl
  right_inv u := by
    let v (p : Pin R m n) := if h : inside p then u.1 ⟨p,h⟩ else u.2 ⟨p,h⟩
    have he : writeBits ((bits R m n).symm v) = v := (bits R m n).apply_symm_apply _
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · exact (congrFun he p.val).trans (dif_pos p.property)
    exact (congrFun he p.val).trans (dif_neg p.property)

theorem inner_eq {z w : Raw R m n} :
    (halves R m n z).1 = (halves R m n w).1 ↔ Same (fun c => interior c.1.2) z w :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.property⟩

theorem outer_eq {z w : Raw R m n} :
    (halves R m n z).2 = (halves R m n w).2 ↔ Same (fun c => ¬interior c.1.2) z w :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.property⟩

theorem visible {z w : Raw R m n} (h : (halves R m n z).1 = (halves R m n w).1) :
    Sees z w := by
  have he := same_iff.mp (inner_eq.mp h)
  exact ⟨fun v hv => funext fun j => he.data v j hv,fun e hv => funext fun j => he.symbol e j hv,
    fun e hv => funext fun j => he.work e j hv,fun e hv => he.lock e hv⟩

theorem auxiliary {z w : Raw R m n} (h : (Device.separate R m n z).2 = (Device.separate R m n w).2) :
    (halves R m n z).2 = (halves R m n w).2 := by
  have ht (e) : (z.1 e,z.2.2 e) = (w.1 e,w.2.2 e) := congrFun (congrArg Prod.snd h) e
  apply outer_eq.mpr
  apply same_iff.mpr
  refine ⟨?_,fun e j _ => congrFun (congrArg Prod.fst (Prod.mk.inj (ht e)).1) j,
    fun e j _ => congrFun (Prod.mk.inj (ht e)).2 j,fun e _ => congrArg Prod.snd (Prod.mk.inj (ht e)).1⟩
  rintro ⟨r,i|u⟩ j hi
  · exact False.elim (hi True.intro)
  exact congrFun (congrFun (congrArg Prod.fst h) (r,u)) j

def cut (R : Type) (m n : ℕ) : Cut R m n (Inner R m n) (Outer R m n) where
  place := (halves R m n).symm
  visible a b c := visible (by simp)
  auxiliary _ _ := auxiliary

end JointAreaLaws.Router
