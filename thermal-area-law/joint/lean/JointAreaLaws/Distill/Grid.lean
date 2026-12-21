import JointAreaLaws.Distill.ArrayCut

/-! Form a rectangular lattice with any prescribed transverse side
lengths. Each row carries the same chain and there are no transverse
interactions. All crossing edges are counted in the physical grid. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

namespace Grid
variable {D d : ℕ} (Λ : Box 1 d) (w : Fin D → ℕ)

def sides (i : Fin (D+1)) : ℕ := Fin.cases (Λ.side 0) w i

def locate : Site (sides Λ w) ≃ Site w × Λ.Point :=
  (Fin.consEquiv (fun i => Fin (sides Λ w i + 1))).symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr (piUnique (fun i => Fin (Λ.side i+1))).symm))

def grid : Box (D+1) d where
  side := sides Λ w
  spin z := Λ.spin (locate Λ w z).2
  bound _ := Λ.bound _

def currySites :
    ((p : Site w × Λ.Point) → Fin (Λ.spin p.2+1)) ≃ (Site w → Λ.Config) where
  toFun v i x := v (i,x)
  invFun u p := u p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

def decode : (grid Λ w).Config ≃ (Site w → Λ.Config) :=
  (piCongrLeft (fun p : Site w × Λ.Point => Fin (Λ.spin p.2+1)) (locate Λ w)).trans
    (currySites Λ w)

theorem decode_here (v : (grid Λ w).Config) (z) :
    decode Λ w v (locate Λ w z).1 (locate Λ w z).2 = v z :=
  piCongrLeft_apply_apply (fun p : Site w × Λ.Point => Fin (Λ.spin p.2+1)) (locate Λ w) v z

def rows : Tiling Λ (grid Λ w) (Site w) where
  addr := locate Λ w
  view := decode Λ w
  cell x y i s := by
    constructor
    · intro h z he
      rw [← decode_here Λ w x z,← decode_here Λ w y z]
      have ht (a : Site w × Λ.Point) (ha : a=(i,s)) :
          decode Λ w x a.1 a.2 = decode Λ w y a.1 a.2 := by subst a;exact h
      exact ht _ he
    intro h
    obtain ⟨z,hz⟩ := (locate Λ w).surjective (i,s)
    have he := h z hz
    rw [← decode_here Λ w x z,← decode_here Λ w y z] at he
    have ht (a : Site w × Λ.Point) (ha : locate Λ w z = a) :
        decode Λ w x a.1 a.2 = decode Λ w y a.1 a.2 := by subst a; exact he
    exact ht _ hz

theorem lengthwise (x : (grid Λ w).Point) :
    ((locate Λ w x).2 0).val = (x 0).val := by
  change (((piUnique (fun i => Fin (Λ.side i+1))).symm (x 0)) 0).val = _
  have he := (piUnique (fun i => Fin (Λ.side i+1))).apply_symm_apply (x 0)
  exact congrArg Fin.val he

theorem transverse (x : (grid Λ w).Point) (i : Fin D) :
    ((locate Λ w x).1 i).val = (x i.succ).val := rfl

theorem metric (x y : (grid Λ w).Point) :
    (grid Λ w).distance x y = Λ.distance (locate Λ w x).2 (locate Λ w y).2 +
    ∑ i : Fin D,Nat.dist ((locate Λ w x).1 i).val ((locate Λ w y).1 i).val := by
  rw [Box.distance,Box.distance,Fin.sum_univ_succ,Fin.sum_univ_one,lengthwise,lengthwise]
  simp only [transverse]

theorem range (R : ℕ) : (rows Λ w).Range R R := by
  intro x y hx h
  rw [metric]
  change (locate Λ w x).1 = (locate Λ w y).1 at hx
  simp only [hx,Nat.dist_self,sum_const_zero,add_zero];exact h

end Grid
end JointAreaLaws.Distill
