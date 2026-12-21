import JointAreaLaws.Layers.Family
import JointAreaLaws.Ray.Track

/-! Certifying a common Hamiltonian. Take independent copies of the short-range constructions, then add one long lead. At most three active systems can occupy a site. -/
noncomputable section
namespace JointAreaLaws.Layers
open Real Finset Gibbs Matrix CkgGap Equiv Plane Cells Overlap
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {w : ℕ} {b c : ℝ}

variable {d s m n : ℕ}

def witness (Q : System w b) (hd : ∀ z,Q.size z ≤ d) : Box 2 d :=
  ⟨Plan.squareSide w,Q.plane.spin,hd⟩

def certify (Q : System w b) (hd : ∀ z,Q.size z ≤ d) (hc : ∀ z,Q.load z ≤ c) :
    (witness Q hd).Local 1 c :=
  ⟨Q.H.E,Q.H.term,Q.H.total,Q.H.hermitian,Q.H.support,Q.H.range,hc⟩

theorem deliver (Q : System w b) (hd : ∀ z,Q.size z ≤ d) (hc : ∀ z,Q.load z ≤ c)
    (hw : s+n+1 ≤ w) {l u a C p : ℝ} (hl : l*√c ≤ (↑(2*(s+1):ℕ):ℝ))
    (hu : (↑(2*(s+1):ℕ):ℝ) ≤ u*√c)
    (h : ∀ r,1 ≤ r → r ≤ n → planeRate c a C p (2*(s+1)) r ≤ Q.info s r) :
    SimultaneousPlane d c a C p l u n := by
  let L := witness Q hd
  have hx : s < L.side 0 := by change s < w;omega
  have hy : s < L.side 1 := by change s < w;omega
  have he := Box.corner_boundary hx hy
  refine ⟨L,certify Q hd hc,L.corner s,Box.corner_square hx hy,he.symm ▸ hl,he.symm ▸ hu,?_⟩
  intro r hr hs
  refine ⟨exterior L (L.corner s) r,exterior_mem _ _,corner_gap L hx.le (show s+r ≤ w by omega),?_⟩
  rw [he];exact h r hr hs

def floor (b : ℝ) (r : ℕ) := Plane.constant*exp (-(30*π)*r/b)/(2*b^2)^6
theorem long (hb : 1 ≤ b) (hw : s+(4*n+1)+1 ≤ w) :
    ∃ P : System w b,(∀ z,P.size z ≤ 2) ∧
      ∀ r : ℕ,1 ≤ r → r ≤ n → floor b r ≤ P.info s r := by
  obtain ⟨H,hH⟩ := Ray.uniform hw hb
  let L := (Ray.place hw).box
  let P : System w b := ⟨⟨2,L.spin,L.bound⟩,H⟩
  exact ⟨P,P.size_le,fun r hr hn => hH r hr (by omega)⟩

theorem combine {I : Type} [Fintype I] [DecidableEq I]
    (P : I → System w b) (Z : Pixel w → Finset I)
    (hb : 1 ≤ b) (h₁ : 1 ≤ d) (hw : s+(4*n+1)+1 ≤ w)
    (hd : ∀ i z,(P i).size z ≤ d)
    (hs : ∀ i z,i ∉ Z z → (P i).size z = 1) (hz : ∀ z,(Z z).card ≤ 2) :
    ∃ c,∃ Q : System w c,(∀ z,Q.size z ≤ d^2*2) ∧ (∀ z,Q.load z ≤ 3*b) ∧
      (∀ i s r,1 ≤ r → (P i).info s r ≤ Q.info s r) ∧
      (∀ r : ℕ,1 ≤ r → r ≤ n → floor b r ≤ Q.info s r) := by
  obtain ⟨c,Q,hq,hc,h⟩ := assemble P Z (zero_le_one.trans hb) h₁ hd hs hz
  obtain ⟨V,hv,hV⟩ := long hb hw
  refine ⟨_,Q.stack V,fun z => ?_,fun z => ?_,fun i s r hr => ?_,fun r hr hn => ?_⟩
  · rw [System.stack_size];exact Nat.mul_le_mul (hq _) (hv _)
  · exact (Q.stack_load V _).trans ((add_le_add (hc _) (V.load_le _)).trans_eq (by ring))
  · rw [System.stack_info];exact (h i s r hr).trans (le_add_of_nonneg_right (V.info_nn _ hr))
  rw [System.stack_info];exact (hV r hr hn).trans (le_add_of_nonneg_left (Q.info_nn _ hr))


end JointAreaLaws.Layers
