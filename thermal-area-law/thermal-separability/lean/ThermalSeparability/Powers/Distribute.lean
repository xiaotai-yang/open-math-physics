import ThermalSeparability.Powers.Junction

/-! Spreading the thermal power. The final logarithmic cost is at most
the initial cost plus half of the bound on the instantaneous derivative. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable [Nonempty A] {F G : Word A} {L I J : List (Cut A)} {Z : Op A}
  {a w K : ℝ} {U : Flow A}

theorem advance_all (h : Growing (L++(I++J))) (hx : X.PosDef)
    (hu : U.H.IsHermitian) (he : ∀ D ∈ I, entropyCondition U.H D)
    (hk : Budget (L++(I++J)) U.H K) (hK : 0 ≤ K) (hw : 0 < w) (hb : w ≤ 1/2) (ha : 0 ≤ a)
    (k : Represents (moved w L ++ waiting w (I++J)) (U.run X a) F Z) :
    ∃ G W, Represents (moved w (L++I) ++ waiting w J) (U.run X (a+I.length*w)) G W ∧
      total G (a+I.length*w) W ≤ total F a Z + 16*K*w^2*(I.length*w) := by
  induction I generalizing L a F Z with
  | nil => exact ⟨F,Z,by simpa using k,by simp⟩
  | cons D I ih =>
    obtain ⟨T,Y,v,g⟩ := advance (L:=L) (R:=I++J) h hx hu (he D List.mem_cons_self) hk hK hw hb ha k
    have eq : L ++ (D::I ++ J) = (L++[D]) ++ (I++J) := by simp
    rw [eq] at h hk
    obtain ⟨G,W,e,d⟩ := ih h (fun B hB => he B (List.mem_cons_of_mem _ hB)) hk (by positivity) v
    refine ⟨G,W,?_⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,
      show a+(I.length+1)*w = a+w+I.length*w by ring,
      show L++D::I = (L++[D])++I by simp]
    exact ⟨e,by linarith only [g,d]⟩

theorem distribute (h : Growing (I++J)) (hx : X.PosDef)
    (hu : U.H.IsHermitian) (he : ∀ D ∈ I, entropyCondition U.H D)
    (hk : Budget (I++J) U.H K) (hK : 0 ≤ K) (hw : 0 < w) (hb : w ≤ 1/2)
    (hl : I.length*w = 1/2)
    (k : Represents (waiting w (I++J)) (U.run X 0) F Z) :
    ∃ G W, Represents (moved w I ++ waiting w J) (U.run X (1/2)) G W ∧
      total G (1/2) W ≤ total F 0 Z + 8*K*w^2 := by
  obtain ⟨G,W,e,d⟩ := advance_all (L:=[]) h hx hu he hk hK hw hb (le_refl 0) k
  rw [hl,zero_add] at d e
  exact ⟨G,W,e,by linarith only [d]⟩

omit [Nonempty A] in
theorem rotations_zero (P : Site A) {ρ : State P.L} (hr : ρ.Faithful) (X : Op A) :
    (rotations P hr).run X 0 = X := by
  change push (P.inc (cp ρ (↑(0:ℝ):ℂ))) X = X
  rw [Complex.ofReal_zero,cp_full _ hr,map_one,push_one]

omit [Nonempty A] in
theorem rotations_half (P : Site A) {ρ : State P.L} (hr : ρ.Faithful) (X : Op A) :
    (rotations P hr).run X (1/2) = push (P.inc (ρ.eval sqrt)) X := by
  change push (P.inc (cp ρ (↑(1/2:ℝ):ℂ))) X = _
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,cp_half]

theorem spread (P : Site A) {ρ : State P.L} (hr : ρ.Faithful)
    (h : Growing (I++J)) (hx : X.PosDef)
    (he : ∀ D ∈ I, entropyCondition (P.inc (ρ.eval log)) D)
    (hk : Budget (I++J) (P.inc (ρ.eval log)) K) (hK : 0 ≤ K) (hw : 0 < w) (hb : w ≤ 1/2)
    (hl : I.length*w = 1/2)
    (k : Represents (waiting w (I++J)) X F Z) :
    ∃ G W, Represents (moved w I ++ waiting w J) (push (P.inc (ρ.eval sqrt)) X) G W ∧
      levy G (1/2) + log W.trace.re / 2 ≤ levy F 0 + log ‖Z‖ / 2 + 8*K*w^2 := by
  have hu : (rotations P hr).H.IsHermitian := by
    apply embed_hermitian
    rw [spectral_eval]
    exact hermFn_isHermitian _ _
  obtain ⟨G,W,e,d⟩ := distribute h hx hu he hk hK hw hb hl
    (Z := Z) (F := F) (by rw [rotations_zero];exact k)
  rw [rotations_half] at e
  rw [total,total,show (2:ℝ)*(1/2)=1 by norm_num,fee_one e.2.2.1,mul_zero,fee_zero] at d
  exact ⟨G,W,e,d⟩

end ThermalSeparability.Powers
