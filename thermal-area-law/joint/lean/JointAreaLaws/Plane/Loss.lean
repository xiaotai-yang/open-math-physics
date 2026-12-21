import JointAreaLaws.Plane.Mixing

/-! A loss in relative entropy under partial trace detected by an
observable which is orthogonal to the smaller algebra. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs CkgGap Real Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def keep (J : Type) [DecidableEq J] (X : Op I) := X ⊗ₖ (1 : Op J)

theorem pair_mean (ρ : State I) (X : Op I) : dotR X ρ.mat = (ρ.mean Xᴴ).re := by
  rw [dotR,trace_mul_comm];rfl

theorem wr_mean (ρ : State I) (X : Op I) :
    weightR ρ.mat X = (ρ.mean (Xᴴ*X)).re := by
  rw [weightR,dotR,← Matrix.mul_assoc,trace_mul_comm]; rfl

theorem wl_mean (ρ : State I) (X : Op I) :
    weightL ρ.mat X = (ρ.mean (X*Xᴴ)).re := by
  rw [weightL,dotR,trace_mul_comm,Matrix.mul_assoc];rfl

theorem keep_gain (ρ σ : State (I × J)) (s : ℝ) (X : Op I) :
    gain ρ.mat σ.mat s (keep J X) = gain (left ρ).mat (left σ).mat s X := by
  simp only [gain,normAt,keep,dotR_sub',pair_mean,wr_mean,wl_mean,left_mean,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]

variable [Nonempty J] {ρ σ : State (I × J)} (hp : ρ.Faithful) (hq : σ.Faithful)

theorem faithful_left (h : ρ.Faithful) : (left ρ).Faithful :=
  fun i => (posDef_matPtrace2 (pd_state h)).eigenvalues_pos i

omit [Nonempty J] in
theorem faithful_right [Nonempty I] (h : ρ.Faithful) : (right ρ).Faithful :=
  fun i => (posDef_matPtrace1 (pd_state h)).eigenvalues_pos i

include hp hq

theorem divergence_dpi {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    divergenceAt (left ρ) (left σ) s ≤ divergenceAt ρ σ s := by
  rw [← gain_opt _ _ _ (faithful_left hp) (faithful_left hq) hs,← keep_gain]
  exact gain_le _ _ _ hp hq hs _

theorem entropy_dpi : (left ρ).entropy (left σ) ≤ ρ.entropy σ := by
  have h := entropy_window hp hq (faithful_left hp) (faithful_left hq)
    (a := 0) (b := 1) (c := 0) le_rfl le_rfl zero_le_one (fun _ => divergence_dpi hp hq)
    (fun x hx => mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr (divergence_dpi hp hq hx)))
  simpa using h

def hidden (Q S : Op (I × J)) := ∀ X : Op I, dotR (keep J X) (S*Q + Q*S) = 0

theorem gain_loss {D S : Op (I × J)} (h : Segment σ.mat D) {d a : ℝ}
    (he : ρ.mat = σ.mat + (a:ℂ) • D)
    (hd : 0 < d) (hd' : d ≤ 1) (ha : a = d^2/1024)
    (hw : d ≤ dotR S D) (hn : neutral σ.mat S ≤ 1) (ho : hidden σ.mat S) :
    a^3*d^2/8 ≤ ρ.entropy σ - (left ρ).entropy (left σ) := by
  have ha₀ : 0 ≤ a := by rw [ha];positivity
  have ha₁ : a ≤ 1/4 := by nlinarith
  let L : ℝ := 1/2
  let R : ℝ := 1/2 + a
  have hL : 0 ≤ L := by norm_num [L]
  have hR : R ≤ 1 := by unfold R;linarith
  have hLR : L ≤ R := by unfold L R;linarith
  have ht := faithful_left hp
  have hu := faithful_left hq
  refine le_trans (le_of_eq (by unfold L R;ring : a^3*d^2/8 = a^2*d^2/8 * (R-L)))
    (entropy_window hp hq ht hu hL hR hLR (fun _ => divergence_dpi hp hq) ?_)
  intro s hs
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hL.trans hs.1,hs.2.trans hR⟩
  let X := optimizer (left ρ) (left σ) s
  have hx : gain ρ.mat σ.mat s (keep J X) = divergenceAt (left ρ) (left σ) s :=
    (keep_gain _ _ _ _).trans (gain_opt _ _ _ ht hu hs')
  have hz : 0 ≤ gain ρ.mat σ.mat s (keep J X) := by
    rw [hx]
    apply le_trans _ (gain_le _ _ _ ht hu hs' 0)
    simp [gain,normAt,weightL,weightR]
  have hi := (h.improve he hd hd' ha hs (keep J X) S hz hw hn (ho _)).trans
    (gain_le _ _ _ hp hq hs' _)
  rw [hx] at hi
  have hb : 1/4 ≤ 1-s := by have := hs.2; unfold R at this;linarith
  have he' : a^2*d^2/2 ≤ divergenceAt ρ σ s - divergenceAt (left ρ) (left σ) s := by linarith
  exact le_trans (le_of_eq (by ring : a^2*d^2/8 = 1/4*(a^2*d^2/2)))
    (mul_le_mul hb he' (by positivity) (by linarith))

end JointAreaLaws.Plane
