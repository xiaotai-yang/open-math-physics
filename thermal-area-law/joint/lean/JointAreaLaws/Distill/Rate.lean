import JointAreaLaws.Distill.Mixture

/-!
Operational definition of distillable entanglement with two-way
classical communication. A protocol must output a fixed number of Bell
pairs, with error measured by one minus the overlap with the ideal pure
state. All branches and all inputs are accounted for. Rates use nats.
-/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs
open scoped ENNReal
variable {A B X L : Type} [Fintype A] [Fintype B] [Fintype X]
  [Fintype L] [DecidableEq L]

theorem bundle_mass (v : L → Vec A B) :
    mass (bundle v) = ∏ i,mass (v i) := by
  rw [mass,← (zip L A B).sum_comp (fun x => ‖bundle v x‖^2)]
  simp only [mass,bundle,norm_prod,← prod_pow]
  exact (Fintype.prod_sum (κ := fun _ => A × B) (fun i x => ‖v i x‖^2)).symm

def copies (L : Type) [Fintype L] [DecidableEq L] (M : Mix A B X) :
    Mix (L → A) (L → B) (L → X) where
  p := iid M.p
  pos := iid_nn M.pos
  total := iid_sum M.total
  ket x := bundle (M.ket ∘ x)
  norm _ := by simp only [bundle_mass,Function.comp_apply,M.norm,prod_const_one]

def tensor (L : Type) [Fintype L] (ρ : Op (A × B)) : Op ((L → A) × (L → B)) :=
  Matrix.of fun z w => ∏ i,ρ (z.1 i,z.2 i) (w.1 i,w.2 i)

theorem copies_mat (M : Mix A B X) :
    (copies L M).mat = tensor L M.mat := by
  ext z w
  simp only [Mix.mat,Matrix.of_apply,copies,tensor,moment,iid,bundle,
    Function.comp_apply,Complex.ofReal_prod,star_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => X) (fun i x =>
    (M.p x:ℂ)*M.ket x (z.1 i,z.2 i)*star (M.ket x (w.1 i,w.2 i)))).symm

def risk (M : Mix A B X) (f : Vec A B → ℝ) := ∑ i,M.p i * f (M.ket i)

theorem risk_eq {Y O : Type} [Fintype Y] [Fintype O] [DecidableEq O]
    {f : Vec A B → ℝ} (hf : LOCC O f) {M : Mix A B X} {P : Mix A B Y}
    (h : M.mat = P.mat) : risk M f = risk P f :=
  hf.average (fun a b => congrArg (fun T : Op (A × B) => T a b) h)

/-- At block length n one finite protocol must work for the tensor
power of ρ. No information about its ensemble decomposition is needed. -/
def Distills (ρ : Op (A × B)) (n k : ℕ) (ε : ℝ) : Prop :=
  ∃ f : Vec (Fin n → A) (Fin n → B) → ℝ,LOCC (Str (Fin k)) f ∧
    ∀ {Y : Type} [Fintype Y] (M : Mix (Fin n → A) (Fin n → B) Y),
      M.mat = tensor (Fin n) ρ → risk M f ≤ ε

theorem distills_of_run (M : Mix A B X) {n k : ℕ} {ε : ℝ}
    {f : Vec (Fin n → A) (Fin n → B) → ℝ} (hf : LOCC (Str (Fin k)) f)
    (h : risk (copies (Fin n) M) f ≤ ε) : Distills M.mat n k ε := by
  refine ⟨f,hf,?_⟩
  intro Y _ P hp
  exact (risk_eq hf (hp.trans (copies_mat M).symm)).trans_le h

/-- A rate achieved for all sufficiently large block lengths, with
arbitrarily small infidelity. Taking the supremum permits the usual
arbitrarily small slack in the number of output pairs. -/
def Achieves (ρ : Op (A × B)) (r : ℝ) : Prop :=
  ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    ∃ k : ℕ,n*r ≤ k*log 2 ∧ Distills ρ n k ε

theorem Achieves.weaken {ρ : Op (A × B)} {r s : ℝ} (h : Achieves ρ r) (hs : s ≤ r) :
    Achieves ρ s := by
  intro ε hε
  obtain ⟨N,hn⟩ := h ε hε
  refine ⟨N,fun n hN => ?_⟩
  obtain ⟨k,hk,hd⟩ := hn n hN
  exact ⟨k,(mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans hk,hd⟩

variable [DecidableEq A] [DecidableEq B]

/-- Two-way distillable entanglement in nats per copy. -/
def ED (ρ : State (A × B)) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : Achieves ρ.mat r, ENNReal.ofReal r

theorem le_ED {ρ : State (A × B)} {r : ℝ} (h : Achieves ρ.mat r) : ENNReal.ofReal r ≤ ED ρ :=
  le_iSup_of_le r (le_iSup_of_le h le_rfl)

theorem ED_congr {ρ σ : State (A × B)} (h : ρ.mat=σ.mat) : ED ρ = ED σ := by
  unfold ED;rw [h]

end JointAreaLaws.Distill
