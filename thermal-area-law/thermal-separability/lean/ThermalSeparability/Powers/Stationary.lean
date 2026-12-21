import ThermalSeparability.Powers.Local

/-!
A minimizing factor is a scalar multiple of a power of the corresponding
marginal. A zero weight forces the identity. The proof runs from the
largest support inward, removing one conjugation at a time.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {ρ : State A} {F G L : Word A} {S : Plan A} {t : ℝ} {Z : Op A}

def Matches (ρ : State A) (t : ℝ) (f : Factor A) :=
  f.good ∧ ((f.tag.u t = 0 ∧ f.C = 1) ∨
    (0 < f.tag.u t ∧ density (f.tag.u t) f.C = (f.tag.D.red ρ).mat))

def Fitted (ρ : State A) (t : ℝ) (F : Word A) := ∀ f ∈ F, Matches ρ t f

theorem Matches.comm {f : Factor A} (h : Matches ρ t f) :
    f.C * (f.tag.D.red ρ).mat = (f.tag.D.red ρ).mat * f.C := by
  rcases h.2 with ⟨_,e⟩|⟨_,e⟩
  · rw [e,one_mul,mul_one]
  rw [←e,density_commutes h.1]

theorem Fitted.good (h : Fitted ρ t F) : Good F := fun f hf => (h f hf).1

theorem Fitted.drop (h : Fitted ρ t F) (k : Nested (shape F))
    (m : ∀ s ∈ shape F, s.D.Contains X) :
    ρ.mean ((product F)⁻¹ * X * product F) = ρ.mean X := by
  induction F generalizing X with
  | nil => simp
  | cons f F ih =>
    have hf := h f List.mem_cons_self
    have hg : Fitted ρ t F := fun g h' => h g (List.mem_cons_of_mem _ h')
    rw [shape_cons] at m
    rw [Nested,shape_cons,List.pairwise_cons] at k
    have hk : ∀ s ∈ shape F, s.D.Contains (f.op⁻¹ * X * f.op) := by
      intro s hs
      have hc := f.supported.mono (k.1 s hs)
      exact ((hc.inv (f.unit hf.1)).mul (m _ (List.mem_cons_of_mem _ hs))).mul hc
    rw [product_cons,Matrix.mul_inv_rev,Matrix.mul_assoc _ _ X,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (f.op⁻¹*X) f.op,ih hg k.2 hk]
    exact Site.expectation (m _ List.mem_cons_self) hf.1.isUnit hf.comm

theorem Fitted.stable {P : Site A} (h : Fitted ρ t F) (k : Nested (shape F))
    (m : ∀ s ∈ shape F, P.Before s.D) : stable P (product F) ρ := by
  intro D
  rw [h.drop k (fun s hs => m s hs D),P.mean]

theorem soft_power [Nonempty A] (h : X.PosDef) (ht : 0 < t) :
    X = (exp (fee t X) : ℂ) • cp (soft h t) t := by
  have e : heat (frame h t) t = X := by
    rw [heat,frame_eq,smul_smul,Complex.ofReal_neg,neg_mul_neg,Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_smul]
    simpa only [pw,Complex.ofReal_one,one_smul] using pw_one h
  rw [soft,fee,if_pos ht,mass_eq h,Complex.ofReal_exp,Complex.ofReal_mul,
    mul_comm (t:ℂ),←heat_normalize,e]

theorem Matches.power {f : Factor A} (h : Matches ρ t f) (hp : ρ.Faithful) :
    f.C = (exp (f.amount t) : ℂ) • cp (f.tag.D.red ρ) (f.tag.u t) := by
  rcases h.2 with ⟨e,k⟩|⟨e,k⟩
  · simp only [Factor.amount,e,k,Complex.ofReal_zero,cp_full _ (f.tag.D.faithful hp),
      fee_zero,norm_one,log_one,exp_zero,Complex.ofReal_one,one_smul]
  have he := soft_power h.1 e
  have eq := (soft_mat h.1 _).trans k
  rw [cp_real _ _ e,(soft h.1 _).eval_congr _ eq,← cp_real _ _ e] at he
  exact he

theorem Best.suffix [Nonempty A] (h : Best S X t (L++G) Z)
    (hn : Nonneg S t) (hk : Nested S) (ht : 0 < t) (hz : Z.PosDef) :
    Fitted (soft hz (2*t)) t G := by
  induction G generalizing L with
  | nil => simp [Fitted]
  | cons f G ih =>
    have tail := ih (L:=L++[f]) (by simpa only [List.append_assoc,List.singleton_append] using h)
    have hg := h.1.2.1
    have hv := h.2.1
    rw [good_append,good_cons] at hg
    rw [normal_append,normal_cons] at hv
    have ht' : Nonneg (f.tag::shape G) t := by
      rw [←h.1.1,shape_append,shape_cons] at hn
      exact fun s h' => hn s (List.mem_append.mpr (Or.inr h'))
    rw [←h.1.1,shape_append,shape_cons,Nested,List.pairwise_append,List.pairwise_cons] at hk
    have hs := tail.stable hk.2.1.2 hk.2.1.1
    intro g e
    rcases List.mem_cons.mp e with rfl|e
    · refine ⟨hg.2.1,?_⟩
      rcases (ht' _ List.mem_cons_self).eq_or_lt with hu|hu
      · have g' := h.local
        rw [←hu] at g'
        exact Or.inl ⟨hu.symm,g'.zero hg.2.1 hv.2.1.2 hg.2.2.unit hz ht hs⟩
      exact Or.inr ⟨hu,h.local.positive hg.2.1 hg.2.2.unit hz ht hu hs⟩
    exact tail g e

theorem Best.fitted [Nonempty A] (h : Best S X t F Z)
    (hn : Nonneg S t) (hk : Nested S) (ht : 0 < t) :
    Fitted (soft h.1.2.2.1 (2*t)) t F :=
  Best.suffix (L := []) (G := F) h hn hk ht _

end ThermalSeparability.Powers
