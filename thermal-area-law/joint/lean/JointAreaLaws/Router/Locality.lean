import JointAreaLaws.Router.Rewrite

/-! From local changes to the actual raw Hamiltonian terms, also on invalid tapes. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} {m n l : ℕ} {A : Cell R m n → Prop} {e : Joint R m n}
  {g : Cmd m} {z w : Raw R m n}
variable [DecidableEq R]

def overwrite (z : Raw R m n) (e : Joint R m n) (c : Clock.Control m) (p : Pair m) : Raw R m n :=
  (Function.update z.1 e c,put e p z.2)

theorem recorded (z : Raw R m n) (e : Joint R m n) :
    overwrite z e (z.1 e) (fetch e z.2) = z := by simp [overwrite]

theorem step_eq (z : Raw R m n) (e : Joint R m n) (g : Cmd m) :
    g.stepPerm e z = overwrite z e (g.rewrite (z.1 e)) (g.use e.2 (fetch e z.2)) := rfl

theorem Content.set (h : Content A z w) {c d : Clock.Control m} {p q : Pair m}
    (hs : ∀ i,A (upper e i) → c.1 i = d.1 i)
    (hl : A (down e,0) → c.2 = d.2)
    (hp : PairAt A e p q) : Content A (overwrite z e c p) (overwrite w e d q) := by
  unfold overwrite
  constructor
  · intro v i hv
    by_cases hk : incident e v
    · rcases hk with rfl|rfl
      · simp only [put_left,hp.first _ hv]
      simp only [put_right,hp.second _ hv]
    simp only [put_away hk,h.data _ _ hv]
  · intro f i hf
    by_cases hk : f = e
    · subst f; simp only [Function.update_self,hs _ hf]
    simp only [Function.update_of_ne hk,h.symbol f i hf]
  · intro f i hf
    by_cases hk : f = e
    · subst f;simp only [put,Function.update_self,hp.privateBit _ hf]
    simp only [put,Function.update_of_ne hk,h.work f i hf]
  intro f hf
  by_cases hk : f = e
  · subst f;simp only [Function.update_self,hl hf]
  simp only [Function.update_of_ne hk,h.lock f hf]

theorem Content.step (h : Content A z w) (hb : Both A e (span g)) :
    Content A (g.stepPerm e z) (g.stepPerm e w) := by
  have hh : PairAt A e (fetch e z.2) (fetch e w.2) :=
    ⟨h.data _,h.data _,h.work _⟩
  rw [step_eq,step_eq]
  refine h.set ?_ ?_ (hh.gate_local hb)
  · intro i hi
    simp only [Cmd.rewrite,h.symbol _ _ hi]
  intro hi;simp only [Cmd.rewrite,h.lock _ hi]

theorem step_away (z : Raw R m n) (hb : Neither A e (span g)) :
    Content A (g.stepPerm e z) z := by
  have hh : Content A z z := same_iff.mp fun _ _ => rfl
  have hv := hh.set (c := g.rewrite (z.1 e)) (d := z.1 e)
    (fun j hj => g.unchanged _ (hb.track _ hj)) (fun hj => g.keep_lock _ (hb.arm hj))
    (gate_outside (fetch e z.2) hb)
  rw [recorded] at hv
  exact hv

namespace Floor
variable [Fintype R] (P : Floor R m n l)

def sites (e : Joint R m n) (b : Bridge m) : P.grid.Region :=
  {P.cell (front e b),P.cell (back e b)}

theorem both (e : Joint R m n) (b : Bridge m) : Both (P.observes (P.sites e b)) e b :=
  ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩

theorem neither (e : Joint R m n) (b : Bridge m) : Neither (P.observes (P.sites e b)ᶜ) e b :=
  ⟨fun h => mem_compl.mp h (P.both _ _).1,fun h => mem_compl.mp h (P.both _ _).2⟩

abbrev extend (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) :=
  leftOp (Raw R m n) (Bank R m l)

theorem filter_here (A : P.grid.Region) (f : Raw R m n → Prop)
    (hf : ∀ z w, Content (P.observes A) z w → (f z ↔ f w)) :
    Acts P.pack A (extend R m n l (filterOp f)) := by
  rw [extend,filterOp,left_diag]
  apply diag_acts
  intro x y h
  exact congrArg (fun a => Clock.indicator a ()) (show (fun _ : Unit => f x.1) = (fun _ => f y.1)
    from funext fun _ => propext (hf _ _ ((P.agree A x y).mp h).1))

theorem step_here (e : Joint R m n) (g : Cmd m) :
    Acts P.pack (P.sites e (span g)) (extend R m n l (shift (g.stepPerm e))) := by
  change Acts _ _ (leftOp _ _ (Plane.mono (g.stepPerm e) (fun _ => 1)))
  rw [left_mono]
  apply mono_acts
  · intro x y h
    rw [P.agree] at h
    exact ⟨rfl,(P.agree _ _ _).mpr ⟨h.1.step (P.both _ _),h.2⟩⟩
  intro x
  exact (P.agree _ _ _).mpr ⟨step_away _ (P.neither _ _),fun _ _ _ => rfl⟩

theorem item_here {q : ℝ} (hq : |q| ≤ 1) (e : Joint R m n) (i : Item m) :
    Acts P.pack (P.sites e (bridge i)) (extend R m n l (hardTerm e q hq i)) := by
  cases i with
  | inl p =>
    exact P.filter_here _ _ (fun _ _ h => trigger_iff h p (P.both _ _))
  | inr g =>
    have hg := P.filter_here (P.sites e (span g)) (g.tests e)
      (fun _ _ h => tests_iff h (P.both _ _))
    have he : Acts P.pack (P.sites e (span g)) (extend R m n l (g.instruction q hq e).matrix) := by
      rw [Step.matrix,map_mul,map_sub,map_smul,map_smul,map_one]
      exact hg.mul (((Acts.one _ _).smul _).sub ((P.step_here _ _).smul _))
    rw [hardTerm,Step.term,map_mul,embed_star]
    exact he.star.mul he

end Floor

end JointAreaLaws.Router
