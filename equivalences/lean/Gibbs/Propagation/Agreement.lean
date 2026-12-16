import Gibbs.Propagation.Window
import Gibbs.CKG.Speed

/-!
# Agreement of a window with a changed exterior

We compare two actual seed generators on different spaces. The embedding
first restores the missing physical sites and then adds the bath.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d R r n : ℕ} {Λ Q U Z I : Region d} {D : Interaction d}
  {S T : Sample d} {J : ℝ}

lemma Agrees.through_cut {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : Q ⊆ Λ) (i : Z ⊆ Q) (v : Z ⊆ U) (j : U ⊆ Λ)
    {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Op κ}
    (a : Agrees j (total Λ D) f E)
    (b : Agrees (i.trans u) (total Λ D) (StarAlgHom.id ℂ _) (localOp u (total Q D))) :
    Agrees i (total Q D) (f.comp (localOp u)) E := by
  intro A
  have h := a.restrict v A
  have t := b A
  rw [id_embed, id_embed] at t
  have z := h.sub_left (t.map f)
  rw [map_sub, sub_sub_sub_cancel_right] at z
  rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, localOp_trans]
  exact z

namespace Window

variable (w : Window S T I r)
include w

lemma range (h : RangeOn S.sites S.D R) : RangeOn T.sites T.D R := by
  rw [w.same]; exact h.restrict w.inside

lemma incident (h : Incident S.sites S.D J) : Incident T.sites T.D J := by
  rw [w.same]; exact h.restrict w.inside

def into (E : Exterior S.sites (hood S.sites I r)) :
    Op T.Space →⋆ₐ[ℂ] Op (S.Space × Bath E.m) :=
  (leftOp S.Space (Bath E.m)).comp (localOp w.inside)

def functional (E : Exterior S.sites (hood S.sites I r)) : Op T.Space →L[ℂ] ℂ :=
  (E.energy S.energy).gibbs.meanMap.comp (embedding (w.into E))

lemma functional_apply (E : Exterior S.sites (hood S.sites I r)) (A : Op T.Space) :
    w.functional E A = E.value S.energy (localOp w.inside A) := rfl

lemma functional_bound (E : Exterior S.sites (hood S.sites I r)) (A : Op T.Space) :
    ‖w.functional E A‖ ≤ ‖A‖ :=
  (E.value_norm S.energy _).trans (localOp_norm _ _)

omit w in
lemma covers_ball (h : I.Nonempty) (x : T.sites) (p : radius h x.val + n ≤ r) :
    hood S.sites {x.val} n ⊆ hood S.sites I r := by
  intro y hy
  obtain ⟨k,b,hb,t⟩ := mem_hood.mp hy
  rw [mem_singleton.mp hb] at t
  exact (radius_iff h k).mp ((radius_triangle h t).trans p)

lemma agrees (E : Exterior S.sites (hood S.sites I r)) (hr : RangeOn S.sites S.D R)
    (h : I.Nonempty) (x : T.sites) (s : ℕ) (p : radius h x.val + (s+2*R) ≤ r) :
    Agrees (hood_sub : hood T.sites {x.val} (s+R) ⊆ T.sites)
      (total T.sites T.D) (w.into E) (E.energy S.energy).mat := by
  have l : hood S.sites {x.val} (s+R+R) ⊆ hood S.sites I r :=
    covers_ball (S := S) (T := T) h x (by omega)
  have i : hood T.sites {x.val} (s+R) ⊆ hood S.sites {x.val} (s+R) := by
    intro y hy
    obtain ⟨k,q⟩ := mem_hood.mp hy
    exact mem_hood.mpr ⟨w.inside k,q⟩
  have e : Agrees (hood_sub : hood S.sites I r ⊆ S.sites) (total S.sites S.D)
      (leftOp S.Space (Bath E.m)) (E.energy S.energy).mat := by
    intro A
    rw [Exterior.energy_mat, S.energy_mat]
    change Commute (leftOp S.Space (Bath E.m) (total S.sites S.D) + E.V -
      leftOp S.Space (Bath E.m) (total S.sites S.D)) _
    rw [add_sub_cancel_left]
    exact E.off _ A
  have z := agrees_cut (s := s+R) hr w.inside (l.trans w.cover)
  have v := i.trans ((hood_mono (Nat.le_add_right _ R)).trans l)
  rw [w.same]
  exact Agrees.through_cut w.inside hood_sub v hood_sub e (z.restrict i)

lemma near_seed (k : Kinetics d R J) (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (h : I.Nonempty) (E : Exterior S.sites (hood S.sites I r))
    (x : T.sites) (a : Axis) (p : radius h x.val + n ≤ r) (A : Op T.Space) :
    ‖w.functional E (T.atSeed x a A)‖ ≤ k.C * exp (-(4*k.a)*n) * ‖A‖ := by
  let f := w.into E
  let D := E.energy S.energy
  let P := onsite T.sites (x,a)
  have q := k.seeds (f := f) (E := D) x a n T.herm (w.range hr) (w.incident hj)
    T.energy_mat (fun s e => w.agrees E hr h x s (by omega)) A
  have z : D.gibbs.mean (CKG.single D (f P) (f A)) = 0 :=
    CKG.single_stationary D (embed_hermitian f (onsite_hermitian _ _)) _
  have y := D.gibbs.mean_bound (f (T.atSeed x a A) - CKG.single D (f P) (f A))
  rw [State.mean_diff, z, sub_zero] at y
  exact y.trans q

end Window
end Gibbs
