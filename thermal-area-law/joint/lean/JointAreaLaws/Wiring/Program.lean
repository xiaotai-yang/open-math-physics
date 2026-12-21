import JointAreaLaws.Wiring.Catalog
import JointAreaLaws.Wiring.Cell

/-! Turning a computable list of addresses into a uniformly presented interior. The coefficients are exact Gaussian rationals, with a numerical bound independent of working precision. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {a : ∀ i,Place (f i)} {l : ∀ i,Packing.Local R (width (f i))}
variable {p : ℕ} {L : I → List ℕ} {u : I → Pairing d p}
    {G : Shadow.Gauge I} {e : Code.Order (Letter d R)}
    {b : ∀ i,Fin (width (f i)+2)} {w : Fin 3}

variable {X : I → Type} [∀ i,Fintype (X i)] {S : Shadow.Shape G X}

omit [(i : I) → Fintype (X i)] in
theorem visit {U : I → List (Item d R)}
    {F : ∀ i,Item d R → ℂ × Op (X i)} (h : Calc C fun i => (U i).map code)
    {k : ∀ i,Fin ((U i).map (F i)).length}
    (hk : Calc C fun i => (k i).val) :
    ∃ y : I → Item d R,Calc C (fun i => code (y i)) ∧
      (∀ i,y i ∈ U i) ∧ ∀ i,((U i).map (F i)).get (k i) = F i (y i) := by
  have ht (i) : (k i).val < (U i).length := by simpa only [List.length_map] using (k i).isLt
  exact ⟨fun i => (U i)[(k i).val]'(ht i),
    (h.get hk (fun i => by simpa only [List.length_map] using ht i)).congr (fun _ => List.getElem_map _),
    fun _ => List.getElem_mem _,fun _ => List.getElem_map _⟩

theorem program {U : I → List (Item d R)}
    (F : ∀ i,Item d R → ℂ × Op (X i))
    (h : Calc G.C fun i => (U i).map code) (hs : Small G.w fun i => (U i).length)
    (body : ∀ (J : Type) (D : Context J) (g : J → I) (y : J → Item d R),
      ∀ he : Extension G.C D g,Calc D (fun j => code (y j)) → (∀ j,y j ∈ U (g j)) →
      Near (G.lift he) (fun j => (F (g j) (y j)).1) ∧
      Grid (S.lift he) (S.lift he) (fun j => (F (g j) (y j)).2)) :
    Interior S (fun i => (U i).map (F i)) := by
  refine ⟨h.length.congr fun _ => by simp,hs.mono (fun _ => by simp),?_,?_⟩
  · apply Values.intro
    intro J D g k he hk
    have hu : Calc D (fun j => (k j).val) := hk
    obtain ⟨y,hy,hv,eq⟩ := visit (U := fun j => U (g j)) (F := fun j => F (g j))
      (he.lift h) (k := k) hu
    exact (body _ _ _ y he hy hv).1.congr fun i => congrArg Prod.fst (eq i).symm
  apply Matrices.intro
  intro J D g k he hk
  have hu : Calc D (fun j => (k j).val) := hk
  obtain ⟨y,hy,hv,eq⟩ := visit (U := fun j => U (g j)) (F := fun j => F (g j))
    (he.lift h) (k := k) hu
  exact (body _ _ _ y he hy hv).2.congr fun i => congrArg Prod.snd (eq i).symm

theorem exact_value {z : I → Gaussian} (hc : Calc G.C z)
    (hb : Moderate G.w fun i => ‖value (z i)‖) : Near G fun i => value (z i) :=
  Near.of_compute hc hb ((Loss.zero _ _).mono fun _ => by simp)

theorem near_weight (h : File G.C f a) (sc : Scale G M.L fun i => (f i).plan)
    {v : ℕ} {y : I → Item d R} (hy : Calc G.C fun i => code (y i))
    (hm : ∀ i,y i ∈ index (f i) (a i) v) :
    Near G fun i => Packing.weight d R (f i).p (f i).B (y i) := by
  have hv := energy_code (u := fun i => (y i).2) (T := fun i => (y i).1)
    hy.fst h.p h.p_small h.B hy.snd.fst hy.snd.snd
  apply exact_value hv
  apply ((Moderate.nat (sc.u.small.pow 2)).scale 3 (by norm_num)).mono
  intro i
  obtain ⟨Z,hZ,he⟩ := List.mem_map.mp (member (hm i))
  dsimp only
  rw [← he]
  apply ((f i).toSource.coefficient Z (y i).2).trans
  rw [Nat.cast_pow];exact mul_le_mul_of_nonneg_left (f i).cold (by norm_num)

theorem local_program (h : File G.C f a) (sc : Scale G M.L fun i => (f i).plan)
    {v : ℕ} (hv : v < 6) (F : ∀ i,Func d R (width (f i)) (rows (f i)) (X i))
    (body : ∀ (J : Type) (D : Context J) (g : J → I) (l : J → List ℕ) (u : J → Pair d R),
      ∀ he : Extension G.C D g, UnitCode D l u →
      Grid (S.lift he) (S.lift he) fun j => F (g j)
        (family (f (g j)).Λ (u j) (l j) R (width (f (g j))) (rows (f (g j))))) :
    Interior S fun i => terms (f i).toSource (6*(a i).val+v) (F i) := by
  have hs : Small G.w fun i => (index (f i) (a i) v).length := by
    have hn : Small G.w fun i => span R (width (f i)) :=
      ((sc.k.small.add_right 2).scale 3).mul (Small.const _ _)
    exact (((hn.scale 2).mul (Small.const _ (many R))).mul
      (Small.const _ (components d (regionCap R)))).mono fun _ => index_size _ _ v h.hr
  refine program (S := S) (fun i x => (Packing.weight d R (f i).p (f i).B x,draw (f i).Λ x (F i)))
    (h.catalog hv) hs ?_
  intro J D g y he hy hm
  exact ⟨near_weight (h.lift he) (sc.lift he) (v := v) hy hm,
    body J D g (fun j => (y j).1.1) (fun j => (y j).2) he ⟨hy.fst.fst,hy.snd.fst,hy.snd.snd⟩⟩


end JointAreaLaws.Wiring
