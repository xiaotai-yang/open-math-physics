# P2/P3 and the assembly of T1: state at the pause (23 Dec, 02:30)

Status: INCOMPLETE. This is a list of building blocks, a tentative schedule and the open points. Nothing here was
checked in Lean, and the exponents marked (?) were not verified. Paused because of the new paper.

## 1. What the executor has to do
Input: a program in the format of SHARP_IFACE.md (records of O(log E) bits, letters on ≤ s₀ sites, scalars from
tables). Output: a block of Σ_ω prob(ω) scalar(ω) W(ω) on a square of side N ~ C R, physical depth O(N), area O(N²),
extra scale ≤ e^(ηE).

## 2. Building blocks that exist (GibbsDepth)
- `DepthOn`, `depthOn_permOp_box`: one fixed permutation of a box of side s costs O(s) depth.
- `FreeDepthOn.depthOn_box_along`: a free circuit of depth d on a box of side s is a lattice circuit of depth
  d (8 s + 2). In parallel on disjoint boxes this is the "regional" notion: a circuit that is free inside every
  region of side s costs d O(s). So no new notion of circuit seems necessary, only a parallel version of this lemma
  for a family of disjoint boxes (`FreeDepthOn.parallel_map` has the free part).
- `choice`, `HasFamily`, `HasBlock.sum`, `HasFamily.average_product`: registers, selection, uniform superpositions.
- `HasBlock.update`, `one_angle_circuit`: the deterministic update from a known product word.

## 3. New lemmas that are needed
(a) CUT. ⟨Φ|₁₂ (|v⟩₁ ⊗ |Φ⟩₂₃) = q⁻¹ |v⟩₃, Eq. (532), and its version for a product of two operators that share one
    wire. Then by induction for a list of pieces: the product is the matrix element of the parallel product of the
    pieces between Bell pairs, times q^(number of cuts).
(b) COUNT. Eq. (531): cuts ≤ C S² n/D + C D² n/B for a good translate of the mesh of pitch D.
(c) GUESS AND VERIFY. A field guessed uniformly among G values and verified by a local check costs the factor G in
    the scale. Allowed for rare records only (weight ≤ x^-12 each).
(d) COPIES. A classical program of N^(1+κ) bits is copied to O(N^(1/2)) regions and uncopied afterwards. Classical
    data only, so this is a controlled layer plus fixed permutations.
(e) SCALARS. One controlled rotation per table entry and per binary digit of its multiplicity.

## 4. Tentative schedule (exponents (?))
Cells of side D = N^0.25..0.3, pieces of ≤ B = N^0.6 letters, regions of side ~N^(0.5+)..N^(3/4), a central square
of side ~N^(9/10), O(1) fixed permutations of the whole square. The paper's own margins (end of Section 21) are:
copies at the center N^(3/2) of N^(9/5) sites, requests per region N of N^(3/2) sites, center processing N^(9/10) of N
layers, one region's scans N^(3/4) of N layers. They tolerate a total overhead below N^(1/25).

## 5. Interface with P1 (not agreed yet)
- Guessed fields j and S for rare records: fine in T1 (item (c)).
- Kernel moments as the only two-index table: fine, it is a table of scalars.
- C.1 (deduplicated union or one ball for the frame of an atom): NOT decided. The frame of an atom as regular layers
  of known gates on a ball can be run in place only if the ball lies in one cell and the cell is used O(N/D) times.
  The number of atoms in one cell has no such bound (a word can have ~N log N cheap letters in a small region), so
  at least a part of the frames has to be executed remotely from digital data. For remote execution the description
  (Z, k, list of event balls) is better than a list of letters.

## 6. Open points
1. C.1 above, and whether remote execution of a frame costs one cut per site of its ball or per letter that crosses.
2. The order of the requests inside a region without sorting networks: guess the ranks, or a sequential scan?
3. Exact digital data (P2): is it enough to round the Hamiltonian to ~10 E binary digits at the start, so that every
   rotation angle is a finite binary number? The change of the density by this rounding must be written down.
4. The assembly of T1 (scales, colours, errors) was only read, not worked out. STAGES.md now covers the middle stages.
5. The margins of Section 4 with the counts of SHARP_IFACE.md (frame letters ≤ C (d+1) x^(3κ') polylog E).
