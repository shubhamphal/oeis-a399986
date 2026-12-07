module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
Distinct 3-Inversion Sets in the Symmetric Group and Short Mesh Patterns (OEIS A399986)

We resolve the open conjecture of Sara Billey (OEIS A399986; Billey, Chau, and Liu,
arXiv:2610.31795, Section 5, Problem (a)) stating that for every `n >= 0`, the number `a(n)` of
distinct `3`-inversion sets in the symmetric group on `n` elements equals the number of
permutations avoiding the length-`2` mesh patterns Nr. 59 and Nr. 60 in Table 12 of Hilmarsson,
Jonsdottir, Sigurdardottir, Vidarsdottir, and Ulfarsson (2015).

Alongside the main theorem `oeis_a399986`, we establish:
1. the universal left-weak-Bruhat minimum, strong confluence, and order-convex meet-semilattice
   structure of every `3`-inversion fiber (`inv3_fiber_minimum_and_semilattice`);
2. a self-contained iterated suffix value-order-reversal bijection preserving exact occurrence
   position sets between the duals of Nr. 60 and Nr. 59 (yielding an independent proof of the
   distributional equivalence first proved by Su, Kitaev, and Zhang, arXiv:2605.19429,
   Theorem 6.1), together with exact Fibonacci support cardinality and Catalan top-degree
   coefficients (`marked_occurrence_bijection_and_support`);
3. the exhaustive `12`-of-`1024` length-`2` mesh-pattern Wilf-equivalence classification
   (`length2_mesh_wilf_classification`);
4. the sharp `k = 3` versus `k >= 4` threshold dichotomy across `k`-inversion sets (OEIS A399980),
   constructing fibers with `2^(n - k)` pairwise incomparable minimal elements for all `k >= 4`
   and `n >= k + 1` (`higher_k_inversion_threshold_dichotomy`);
5. an exact polynomial-time bivariate recurrence for both the occurrence-distribution polynomial
   and `a(n)` (`a399986_bivariate_recurrence`); and
6. an order-optimal `O(1 / n^2)` four-term and Poisson-exponential asymptotic expansion of
   `a(n) / n!` yielding five explicit limits involving the Euler-Mascheroni constant
   (`a399986_asymptotic_expansion`).
-/

namespace OeisA399986
open Filter Finset Filter

section

/-- Value `2`-inversion set of `w : Equiv.Perm (Fin n)`: pairs `(a, b)` with `a < b` such that
`b` precedes `a` in one-line notation. Inclusion defines the left weak Bruhat order. -/
def inv2Set {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ w.symm p.2 < w.symm p.1}

/-- The `3`-inversion set of a permutation `w` of `Fin n`: triples `(a, b, c)` with `a < b < c`
appearing in decreasing order `c, b, a` in the one-line notation of `w`. -/
def inv3Set {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin n × Fin n × Fin n) :=
  {t | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    w.symm t.2.2 < w.symm t.2.1 ∧ w.symm t.2.1 < w.symm t.1}

/-- OEIS A399986 (offset `0`): number of distinct `3`-inversion sets in `Equiv.Perm (Fin n)`. -/
noncomputable def a399986 (n : ℕ) : ℕ :=
  (Set.range (@inv3Set n)).ncard

/-- The `k`-inversion set of `w : Equiv.Perm (Fin n)`: strictly increasing `k`-tuples of values
whose positions in `w` are strictly decreasing. -/
def invKSet (k : ℕ) {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (Fin k → Fin n) :=
  {f | StrictMono f ∧ StrictAnti (fun i : Fin k => w.symm (f i))}

/-- OEIS A399980: number of distinct `k`-inversion sets in `Equiv.Perm (Fin n)`. -/
noncomputable def a399980 (n k : ℕ) : ℕ :=
  (Set.range (@invKSet k n)).ncard

/-- Relative region index `0, 1, 2` of `c` with respect to an ordered pair `a < b` in `Fin n`. -/
def meshBox {n : ℕ} (a b c : Fin n) : Fin 3 :=
  if c < a then 0 else if c < b then 1 else 2

/-- Avoidance of the ascending length-`2` mesh pattern `(12, R)` by `w : Equiv.Perm (Fin n)`. -/
def AvoidsAscMesh2 {n : ℕ} (R : Set (Fin 3 × Fin 3)) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → w i < w j →
    ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ (meshBox i j k, meshBox (w i) (w j) (w k)) ∈ R

/-- Occurrence predicate at positions `i, j` of a general length-`2` mesh pattern `(asc, R)`,
where `asc = true` encodes underlying pattern `12` and `asc = false` encodes `21`. -/
def IsMesh2Occ {n : ℕ} (asc : Bool) (R : Set (Fin 3 × Fin 3))
    (w : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ (if asc then w i < w j else w j < w i) ∧
    ∀ k : Fin n, k ≠ i → k ≠ j →
      (meshBox i j k, if asc then meshBox (w i) (w j) (w k) else meshBox (w j) (w i) (w k)) ∉ R

/-- Avoidance of a general length-`2` mesh pattern `(asc, R)` by `w : Equiv.Perm (Fin n)`. -/
def AvoidsMesh2 {n : ℕ} (asc : Bool) (R : Set (Fin 3 × Fin 3)) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, ¬IsMesh2Occ asc R w i j

/-- Representative mesh region of Table 12, Nr. 59 of Hilmarsson et al. (2015). -/
def meshPattern59 : Set (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)}

/-- Representative mesh region of Table 12, Nr. 60 of Hilmarsson et al. (2015). -/
def meshPattern60 : Set (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)}

/-- Number of permutations of `Fin n` avoiding the ascending length-`2` mesh pattern `(12, R)`. -/
noncomputable def meshAvoidCount (R : Set (Fin 3 × Fin 3)) (n : ℕ) : ℕ :=
  {w : Equiv.Perm (Fin n) | AvoidsAscMesh2 R w}.ncard

/-- Number of permutations of `Fin n` avoiding a general length-`2` mesh pattern `(asc, R)`. -/
noncomputable def genMeshAvoidCount (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) : ℕ :=
  {w : Equiv.Perm (Fin n) | AvoidsMesh2 asc R w}.ncard

/-- The `8`-element dihedral symmetry class (Nr. 59) of `(true, meshPattern59)`. -/
def meshClass59 : Set (Bool × Set (Fin 3 × Fin 3)) :=
  {(true, {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)}),
   (true, {(0, 0), (1, 0), (1, 1), (1, 2), (2, 1)}),
   (true, {(0, 1), (1, 0), (1, 1), (1, 2), (2, 2)}),
   (true, {(0, 1), (1, 0), (1, 1), (2, 1), (2, 2)}),
   (false, {(0, 1), (0, 2), (1, 0), (1, 1), (2, 1)}),
   (false, {(0, 1), (1, 0), (1, 1), (1, 2), (2, 0)}),
   (false, {(0, 1), (1, 1), (1, 2), (2, 0), (2, 1)}),
   (false, {(0, 2), (1, 0), (1, 1), (1, 2), (2, 1)})}

/-- The `4`-element dihedral symmetry class (Nr. 60) of `(true, meshPattern60)`. -/
def meshClass60 : Set (Bool × Set (Fin 3 × Fin 3)) :=
  {(true, {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)}),
   (true, {(0, 0), (1, 0), (1, 1), (1, 2), (2, 2)}),
   (false, {(0, 1), (0, 2), (1, 1), (2, 0), (2, 1)}),
   (false, {(0, 2), (1, 0), (1, 1), (1, 2), (2, 0)})}

/-- Left-index occurrence set of the complement-inverse dual `P60*` of Nr. 60: indices `i` with
`i + 1 < n`, `w(i) > w(i + 1)`, `w(i)` a left-to-right maximum, and `w(i + 1)` a right-to-left
minimum. -/
def occSet60Dual {n : ℕ} (w : Equiv.Perm (Fin n)) : Set ℕ :=
  {i | i + 1 < n ∧ ∀ a b : Fin n, a.1 = i → b.1 = i + 1 →
    w b < w a ∧ (∀ k : Fin n, k < a → w k < w a) ∧ (∀ k : Fin n, b < k → w b < w k)}

/-- Left-index occurrence set of the complement-inverse dual `P59*` of Nr. 59: indices `i` with
`i + 1 < n`, `w(i) > w(i + 1)`, `w(i)` a left-to-right maximum, and no value strictly between
`w(i + 1)` and `w(i)` to the right of `i + 1`. -/
def occSet59Dual {n : ℕ} (w : Equiv.Perm (Fin n)) : Set ℕ :=
  {i | i + 1 < n ∧ ∀ a b : Fin n, a.1 = i → b.1 = i + 1 →
    w b < w a ∧ (∀ k : Fin n, k < a → w k < w a) ∧
      (∀ k : Fin n, b < k → ¬(w b < w k ∧ w k < w a))}

/-- Elementary `3`-inversion-preserving adjacent descent reduction `u -> v`, swapping `u(a) > u(b)`
at consecutive indices `b = a + 1` whenever `a` belongs to `occSet60Dual u`. -/
def Inv3Step {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, b.1 = a.1 + 1 ∧ a.1 ∈ occSet60Dual u ∧ v = (Equiv.swap a b).trans u

/-- Occurrence-distribution polynomial `sum_{w in S_n} X^{occ(w)}` of `(asc, R)`. -/
noncomputable def meshDistPoly (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) : Polynomial ℕ :=
  ∑ w : Equiv.Perm (Fin n),
    Polynomial.X ^ {p : Fin n × Fin n | IsMesh2Occ asc R w p.1 p.2}.ncard

/-- Structural table builder for the bivariate occurrence-distribution polynomial recurrence. -/
noncomputable def bivarDistTable : ℕ → ℕ → ℕ → Polynomial ℕ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | _ + 1, m + 1, 0 => Polynomial.C (m + 1).factorial
  | bound + 1, m + 1, s + 1 =>
    bivarDistTable bound m (min (s + 1) m) +
      ∑ j ∈ Ico (s + 1) m,
        Polynomial.C ((m - (s + 1)).choose (m - j) * (m - j).factorial) *
          bivarDistTable bound j (s + 1) +
      ∑ j ∈ range m,
        ∑ t ∈ Icc 1 (min (s + 1) (j + 1)),
          Polynomial.C ((m - t).choose (m - 1 - j) * (m - 1 - j).factorial) *
            (Polynomial.C (m - 1 - j) + Polynomial.X) *
            bivarDistTable bound j (t - 1)

/-- Bivariate polynomial recurrence whose diagonal `bivarDistPoly n n` computes the full
occurrence-distribution polynomial of Nr. 59 and Nr. 60 on `Equiv.Perm (Fin n)`. -/
noncomputable def bivarDistPoly (m s : ℕ) : Polynomial ℕ :=
  bivarDistTable m m s

/-- Structural table builder for the polynomial-time bivariate avoidance recurrence. -/
def bivarAvoidTable : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | _ + 1, m + 1, 0 => (m + 1).factorial
  | bound + 1, m + 1, s + 1 =>
    bivarAvoidTable bound m (min (s + 1) m) +
      ∑ j ∈ Ico (s + 1) m,
        (m - (s + 1)).choose (m - j) * (m - j).factorial *
          bivarAvoidTable bound j (s + 1) +
      ∑ j ∈ range (m - 1),
        (m - 1 - j) * (m - 1 - j).factorial *
          ∑ t ∈ Icc 1 (min (s + 1) (j + 1)),
            (m - t).choose (m - 1 - j) * bivarAvoidTable bound j (t - 1)

/-- Polynomial-time bivariate avoidance recurrence whose diagonal `bivarAvoidCount n n` equals
`a399986 n` for every `n >= 0`. -/
def bivarAvoidCount (m s : ℕ) : ℕ :=
  bivarAvoidTable m m s

/-- Standard Fibonacci sequence `F(0) = 0, F(1) = 1, F(n + 2) = F(n) + F(n + 1)`. -/
def fibSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSeq n + fibSeq (n + 1)

/-- Standard Catalan numbers `C(m) = choose(2*m, m) / (m + 1)`. -/
def catalanNum (m : ℕ) : ℕ :=
  (2 * m).choose m / (m + 1)

/-- Maximum length of a strictly decreasing subsequence in `w` strictly to the left of index `a`
with all values strictly exceeding `w a`. -/
noncomputable def prefixDecGtLen {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) : ℕ :=
  sSup {r : ℕ | ∃ f : Fin r → Fin n,
    StrictMono f ∧ (∀ t, f t < a) ∧ (∀ t, w a < w (f t)) ∧ StrictAnti (fun t => w (f t))}

/-- Maximum length of a strictly decreasing subsequence in `w` strictly to the right of index `b`
with all values strictly below `w b`. -/
noncomputable def suffixDecLtLen {n : ℕ} (w : Equiv.Perm (Fin n)) (b : Fin n) : ℕ :=
  sSup {r : ℕ | ∃ f : Fin r → Fin n,
    StrictMono f ∧ (∀ t, b < f t) ∧ (∀ t, w (f t) < w b) ∧ StrictAnti (fun t => w (f t))}

/-- Irreducibility of `w` under `k`-inversion-preserving adjacent descent swaps. -/
def InvKSwapIrreducible (k : ℕ) {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, b.1 = a.1 + 1 → w b < w a →
    invKSet k ((Equiv.swap a b).trans w) ≠ invKSet k w

private lemma symm_swap_trans {n : ℕ} (w : Equiv.Perm (Fin n)) (a b x : Fin n) :
    ((Equiv.swap a b).trans w).symm x = Equiv.swap a b (w.symm x) := by
  simp [Equiv.trans_apply, Equiv.symm_swap]

private lemma mem_occSet60Dual_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.1 = a.1 + 1) :
    a.1 ∈ occSet60Dual w ↔
      w b < w a ∧ (∀ k : Fin n, k < a → w k < w a) ∧ (∀ k : Fin n, b < k → w b < w k) := by
  constructor
  · rintro ⟨_, h⟩
    exact h a b rfl hab
  · rintro ⟨hba, hl, hr⟩
    refine ⟨hab ▸ b.2, fun a' b' ha' hb' => ?_⟩
    have ha : a' = a := Fin.ext ha'
    have hb : b' = b := Fin.ext (hb'.trans hab.symm)
    subst ha; subst hb
    exact ⟨hba, hl, hr⟩

private lemma mem_occSet59Dual_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.1 = a.1 + 1) :
    a.1 ∈ occSet59Dual w ↔
      w b < w a ∧ (∀ k : Fin n, k < a → w k < w a) ∧
        (∀ k : Fin n, b < k → ¬(w b < w k ∧ w k < w a)) := by
  constructor
  · rintro ⟨_, h⟩
    exact h a b rfl hab
  · rintro ⟨hba, hl, hr⟩
    refine ⟨hab ▸ b.2, fun a' b' ha' hb' => ?_⟩
    have ha : a' = a := Fin.ext ha'
    have hb : b' = b := Fin.ext (hb'.trans hab.symm)
    subst ha; subst hb
    exact ⟨hba, hl, hr⟩

private lemma swap_adj_lt_iff {n : ℕ} {a b u v : Fin n} (hab : b.1 = a.1 + 1)
    (hnot : ¬(u = a ∧ v = b)) (hnot' : ¬(u = b ∧ v = a)) :
    Equiv.swap a b u < Equiv.swap a b v ↔ u < v := by
  have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  by_cases hua : u = a
  · subst u
    have hvb : v ≠ b := fun h => hnot ⟨rfl, h⟩
    by_cases hva : v = a
    · subst v; simp
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb, Fin.lt_def, Fin.lt_def]
      have : v.1 ≠ b.1 := fun h => hvb (Fin.ext h)
      have : v.1 ≠ a.1 := fun h => hva (Fin.ext h)
      omega
  · by_cases hub : u = b
    · subst u
      have hva : v ≠ a := fun h => hnot' ⟨rfl, h⟩
      by_cases hvb : v = b
      · subst v; simp
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb, Fin.lt_def, Fin.lt_def]
        have : v.1 ≠ a.1 := fun h => hva (Fin.ext h)
        have : v.1 ≠ b.1 := fun h => hvb (Fin.ext h)
        omega
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      by_cases hva : v = a
      · subst v
        rw [Equiv.swap_apply_left, Fin.lt_def, Fin.lt_def]
        have : u.1 ≠ a.1 := fun h => hua (Fin.ext h)
        have : u.1 ≠ b.1 := fun h => hub (Fin.ext h)
        omega
      · by_cases hvb : v = b
        · subst v
          rw [Equiv.swap_apply_right, Fin.lt_def, Fin.lt_def]
          have : u.1 ≠ a.1 := fun h => hua (Fin.ext h)
          have : u.1 ≠ b.1 := fun h => hub (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]

private lemma inv2Set_swap_adj_descent {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.1 = a.1 + 1) (hba : w b < w a) :
    inv2Set ((Equiv.swap a b).trans w) = inv2Set w \ {(w b, w a)} := by
  ext ⟨x, y⟩
  simp only [inv2Set, Set.mem_ofPred, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq,
    symm_swap_trans]
  have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  by_cases hxy : x = w b ∧ y = w a
  · rcases hxy with ⟨rfl, rfl⟩
    simp only [Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      and_true, not_true_eq_false, and_false, iff_false, not_and]
    intro _ hlt
    exact absurd hlt (by rw [Fin.lt_def]; omega)
  · constructor
    · rintro ⟨hlt, hpos⟩
      refine ⟨⟨hlt, ?_⟩, hxy⟩
      by_cases h1 : w.symm y = a ∧ w.symm x = b
      · exact False.elim (hxy ⟨by simpa using congrArg w h1.2, by simpa using congrArg w h1.1⟩)
      · by_cases h2 : w.symm y = b ∧ w.symm x = a
        · have hx : x = w a := by simpa using congrArg w h2.2
          have hy : y = w b := by simpa using congrArg w h2.1
          exact absurd (hx ▸ hy ▸ hlt) (not_lt_of_gt hba)
        · exact (swap_adj_lt_iff hab h1 h2).mp hpos
    · rintro ⟨⟨hlt, hpos⟩, _⟩
      refine ⟨hlt, ?_⟩
      have h1 : ¬(w.symm y = a ∧ w.symm x = b) := fun h =>
        hxy ⟨by simpa using congrArg w h.2, by simpa using congrArg w h.1⟩
      have h2 : ¬(w.symm y = b ∧ w.symm x = a) := fun h => by
        rw [h.1, h.2, Fin.lt_def] at hpos; omega
      exact (swap_adj_lt_iff hab h1 h2).mpr hpos

private lemma inv2Set_swap_ssubset {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.1 = a.1 + 1) (hba : w b < w a) :
    inv2Set ((Equiv.swap a b).trans w) ⊂ inv2Set w := by
  rw [inv2Set_swap_adj_descent w a b hab hba]
  refine Set.sdiff_singleton_ssubset.mpr ?_
  simp only [inv2Set, Set.mem_ofPred, Equiv.symm_apply_apply]
  exact ⟨hba, by rw [Fin.lt_def]; omega⟩

private lemma mem_inv3Set_iff_inv2 {n : ℕ} (w : Equiv.Perm (Fin n))
    (x y z : Fin n) :
    (x, y, z) ∈ inv3Set w ↔
      (x, y) ∈ inv2Set w ∧ (y, z) ∈ inv2Set w ∧ (x, z) ∈ inv2Set w := by
  simp only [inv3Set, inv2Set, Set.mem_ofPred]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h3⟩, ⟨lt_trans h1 h2, lt_trans h3 h4⟩⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h3⟩, _⟩
    exact ⟨h1, h2, h3, h4⟩

private lemma inv3Set_mono {n : ℕ} {u v : Equiv.Perm (Fin n)} (h : inv2Set u ⊆ inv2Set v) :
    inv3Set u ⊆ inv3Set v := by
  rintro ⟨x, y, z⟩ ht
  rw [mem_inv3Set_iff_inv2] at ht ⊢
  exact ⟨h ht.1, h ht.2.1, h ht.2.2⟩

private lemma inv3Set_swap_adj_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : b.1 = a.1 + 1) (hba : w b < w a) :
    inv3Set ((Equiv.swap a b).trans w) = inv3Set w ↔ a.1 ∈ occSet60Dual w := by
  let w' := (Equiv.swap a b).trans w
  have hsub : inv2Set w' ⊆ inv2Set w := (inv2Set_swap_ssubset w a b hab hba).subset
  have h3sub : inv3Set w' ⊆ inv3Set w := inv3Set_mono hsub
  rw [mem_occSet60Dual_iff w a b hab]
  constructor
  · intro heq
    refine ⟨hba, fun k hka => ?_, fun k hbk => ?_⟩
    · by_contra hle
      have hne : w k ≠ w a := fun h => ne_of_lt hka (w.injective h)
      have hlt : w a < w k := lt_of_le_of_ne (not_lt.mp hle) hne.symm
      have hmem : (w b, w a, w k) ∈ inv3Set w := by
        simp only [inv3Set, Set.mem_ofPred, Equiv.symm_apply_apply]
        exact ⟨hba, hlt, hka, by rw [Fin.lt_def]; omega⟩
      rw [← heq, mem_inv3Set_iff_inv2] at hmem
      have := hmem.1
      rw [inv2Set_swap_adj_descent w a b hab hba] at this
      exact this.2 rfl
    · by_contra hle
      have hne : w k ≠ w b := fun h => ne_of_gt hbk (w.injective h)
      have hlt : w k < w b := lt_of_le_of_ne (not_lt.mp hle) hne
      have hmem : (w k, w b, w a) ∈ inv3Set w := by
        simp only [inv3Set, Set.mem_ofPred, Equiv.symm_apply_apply]
        exact ⟨hlt, hba, by rw [Fin.lt_def]; omega, hbk⟩
      rw [← heq, mem_inv3Set_iff_inv2] at hmem
      have := hmem.2.1
      rw [inv2Set_swap_adj_descent w a b hab hba] at this
      exact this.2 rfl
  · rintro ⟨_, hl, hr⟩
    refine Set.Subset.antisymm h3sub ?_
    rintro ⟨x, y, z⟩ ht
    rw [mem_inv3Set_iff_inv2] at ht ⊢
    rcases ht with ⟨hxy, hyz, hxz⟩
    have hnot1 : (x, y) ≠ (w b, w a) := by
      rintro ⟨rfl, rfl⟩
      have hkz : w.symm z < a := by
        have := hyz.2; simp only [Equiv.symm_apply_apply] at this; exact this
      exact not_lt_of_gt hyz.1 (by simpa using hl (w.symm z) hkz)
    have hnot2 : (y, z) ≠ (w b, w a) := by
      rintro ⟨rfl, rfl⟩
      have hkx : b < w.symm x := by
        have := hxy.2; simp only [Equiv.symm_apply_apply] at this; exact this
      exact not_lt_of_gt hxy.1 (by simpa using hr (w.symm x) hkx)
    have hnot3 : (x, z) ≠ (w b, w a) := by
      rintro ⟨rfl, rfl⟩
      have h1 : a < w.symm y := by simpa using hyz.2
      have h2 : w.symm y < b := by simpa using hxy.2
      rw [Fin.lt_def] at h1 h2; omega
    have hd := inv2Set_swap_adj_descent w a b hab hba
    change (x, y) ∈ inv2Set w' ∧ (y, z) ∈ inv2Set w' ∧ (x, z) ∈ inv2Set w'
    rw [hd]
    exact ⟨⟨hxy, hnot1⟩, ⟨hyz, hnot2⟩, ⟨hxz, hnot3⟩⟩

private lemma exists_adj_transition {n : ℕ} {p q : Fin n} (hpq : p < q)
    (P : Fin n → Prop) (hp : P p) (hq : ¬P q) :
    ∃ a b : Fin n, p ≤ a ∧ b ≤ q ∧ b.1 = a.1 + 1 ∧ P a ∧ ¬P b := by
  classical
  have hd : ∃ d : ℕ, d = q.1 - p.1 := ⟨_, rfl⟩
  rcases hd with ⟨d, hd⟩
  induction d generalizing p with
  | zero => exfalso; rw [Fin.lt_def] at hpq; omega
  | succ d ih =>
    have hp1 : p.1 + 1 < n := by rw [Fin.lt_def] at hpq; omega
    let r : Fin n := ⟨p.1 + 1, hp1⟩
    by_cases hr : P r
    · have hne : p.1 + 1 ≠ q.1 := fun e => hq ((Fin.ext e : r = q) ▸ hr)
      have hpql : p.1 < q.1 := hpq
      have hrq : r < q := Fin.lt_def.mpr (by dsimp [r]; omega)
      rcases ih hrq hr (by dsimp only [r]; omega) with
        ⟨a, b, hra, hbq, hab, hPa, hPb⟩
      exact ⟨a, b, le_trans (by rw [Fin.le_def]; dsimp only [r]; omega) hra,
        hbq, hab, hPa, hPb⟩
    · exact ⟨p, r, le_rfl, by rw [Fin.le_def]; dsimp only [r]; omega, rfl, hp, hr⟩

/-- Universal left-weak-Bruhat minimum lemma: a `P60*`-avoiding permutation has minimal
`2`-inversion set inside its `3`-inversion fiber. -/
private lemma inv2Set_subset_of_occ60_empty {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hu : occSet60Dual u = ∅) (h3 : inv3Set u = inv3Set w) :
    inv2Set u ⊆ inv2Set w := by
  rintro ⟨x, y⟩ ⟨hxy, hpq⟩
  refine ⟨hxy, ?_⟩
  set p := u.symm y with hp_def
  set q := u.symm x with hq_def
  have hup : u p = y := u.apply_symm_apply y
  have huq : u q = x := u.apply_symm_apply x
  by_cases hL : ∃ k : Fin n, k < p ∧ y < u k
  · rcases hL with ⟨k, hkp, hyk⟩
    have ht : (x, y, u k) ∈ inv3Set u :=
      ⟨hxy, hyk, by simpa [← hp_def] using hkp, hpq⟩
    rw [h3] at ht
    exact ht.2.2.2
  · by_cases hR : ∃ k : Fin n, q < k ∧ u k < x
    · rcases hR with ⟨k, hqk, hkx⟩
      have ht : (u k, x, y) ∈ inv3Set u :=
        ⟨hkx, hxy, hpq, by simpa [← hq_def] using hqk⟩
      rw [h3] at ht
      exact ht.2.2.1
    · by_cases hM : ∃ r : Fin n, p < r ∧ r < q ∧ x < u r ∧ u r < y
      · rcases hM with ⟨r, hpr, hrq, hxr, hry⟩
        have ht : (x, u r, y) ∈ inv3Set u :=
          ⟨hxr, hry, by simpa [← hp_def] using hpr, by simpa [← hq_def] using hrq⟩
        rw [h3] at ht
        exact lt_trans ht.2.2.1 ht.2.2.2
      · have hsplit : ∀ r : Fin n, p ≤ r → r ≤ q → y ≤ u r ∨ u r ≤ x := by
          intro r hpr hrq
          rcases eq_or_lt_of_le hpr with rfl | hpr'
          · exact Or.inl (le_of_eq hup.symm)
          · rcases eq_or_lt_of_le hrq with rfl | hrq'
            · exact Or.inr (le_of_eq huq)
            · by_contra hneither
              push Not at hneither
              exact hM ⟨r, hpr', hrq', hneither.2, hneither.1⟩
        rcases exists_adj_transition hpq (fun r => y ≤ u r) (by simp [hup])
            (by simp [huq, not_le_of_gt hxy]) with ⟨a, b, hpa, hbq, hab, hya, hnb⟩
        have hbx : u b ≤ x :=
          (hsplit b (le_trans hpa (by rw [Fin.le_def]; omega)) hbq).resolve_left hnb
        have hba : u b < u a := lt_of_le_of_lt hbx (lt_of_lt_of_le hxy hya)
        have hna : a.1 ∉ occSet60Dual u := by simp [hu]
        rw [mem_occSet60Dual_iff u a b hab] at hna
        have hshield : (∃ k : Fin n, k < a ∧ u a < u k) ∨ (∃ k : Fin n, b < k ∧ u k < u b) := by
          by_contra hns
          push Not at hns
          refine hna ⟨hba, fun k hka => ?_, fun k hbk => ?_⟩
          · exact lt_of_le_of_ne (hns.1 k hka) (fun h => ne_of_lt hka (u.injective h))
          · exact lt_of_le_of_ne (hns.2 k hbk) (fun h => ne_of_lt hbk (u.injective h))
        rcases hshield with ⟨k, hka, hak⟩ | ⟨k, hbk, hkb⟩
        · have hyk : y < u k := lt_of_le_of_lt hya hak
          have hpk : p < k := by
            have hle : p ≤ k := not_lt.mp (fun hkp => hL ⟨k, hkp, hyk⟩)
            exact lt_of_le_of_ne hle (fun h => ne_of_lt hyk (h ▸ hup).symm)
          have hpa' : p < a := lt_trans hpk hka
          have hya' : y < u a :=
            lt_of_le_of_ne hya (fun h => ne_of_lt hpa' (u.injective (hup.trans h)))
          have haq : a < q := lt_of_lt_of_le (by rw [Fin.lt_def]; omega) hbq
          have ht1 : (x, u a, u k) ∈ inv3Set u :=
            ⟨lt_trans hxy hya', hak, by simpa using hka, by simpa [← hq_def] using haq⟩
          rw [h3] at ht1
          have hnt2 : (y, u a, u k) ∉ inv3Set u := by
            intro ht2
            have : a < p := by simpa [← hp_def] using ht2.2.2.2
            exact lt_asymm hpa' this
          rw [h3] at hnt2
          have hy_lt_ua : w.symm y < w.symm (u a) := by
            by_contra hge
            have hne : w.symm (u a) ≠ w.symm y := fun h => ne_of_lt hya' (w.symm.injective h).symm
            exact hnt2 ⟨hya', hak, ht1.2.2.1, lt_of_le_of_ne (not_lt.mp hge) hne⟩
          exact lt_trans hy_lt_ua ht1.2.2.2
        · have hkx : u k < x := lt_of_lt_of_le hkb hbx
          have hkq : k < q := by
            have hle : k ≤ q := not_lt.mp (fun hqk => hR ⟨k, hqk, hkx⟩)
            exact lt_of_le_of_ne hle (fun h => ne_of_lt hkx (h ▸ huq))
          have hbq' : b < q := lt_trans hbk hkq
          have hbx' : u b < x :=
            lt_of_le_of_ne hbx (fun h => ne_of_lt hbq' (u.injective (h.trans huq.symm)))
          have hpb : p < b := lt_of_le_of_lt hpa (by rw [Fin.lt_def]; omega)
          have ht1 : (u k, u b, y) ∈ inv3Set u :=
            ⟨hkb, lt_trans hbx' hxy, by simpa [← hp_def] using hpb, by simpa using hbk⟩
          rw [h3] at ht1
          have hnt2 : (u k, u b, x) ∉ inv3Set u := by
            intro ht2
            have : q < b := by simpa [← hq_def] using ht2.2.2.1
            exact lt_asymm hbq' this
          rw [h3] at hnt2
          have hub_lt_x : w.symm (u b) < w.symm x := by
            by_contra hge
            have hne : w.symm x ≠ w.symm (u b) := fun h => ne_of_lt hbx' (w.symm.injective h).symm
            exact hnt2 ⟨hkb, hbx', lt_of_le_of_ne (not_lt.mp hge) hne, ht1.2.2.2⟩
          exact lt_trans ht1.2.2.1 hub_lt_x

private lemma perm_eq_of_inv2Set_eq {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : inv2Set u = inv2Set v) : u = v := by
  have hrel : ∀ x y : Fin n, u.symm x < u.symm y ↔ v.symm x < v.symm y := by
    intro x y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have : (x, y) ∈ inv2Set v ↔ (x, y) ∈ inv2Set u := by rw [h]
      simp only [inv2Set, Set.mem_ofPred, hxy, true_and] at this
      constructor <;> intro hlt
      · by_contra hge
        have hne : v.symm y ≠ v.symm x := fun e => ne_of_lt hxy (v.symm.injective e).symm
        exact lt_asymm hlt (this.mp (lt_of_le_of_ne (not_lt.mp hge) hne))
      · by_contra hge
        have hne : u.symm y ≠ u.symm x := fun e => ne_of_lt hxy (u.symm.injective e).symm
        exact lt_asymm hlt (this.mpr (lt_of_le_of_ne (not_lt.mp hge) hne))
    · simp
    · have : (y, x) ∈ inv2Set u ↔ (y, x) ∈ inv2Set v := by rw [h]
      simp only [inv2Set, Set.mem_ofPred, hyx, true_and] at this
      exact this
  have hsymm : u.symm = v.symm := by
    ext x
    have hcard : ∀ w : Equiv.Perm (Fin n),
        (univ.filter fun y : Fin n => w.symm y < w.symm x).card = (w.symm x).1 := by
      intro w
      have : (univ.filter fun y : Fin n => w.symm y < w.symm x) =
          (univ.filter fun i : Fin n => i < w.symm x).map w.toEmbedding := by
        ext y
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun hy => ⟨w.symm y, hy, w.apply_symm_apply y⟩,
          fun ⟨i, hi, hiy⟩ => by simpa [← hiy] using hi⟩
      rw [this, card_map]
      have : (univ.filter fun i : Fin n => i < w.symm x) = Iio (w.symm x) := by ext i; simp
      rw [this, Fin.card_Iio]
    rw [← hcard u, ← hcard v]
    congr 1
    ext y
    simp [hrel y x]
  exact Equiv.symm_bijective.injective hsymm

private lemma inv3Step_inv3Set {n : ℕ} {u v : Equiv.Perm (Fin n)} (h : Inv3Step u v) :
    inv3Set v = inv3Set u := by
  rcases h with ⟨a, b, hab, ha, rfl⟩
  have hba : u b < u a := ((mem_occSet60Dual_iff u a b hab).mp ha).1
  exact (inv3Set_swap_adj_iff u a b hab hba).mpr ha

private lemma inv3Step_ncard_lt {n : ℕ} {u v : Equiv.Perm (Fin n)} (h : Inv3Step u v) :
    (inv2Set v).ncard < (inv2Set u).ncard := by
  rcases h with ⟨a, b, hab, ha, rfl⟩
  have hba : u b < u a := ((mem_occSet60Dual_iff u a b hab).mp ha).1
  exact Set.ncard_lt_ncard (inv2Set_swap_ssubset u a b hab hba) (Set.toFinite _)

private lemma exists_reflTransGen_normal {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∃ u : Equiv.Perm (Fin n), occSet60Dual u = ∅ ∧ Relation.ReflTransGen Inv3Step w u := by
  have hm : ∃ m : ℕ, m = (inv2Set w).ncard := ⟨_, rfl⟩
  rcases hm with ⟨m, hm⟩
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    by_cases he : occSet60Dual w = ∅
    · exact ⟨w, he, Relation.ReflTransGen.refl⟩
    · rcases Set.nonempty_iff_ne_empty.mpr he with ⟨i, hi⟩
      have hi1 : i + 1 < n := hi.1
      let a : Fin n := ⟨i, Nat.lt_of_succ_lt hi1⟩
      let b : Fin n := ⟨i + 1, hi1⟩
      let w' := (Equiv.swap a b).trans w
      have hstep : Inv3Step w w' := ⟨a, b, rfl, hi, rfl⟩
      have hlt : (inv2Set w').ncard < m := hm ▸ inv3Step_ncard_lt hstep
      rcases ih _ hlt w' rfl with ⟨u, hu, hrt⟩
      exact ⟨u, hu, Relation.ReflTransGen.head hstep hrt⟩

private lemma reflTransGen_inv3Set {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : Relation.ReflTransGen Inv3Step u v) : inv3Set u = inv3Set v := by
  induction h with
  | refl => rfl
  | tail _ hst ih => exact ih.trans (inv3Step_inv3Set hst).symm

private lemma eqvGen_inv3Set {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : Relation.EqvGen Inv3Step u v) : inv3Set u = inv3Set v := by
  induction h with
  | rel _ _ hst => exact (inv3Step_inv3Set hst).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every biclosed set of strict pairs `(a < b)` in `Fin n` is `inv2Set m` for a permutation `m`. -/
private lemma exists_perm_of_biclosed {n : ℕ} (S : Set (Fin n × Fin n))
    (hsub : ∀ p ∈ S, p.1 < p.2)
    (htr : ∀ a b c : Fin n, (a, b) ∈ S → (b, c) ∈ S → (a, c) ∈ S)
    (hcotr : ∀ a b c : Fin n, a < b → b < c → (a, b) ∉ S → (b, c) ∉ S → (a, c) ∉ S) :
    ∃ m : Equiv.Perm (Fin n), inv2Set m = S := by
  classical
  let ltS : Fin n → Fin n → Prop := fun x y =>
    (x < y ∧ (x, y) ∉ S) ∨ (y < x ∧ (y, x) ∈ S)
  have hirr : ∀ x, ¬ltS x x := fun x h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl x h
  have htot : ∀ x y, x ≠ y → ltS x y ∨ ltS y x := by
    intro x y hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · by_cases hm : (x, y) ∈ S
      · exact Or.inr (Or.inr ⟨hxy, hm⟩)
      · exact Or.inl (Or.inl ⟨hxy, hm⟩)
    · by_cases hm : (y, x) ∈ S
      · exact Or.inl (Or.inr ⟨hyx, hm⟩)
      · exact Or.inr (Or.inl ⟨hyx, hm⟩)
  have htrans : ∀ x y z, ltS x y → ltS y z → ltS x z := by
    intro x y z hxy hyz
    rcases hxy with ⟨h1, hn1⟩ | ⟨h1, hm1⟩ <;> rcases hyz with ⟨h2, hn2⟩ | ⟨h2, hm2⟩
    · exact Or.inl ⟨lt_trans h1 h2, hcotr x y z h1 h2 hn1 hn2⟩
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · refine Or.inl ⟨hxz, fun hmxz => hn1 (htr x z y hmxz hm2)⟩
      · exact False.elim (hn1 hm2)
      · exact Or.inr ⟨hzx, by_contra fun hnzx => hcotr z x y hzx h1 hnzx hn1 hm2⟩
    · rcases lt_trichotomy x z with hxz | rfl | hzx
      · exact Or.inl ⟨hxz, fun hmxz => hn2 (htr y x z hm1 hmxz)⟩
      · exact False.elim (hn2 hm1)
      · exact Or.inr ⟨hzx, by_contra fun hnzx => hcotr y z x h2 hzx hn2 hnzx hm1⟩
    · exact Or.inr ⟨lt_trans h2 h1, htr z y x hm2 hm1⟩
  let rk : Fin n → Fin n := fun x =>
    ⟨(univ.filter fun y : Fin n => ltS y x).card, by
      have : (univ.filter fun y : Fin n => ltS y x) ⊂ univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun h => hirr x ?_⟩
        have : x ∈ univ.filter (fun y => ltS y x) := h.symm ▸ mem_univ x
        exact (mem_filter.mp this).2
      simpa using card_lt_card this⟩
  have hrk_lt : ∀ x y, ltS x y → rk x < rk y := by
    intro x y hxy
    refine Fin.mk_lt_mk.mpr (card_lt_card ?_)
    rw [ssubset_iff_of_subset (fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact htrans z x y hz hxy)]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hxy⟩, fun hx => hirr x (mem_filter.mp hx).2⟩
  have hinj : Function.Injective rk := by
    intro x y hxy
    by_contra hne
    rcases htot x y hne with h | h
    · exact ne_of_lt (hrk_lt x y h) hxy
    · exact ne_of_gt (hrk_lt y x h) hxy
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective rk ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨e.symm, ?_⟩
  ext ⟨a, b⟩
  simp only [inv2Set, Set.mem_ofPred, Equiv.symm_symm]
  have hea : e a = rk a := rfl
  have heb : e b = rk b := rfl
  rw [hea, heb]
  constructor
  · rintro ⟨hab, hlt⟩
    by_contra hnab
    exact lt_asymm hlt (hrk_lt a b (Or.inl ⟨hab, hnab⟩))
  · intro hm
    have hab : a < b := hsub (a, b) hm
    exact ⟨hab, hrk_lt b a (Or.inr ⟨hab, hm⟩)⟩

/-- Left weak Bruhat order on `Equiv.Perm (Fin n)` admits all binary meets. -/
private lemma inv2Set_exists_meet {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    ∃ m : Equiv.Perm (Fin n), inv2Set m ⊆ inv2Set u ∧ inv2Set m ⊆ inv2Set v ∧
      ∀ z : Equiv.Perm (Fin n), inv2Set z ⊆ inv2Set u → inv2Set z ⊆ inv2Set v →
        inv2Set z ⊆ inv2Set m := by
  let I : Set (Fin n × Fin n) := inv2Set u ∩ inv2Set v
  let R : Fin n → Fin n → Prop := fun a b => a < b ∧ (a, b) ∉ I
  let S : Set (Fin n × Fin n) := {p | p.1 < p.2 ∧ ¬Relation.TransGen R p.1 p.2}
  have htrI : ∀ a b c : Fin n, (a, b) ∈ I → (b, c) ∈ I → (a, c) ∈ I := by
    rintro a b c ⟨⟨h1, hu1⟩, ⟨_, hv1⟩⟩ ⟨⟨h2, hu2⟩, ⟨_, hv2⟩⟩
    exact ⟨⟨lt_trans h1 h2, lt_trans hu2 hu1⟩, ⟨lt_trans h1 h2, lt_trans hv2 hv1⟩⟩
  have hsubI : S ⊆ I := by
    rintro ⟨a, b⟩ ⟨hab, hnt⟩
    by_contra hni
    exact hnt (Relation.TransGen.single ⟨hab, hni⟩)
  have htg_lt : ∀ x y : Fin n, Relation.TransGen R x y → x < y := by
    intro x y h
    induction h with
    | single hr => exact hr.1
    | tail _ hr ih => exact lt_trans ih hr.1
  have htrS : ∀ a b c : Fin n, (a, b) ∈ S → (b, c) ∈ S → (a, c) ∈ S := by
    intro a b c hab hbc
    refine ⟨lt_trans hab.1 hbc.1, fun htg => ?_⟩
    have hstep : ∀ x y : Fin n, Relation.TransGen R x y →
        ∀ mid : Fin n, (x, mid) ∈ S → (mid, y) ∈ S → False := by
      intro x y h
      induction h with
      | @single w' hxy =>
        intro mid hxm hmy
        exact hxy.2 (htrI x mid w' (hsubI hxm) (hsubI hmy))
      | @tail z w' hxz hzy ih =>
        intro mid hxm hmy
        rcases lt_trichotomy z mid with hzm | rfl | hmz
        · by_cases hzmi : (z, mid) ∈ I
          · exact hzy.2 (htrI z mid w' hzmi (hsubI hmy))
          · exact hxm.2 (Relation.TransGen.tail hxz ⟨hzm, hzmi⟩)
        · exact hzy.2 (hsubI hmy)
        · by_cases hmzi : (mid, z) ∈ I
          · have hmzS : (mid, z) ∈ S :=
              ⟨hmz, fun htg' => hmy.2 (Relation.TransGen.tail htg' hzy)⟩
            exact ih mid hxm hmzS
          · exact hmy.2 (Relation.TransGen.tail (Relation.TransGen.single ⟨hmz, hmzi⟩) hzy)
    exact hstep a c htg b hab hbc
  have hcotrS : ∀ a b c : Fin n, a < b → b < c → (a, b) ∉ S → (b, c) ∉ S → (a, c) ∉ S := by
    intro a b c hab hbc hnab hnbc hnac
    have h1 : Relation.TransGen R a b := by_contra fun h => hnab ⟨hab, h⟩
    have h2 : Relation.TransGen R b c := by_contra fun h => hnbc ⟨hbc, h⟩
    exact hnac.2 (Relation.TransGen.trans h1 h2)
  rcases exists_perm_of_biclosed S (fun _ hp => hp.1) htrS hcotrS with ⟨m, hm⟩
  refine ⟨m, hm ▸ fun p hp => (hsubI hp).1, hm ▸ fun p hp => (hsubI hp).2, ?_⟩
  intro z hzu hzv
  rw [hm]
  rintro ⟨a, b⟩ hab
  refine ⟨hab.1, fun htg => ?_⟩
  have hz_not : ∀ x y : Fin n, Relation.TransGen R x y → (x, y) ∉ inv2Set z := by
    intro x y h
    induction h with
    | single hxy => exact fun hz => hxy.2 ⟨hzu hz, hzv hz⟩
    | @tail c y hxc hcy ih =>
      intro hxy
      have hlt1 : x < c := htg_lt x c hxc
      have hlt2 : c < y := hcy.1
      have h1 : z.symm x < z.symm c := by
        by_contra hge
        have hne : z.symm c ≠ z.symm x := fun e => ne_of_lt hlt1 (z.symm.injective e).symm
        exact ih ⟨hlt1, lt_of_le_of_ne (not_lt.mp hge) hne⟩
      have h2 : z.symm c < z.symm y := by
        by_contra hge
        have hne : z.symm y ≠ z.symm c := fun e => ne_of_lt hlt2 (z.symm.injective e).symm
        exact hcy.2 ⟨hzu ⟨hlt2, lt_of_le_of_ne (not_lt.mp hge) hne⟩,
          hzv ⟨hlt2, lt_of_le_of_ne (not_lt.mp hge) hne⟩⟩
      exact lt_asymm hxy.2 (lt_trans h1 h2)
  exact hz_not a b htg hab

/-- Theorem 1: Complete left-weak-Bruhat minimum, strong confluence, equivalence, and
order-convex meet-semilattice structure of `3`-inversion fibers in `Equiv.Perm (Fin n)`. -/
theorem inv3_fiber_minimum_and_semilattice (n : ℕ) :
    (∀ (w : Equiv.Perm (Fin n)) (a b : Fin n), b.1 = a.1 + 1 → w b < w a →
      (inv3Set ((Equiv.swap a b).trans w) = inv3Set w ↔ a.1 ∈ occSet60Dual w)) ∧
    (∀ u w : Equiv.Perm (Fin n), occSet60Dual u = ∅ → inv3Set u = inv3Set w →
      inv2Set u ⊆ inv2Set w ∧ Relation.ReflTransGen Inv3Step w u) ∧
    (∀ w : Equiv.Perm (Fin n),
      ∃! u : Equiv.Perm (Fin n), occSet60Dual u = ∅ ∧ inv3Set u = inv3Set w) ∧
    (∀ u v : Equiv.Perm (Fin n), inv3Set u = inv3Set v ↔ Relation.EqvGen Inv3Step u v) ∧
    (∀ u v z : Equiv.Perm (Fin n),
      inv3Set u = inv3Set v → inv2Set u ⊆ inv2Set z → inv2Set z ⊆ inv2Set v →
        inv3Set z = inv3Set u) ∧
    (∀ u v : Equiv.Perm (Fin n), inv3Set u = inv3Set v →
      ∃ m : Equiv.Perm (Fin n), inv3Set m = inv3Set u ∧
        inv2Set m ⊆ inv2Set u ∧ inv2Set m ⊆ inv2Set v ∧
        ∀ z : Equiv.Perm (Fin n), inv3Set z = inv3Set u →
          inv2Set z ⊆ inv2Set u → inv2Set z ⊆ inv2Set v → inv2Set z ⊆ inv2Set m) ∧
    (3 ≤ n → ∃ u v : Equiv.Perm (Fin n), inv3Set u = ∅ ∧ inv3Set v = ∅ ∧
      ¬∃ z : Equiv.Perm (Fin n), inv3Set z = ∅ ∧
        inv2Set u ⊆ inv2Set z ∧ inv2Set v ⊆ inv2Set z) := by
  refine ⟨inv3Set_swap_adj_iff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u w hu h3
    refine ⟨inv2Set_subset_of_occ60_empty hu h3, ?_⟩
    rcases exists_reflTransGen_normal w with ⟨u', hu', hrt⟩
    have h3' : inv3Set u' = inv3Set u := (reflTransGen_inv3Set hrt).symm.trans h3.symm
    have heq : u' = u := perm_eq_of_inv2Set_eq (Set.Subset.antisymm
      (inv2Set_subset_of_occ60_empty hu' h3') (inv2Set_subset_of_occ60_empty hu h3'.symm))
    exact heq ▸ hrt
  · intro w
    rcases exists_reflTransGen_normal w with ⟨u, hu, hrt⟩
    refine ⟨u, ⟨hu, (reflTransGen_inv3Set hrt).symm⟩, ?_⟩
    rintro u' ⟨hu', h3'⟩
    have h3 : inv3Set u' = inv3Set u := h3'.trans (reflTransGen_inv3Set hrt)
    exact perm_eq_of_inv2Set_eq (Set.Subset.antisymm
      (inv2Set_subset_of_occ60_empty hu' h3) (inv2Set_subset_of_occ60_empty hu h3.symm))
  · intro u v
    refine ⟨fun h3 => ?_, eqvGen_inv3Set⟩
    rcases exists_reflTransGen_normal u with ⟨m, hm, hru⟩
    have h3m : inv3Set m = inv3Set v := (reflTransGen_inv3Set hru).symm.trans h3
    rcases exists_reflTransGen_normal v with ⟨m', hm', hrv⟩
    have hmm' : m' = m := perm_eq_of_inv2Set_eq (Set.Subset.antisymm
      (inv2Set_subset_of_occ60_empty hm' ((reflTransGen_inv3Set hrv).symm.trans h3m.symm))
      (inv2Set_subset_of_occ60_empty hm (h3m.trans (reflTransGen_inv3Set hrv))))
    have hrv' : Relation.ReflTransGen Inv3Step v m := hmm' ▸ hrv
    have toEqv : ∀ {x y : Equiv.Perm (Fin n)},
        Relation.ReflTransGen Inv3Step x y → Relation.EqvGen Inv3Step x y := by
      intro x y h
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hst ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hst)
    exact Relation.EqvGen.trans _ _ _ (toEqv hru) (Relation.EqvGen.symm _ _ (toEqv hrv'))
  · intro u v z huv huz hzv
    exact Set.Subset.antisymm (huv ▸ inv3Set_mono hzv) (inv3Set_mono huz)
  · intro u v huv
    rcases exists_reflTransGen_normal u with ⟨w0, hw0, hr0⟩
    have hw0u : inv2Set w0 ⊆ inv2Set u :=
      inv2Set_subset_of_occ60_empty hw0 (reflTransGen_inv3Set hr0).symm
    have hw0v : inv2Set w0 ⊆ inv2Set v :=
      inv2Set_subset_of_occ60_empty hw0 ((reflTransGen_inv3Set hr0).symm.trans huv)
    rcases inv2Set_exists_meet u v with ⟨m, hmu, hmv, hmax⟩
    have hw0m : inv2Set w0 ⊆ inv2Set m := hmax w0 hw0u hw0v
    have hm3 : inv3Set m = inv3Set u := Set.Subset.antisymm (inv3Set_mono hmu)
      ((reflTransGen_inv3Set hr0).symm ▸ inv3Set_mono hw0m)
    exact ⟨m, hm3, hmu, hmv, fun z _ hzu hzv => hmax z hzu hzv⟩
  · intro hn
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let u : Equiv.Perm (Fin n) := Equiv.swap i0 i1
    let v : Equiv.Perm (Fin n) := Equiv.swap i1 i2
    have h01 : i0 ≠ i1 := by intro h; simpa [i0, i1] using congrArg Fin.val h
    have h12 : i1 ≠ i2 := by intro h; simpa [i1, i2] using congrArg Fin.val h
    have h02 : i0 ≠ i2 := by intro h; simpa [i0, i2] using congrArg Fin.val h
    have hu3 : inv3Set u = ∅ := by
      ext ⟨a, b, c⟩
      simp only [u, inv3Set, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and,
        Equiv.symm_swap]
      intro hab hbc hcb hba
      have hfix : ∀ x : Fin n, 2 ≤ x.1 → Equiv.swap i0 i1 x = x := fun x hx =>
        Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; simp [i0] at hx)
          (by intro h; subst h; simp [i1] at hx)
      have hc2 : 2 ≤ c.1 := by rw [Fin.lt_def] at hab hbc; omega
      rw [hfix c hc2] at hcb
      by_cases hb2 : 2 ≤ b.1
      · rw [hfix b hb2, Fin.lt_def] at hcb; rw [Fin.lt_def] at hbc; omega
      · have hbv : (Equiv.swap i0 i1 b).1 < 2 := by
          have : b = i0 ∨ b = i1 := by
            rcases Nat.lt_trichotomy b.1 1 with h | h | h
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext h
            · omega
          rcases this with rfl | rfl <;> simp [i0, i1]
        rw [Fin.lt_def] at hcb; omega
    have hv3 : inv3Set v = ∅ := by
      ext ⟨a, b, c⟩
      simp only [v, inv3Set, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and,
        Equiv.symm_swap]
      intro hab hbc hcb hba
      have hfix3 : ∀ x : Fin n, 3 ≤ x.1 → Equiv.swap i1 i2 x = x := fun x hx =>
        Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; simp [i1] at hx)
          (by intro h; subst h; simp [i2] at hx)
      by_cases hc3 : 3 ≤ c.1
      · rw [hfix3 c hc3] at hcb
        by_cases hb3 : 3 ≤ b.1
        · rw [hfix3 b hb3, Fin.lt_def] at hcb; rw [Fin.lt_def] at hbc; omega
        · have hbv : (Equiv.swap i1 i2 b).1 < 3 := by
            by_cases hb1 : b = i1
            · subst b; simp [i2]
            · by_cases hb2 : b = i2
              · subst hb2; simp [i1]
              · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]; omega
          rw [Fin.lt_def] at hcb; omega
      · have ha0 : a = i0 := Fin.ext (by rw [Fin.lt_def] at hab hbc; dsimp [i0]; omega)
        have hb1 : b = i1 := Fin.ext (by rw [Fin.lt_def] at hab hbc; dsimp [i1]; omega)
        subst a; subst b
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02, Fin.lt_def] at hba
        change 2 < 0 at hba; omega
    refine ⟨u, v, hu3, hv3, ?_⟩
    rintro ⟨z, hz, huz, hvz⟩
    have h1 : (i0, i1) ∈ inv2Set z := huz ⟨by rw [Fin.lt_def]; change 0 < 1; omega,
      by simp [u, i0, i1, Fin.lt_def]⟩
    have h2 : (i1, i2) ∈ inv2Set z := hvz ⟨by rw [Fin.lt_def]; change 1 < 2; omega,
      by simp [v, i1, i2, Fin.lt_def]⟩
    have hmem : (i0, i1, i2) ∈ inv3Set z := ⟨h1.1, h2.1, h2.2, h1.2⟩
    rw [hz] at hmem
    exact hmem

private def flip3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

private lemma flip3_flip3 (x : Fin 3) : flip3 (flip3 x) = x := by
  fin_cases x <;> rfl

private def revRegion (R : Set (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3) :=
  {p | (flip3 p.1, p.2) ∈ R}

private def compRegion (R : Set (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3) :=
  {p | (p.1, flip3 p.2) ∈ R}

private def invRegion (R : Set (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3) :=
  {p | (p.2, p.1) ∈ R}

private lemma meshBox_rev {n : ℕ} {a b c : Fin n} (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    meshBox b.rev a.rev c.rev = flip3 (meshBox a b c) := by
  simp only [meshBox, Fin.rev_lt_rev]
  by_cases h1 : c < a
  · have h2 : ¬b < c := fun h => lt_asymm h1 (lt_trans hab h)
    have h3 : ¬a < c := not_lt_of_gt h1
    simp [h1, h2, h3, flip3]
  · by_cases h2 : c < b
    · have h3 : ¬b < c := not_lt_of_gt h2
      have h4 : a < c := lt_of_le_of_ne (not_lt.mp h1) hca.symm
      simp [h1, h2, h3, h4, flip3]
    · have h3 : b < c := lt_of_le_of_ne (not_lt.mp h2) hcb.symm
      simp [h1, h2, h3, flip3]

private lemma meshDistPoly_rev (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    meshDistPoly (!asc) (revRegion R) n = meshDistPoly asc R n := by
  unfold meshDistPoly
  let eRev : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun w => Fin.revPerm.trans w, invFun := fun w => Fin.revPerm.trans w,
      left_inv := fun w => by ext x; simp, right_inv := fun w => by ext x; simp }
  refine Fintype.sum_equiv eRev _ _ fun w => ?_
  congr 1
  refine Set.ncard_congr (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ ⟨hij, hval, hbox⟩
    have hw : ∀ x : Fin n, eRev w x = w x.rev := fun _ => rfl
    simp only [Set.mem_ofPred, IsMesh2Occ, hw, Fin.rev_rev, Fin.rev_lt_rev] at hij hval hbox ⊢
    refine ⟨hij, by cases asc <;> simpa using hval, fun k hki hkj => ?_⟩
    have hk1 : k.rev ≠ i := fun h => hkj (by simpa using congrArg Fin.rev h)
    have hk2 : k.rev ≠ j := fun h => hki (by simpa using congrArg Fin.rev h)
    have := hbox k.rev hk1 hk2
    have hmb : meshBox j.rev i.rev k = flip3 (meshBox i j k.rev) := by
      simpa using meshBox_rev hij hk1 hk2
    cases asc <;> simpa [revRegion, Fin.rev_rev, hmb, flip3_flip3] using this
  · rintro ⟨i1, j1⟩ ⟨i2, j2⟩ _ _ h
    simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨i, j⟩ hij
    refine ⟨(j.rev, i.rev), ?_, by simp⟩
    have hw : ∀ x : Fin n, eRev w x = w x.rev := fun _ => rfl
    rcases hij with ⟨hlt, hval, hbox⟩
    simp only [Set.mem_ofPred, IsMesh2Occ, hw, Fin.rev_lt_rev] at hlt hval hbox ⊢
    refine ⟨hlt, by cases asc <;> simpa using hval, fun k hkj hki => ?_⟩
    have hk1 : k.rev ≠ i := fun h => hki (by simpa using congrArg Fin.rev h)
    have hk2 : k.rev ≠ j := fun h => hkj (by simpa using congrArg Fin.rev h)
    have := hbox k.rev hk1 hk2
    have hmb' : meshBox j.rev i.rev k = flip3 (meshBox i j k.rev) := by
      simpa using meshBox_rev hlt hk1 hk2
    cases asc <;> simpa [revRegion, hmb', flip3_flip3] using this

private lemma meshDistPoly_comp (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    meshDistPoly (!asc) (compRegion R) n = meshDistPoly asc R n := by
  unfold meshDistPoly
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun w => w.trans Fin.revPerm
      invFun := fun w => w.trans Fin.revPerm
      left_inv := fun w => by ext x; simp
      right_inv := fun w => by ext x; simp }
  refine Fintype.sum_equiv e _ _ fun w => ?_
  congr 1
  have heq : {p : Fin n × Fin n | IsMesh2Occ (!asc) (compRegion R) (e w) p.1 p.2} =
      {p : Fin n × Fin n | IsMesh2Occ asc R w p.1 p.2} := by
    ext ⟨i, j⟩
    have hw : ∀ x : Fin n, e w x = (w x).rev := fun _ => rfl
    cases asc <;> simp only [Set.mem_ofPred, IsMesh2Occ, hw, Fin.rev_lt_rev, compRegion,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    · refine and_congr_right fun _ => and_congr_right fun hlt => forall_congr' fun k =>
        imp_congr_right fun hki => imp_congr_right fun hkj => ?_
      rw [meshBox_rev hlt (fun h => hkj (w.injective h)) (fun h => hki (w.injective h)),
        flip3_flip3]
    · refine and_congr_right fun _ => and_congr_right fun hlt => forall_congr' fun k =>
        imp_congr_right fun hki => imp_congr_right fun hkj => ?_
      rw [meshBox_rev hlt (fun h => hki (w.injective h)) (fun h => hkj (w.injective h)),
        flip3_flip3]
  have heq' : {p : Fin n × Fin n | IsMesh2Occ (!asc) (compRegion R) (e (e w)) p.1 p.2} =
      {p : Fin n × Fin n | IsMesh2Occ asc R (e w) p.1 p.2} := by
    ext ⟨i, j⟩
    have hw : ∀ x : Fin n, e (e w) x = (e w x).rev := fun _ => rfl
    cases asc <;> simp only [Set.mem_ofPred, IsMesh2Occ, hw, Fin.rev_lt_rev, compRegion,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    · refine and_congr_right fun _ => and_congr_right fun hlt => forall_congr' fun k =>
        imp_congr_right fun hki => imp_congr_right fun hkj => ?_
      rw [meshBox_rev hlt (fun h => hkj ((e w).injective h)) (fun h => hki ((e w).injective h)),
        flip3_flip3]
    · refine and_congr_right fun _ => and_congr_right fun hlt => forall_congr' fun k =>
        imp_congr_right fun hki => imp_congr_right fun hkj => ?_
      rw [meshBox_rev hlt (fun h => hki ((e w).injective h)) (fun h => hkj ((e w).injective h)),
        flip3_flip3]
  have heew : e (e w) = w := e.left_inv w
  rw [heew] at heq'; rw [heq']

private lemma meshDistPoly_inv (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    meshDistPoly true (invRegion R) n = meshDistPoly true R n := by
  unfold meshDistPoly
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun w => w.symm
      invFun := fun w => w.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun w => ?_
  congr 1
  refine Set.ncard_congr (fun p _ => (w p.1, w p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ ⟨hij, hval, hbox⟩
    simp only [Set.mem_ofPred, IsMesh2Occ, ↓reduceIte] at hval hbox ⊢
    have hew : ∀ x, e w x = w.symm x := fun _ => rfl
    simp only [hew, Equiv.symm_apply_apply]
    refine ⟨hval, hij, fun k hki hkj => ?_⟩
    have hk1 : w.symm k ≠ i := fun h => hki (by simpa using congrArg w h)
    have hk2 : w.symm k ≠ j := fun h => hkj (by simpa using congrArg w h)
    simpa [invRegion] using hbox (w.symm k) hk1 hk2
  · rintro ⟨i1, j1⟩ ⟨i2, j2⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (w.injective h.1) (w.injective h.2)
  · rintro ⟨a, b⟩ ⟨hab, hpos, hbox⟩
    refine ⟨(w.symm a, w.symm b), ?_, by simp⟩
    have hew : ∀ x, e w x = w.symm x := fun _ => rfl
    simp only [Set.mem_ofPred, IsMesh2Occ, ↓reduceIte, hew, Equiv.apply_symm_apply] at hpos hbox ⊢
    refine ⟨hpos, hab, fun k hka hkb => ?_⟩
    have hk1 : w k ≠ a := fun h => hka (by simpa using congrArg w.symm h)
    have hk2 : w k ≠ b := fun h => hkb (by simpa using congrArg w.symm h)
    simpa [invRegion] using hbox (w k) hk1 hk2

private lemma genMeshAvoidCount_eq_coeff_zero (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    genMeshAvoidCount asc R n = (meshDistPoly asc R n).coeff 0 := by
  classical
  unfold meshDistPoly genMeshAvoidCount
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  have hsum : (∑ w : Equiv.Perm (Fin n),
      if 0 = {p : Fin n × Fin n | IsMesh2Occ asc R w p.1 p.2}.ncard then (1 : ℕ) else 0) =
      (univ.filter fun w : Equiv.Perm (Fin n) => AvoidsMesh2 asc R w).card := by
    rw [card_filter]
    refine sum_congr rfl fun w _ => ?_
    have hiff : 0 = {p : Fin n × Fin n | IsMesh2Occ asc R w p.1 p.2}.ncard ↔
        AvoidsMesh2 asc R w := by
      rw [eq_comm, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h i j hij => h (i, j) hij, fun h ⟨i, j⟩ hij => h i j hij⟩
    by_cases hw : AvoidsMesh2 asc R w
    · simp [hw, hiff.mpr hw]
    · have hne : ¬(0 = {p : Fin n × Fin n | IsMesh2Occ asc R w p.1 p.2}.ncard) :=
        fun h => hw (hiff.mp h)
      simp [hw, hne]
  rw [hsum, Set.ncard_eq_toFinset_card']
  congr 1; ext w; simp

private lemma meshAvoidCount_eq_gen (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    meshAvoidCount R n = genMeshAvoidCount true R n := by
  unfold meshAvoidCount genMeshAvoidCount
  congr 1; ext w
  simp only [Set.mem_ofPred, AvoidsAscMesh2, AvoidsMesh2, IsMesh2Occ, ↓reduceIte]
  push Not; rfl

private def pat59Dual : Set (Fin 3 × Fin 3) :=
  {(0, 2), (1, 0), (1, 1), (1, 2), (2, 1)}

private def pat60Dual : Set (Fin 3 × Fin 3) :=
  {(0, 2), (1, 0), (1, 1), (1, 2), (2, 0)}

private lemma comp_inv_59 : compRegion (invRegion meshPattern59) = pat59Dual := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [compRegion, invRegion, meshPattern59, pat59Dual, flip3]

private lemma comp_inv_60 : compRegion (invRegion meshPattern60) = pat60Dual := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [compRegion, invRegion, meshPattern60, pat60Dual, flip3]

private lemma meshDistPoly_59_eq_dual (n : ℕ) :
    meshDistPoly true meshPattern59 n = meshDistPoly false pat59Dual n := by
  rw [← comp_inv_59]
  exact ((meshDistPoly_comp true (invRegion meshPattern59) n).trans
    (meshDistPoly_inv meshPattern59 n)).symm

private lemma meshDistPoly_60_eq_dual (n : ℕ) :
    meshDistPoly true meshPattern60 n = meshDistPoly false pat60Dual n := by
  rw [← comp_inv_60]
  exact ((meshDistPoly_comp true (invRegion meshPattern60) n).trans
    (meshDistPoly_inv meshPattern60 n)).symm

private lemma isMesh2Occ_pat60Dual_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    IsMesh2Occ false pat60Dual w a b ↔ b.1 = a.1 + 1 ∧ a.1 ∈ occSet60Dual w := by
  constructor
  · rintro ⟨hab, hba, hbox⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hba hbox
    have hadj : b.1 = a.1 + 1 := by
      by_contra hne
      have hlt : a.1 + 1 < b.1 := by rw [Fin.lt_def] at hab; omega
      let mid : Fin n := ⟨a.1 + 1, lt_trans hlt b.2⟩
      have hma : mid ≠ a := fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega
      have hmb : mid ≠ b := fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega
      have hmx : meshBox a b mid = 1 := by
        simp only [meshBox]
        have h1 : ¬mid < a := by rw [Fin.lt_def]; dsimp [mid]; omega
        have h2 : mid < b := hlt
        simp [h1, h2]
      have := hbox mid hma hmb
      rw [hmx] at this
      rcases (show ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 from fun z => by fin_cases z <;> simp)
        (meshBox (w b) (w a) (w mid)) with hz | hz | hz <;> simp [hz, pat60Dual] at this
    refine ⟨hadj, (mem_occSet60Dual_iff w a b hadj).mpr ⟨hba, fun k hka => ?_, fun k hbk => ?_⟩⟩
    · by_contra hge
      have hka' : k ≠ a := ne_of_lt hka
      have hkb' : k ≠ b := ne_of_lt (lt_trans hka hab)
      have hlt : w a < w k := lt_of_le_of_ne (not_lt.mp hge) (fun h => hka' (w.injective h).symm)
      have h1 : meshBox a b k = 0 := by simp [meshBox, hka]
      have h2 : meshBox (w b) (w a) (w k) = 2 := by
        simp [meshBox, not_lt_of_gt (lt_trans hba hlt), not_lt_of_gt hlt]
      exact hbox k hka' hkb' (by simp [h1, h2, pat60Dual])
    · by_contra hge
      have hkb' : k ≠ b := ne_of_gt hbk
      have hka' : k ≠ a := ne_of_gt (lt_trans hab hbk)
      have hlt : w k < w b := lt_of_le_of_ne (not_lt.mp hge) (fun h => hkb' (w.injective h))
      have h1 : meshBox a b k = 2 := by
        simp [meshBox, not_lt_of_gt (lt_trans hab hbk), not_lt_of_gt hbk]
      have h2 : meshBox (w b) (w a) (w k) = 0 := by simp [meshBox, hlt]
      exact hbox k hka' hkb' (by simp [h1, h2, pat60Dual])
  · rintro ⟨hadj, hocc⟩
    rcases (mem_occSet60Dual_iff w a b hadj).mp hocc with ⟨hba, hl, hr⟩
    have hab : a < b := by rw [Fin.lt_def]; omega
    refine ⟨hab, by simpa using hba, fun k hka hkb => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hka with hlt | hgt
    · have h1 : meshBox a b k = 0 := by simp [meshBox, hlt]
      have hwk : w k < w a := hl k hlt
      rw [h1]
      by_cases hwb : w k < w b
      · simp [meshBox, hwb, pat60Dual]
      · simp [meshBox, hwb, hwk, pat60Dual]
    · have hbk : b < k := by
        have : k.1 ≠ b.1 := fun h => hkb (Fin.ext h)
        rw [Fin.lt_def] at hgt ⊢; omega
      have h1 : meshBox a b k = 2 := by
        simp [meshBox, not_lt_of_gt (lt_trans hab hbk), not_lt_of_gt hbk]
      have hwk : w b < w k := hr k hbk
      rw [h1]
      by_cases hwa : w k < w a
      · simp [meshBox, not_lt_of_gt hwk, hwa, pat60Dual]
      · simp [meshBox, not_lt_of_gt hwk, hwa, pat60Dual]

private lemma isMesh2Occ_pat59Dual_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    IsMesh2Occ false pat59Dual w a b ↔ b.1 = a.1 + 1 ∧ a.1 ∈ occSet59Dual w := by
  constructor
  · rintro ⟨hab, hba, hbox⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hba hbox
    have hadj : b.1 = a.1 + 1 := by
      by_contra hne
      have hlt : a.1 + 1 < b.1 := by rw [Fin.lt_def] at hab; omega
      let mid : Fin n := ⟨a.1 + 1, lt_trans hlt b.2⟩
      have hma : mid ≠ a := fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega
      have hmb : mid ≠ b := fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega
      have hmx : meshBox a b mid = 1 := by
        simp only [meshBox]
        have h1 : ¬mid < a := by rw [Fin.lt_def]; dsimp [mid]; omega
        have h2 : mid < b := hlt
        simp [h1, h2]
      have := hbox mid hma hmb
      rw [hmx] at this
      rcases (show ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 from fun z => by fin_cases z <;> simp)
        (meshBox (w b) (w a) (w mid)) with hz | hz | hz <;> simp [hz, pat59Dual] at this
    refine ⟨hadj, (mem_occSet59Dual_iff w a b hadj).mpr
      ⟨hba, fun k hka => ?_, fun k hbk hmid => ?_⟩⟩
    · by_contra hge
      have hka' : k ≠ a := ne_of_lt hka
      have hkb' : k ≠ b := ne_of_lt (lt_trans hka hab)
      have hlt : w a < w k := lt_of_le_of_ne (not_lt.mp hge) (fun h => hka' (w.injective h).symm)
      have h1 : meshBox a b k = 0 := by simp [meshBox, hka]
      have h2 : meshBox (w b) (w a) (w k) = 2 := by
        simp [meshBox, not_lt_of_gt (lt_trans hba hlt), not_lt_of_gt hlt]
      exact hbox k hka' hkb' (by simp [h1, h2, pat59Dual])
    · have hkb' : k ≠ b := ne_of_gt hbk
      have hka' : k ≠ a := ne_of_gt (lt_trans hab hbk)
      have h1 : meshBox a b k = 2 := by
        simp [meshBox, not_lt_of_gt (lt_trans hab hbk), not_lt_of_gt hbk]
      have h2 : meshBox (w b) (w a) (w k) = 1 := by
        simp [meshBox, not_lt_of_gt hmid.1, hmid.2]
      exact hbox k hka' hkb' (by simp [h1, h2, pat59Dual])
  · rintro ⟨hadj, hocc⟩
    rcases (mem_occSet59Dual_iff w a b hadj).mp hocc with ⟨hba, hl, hr⟩
    have hab : a < b := by rw [Fin.lt_def]; omega
    refine ⟨hab, by simpa using hba, fun k hka hkb => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hka with hlt | hgt
    · have h1 : meshBox a b k = 0 := by simp [meshBox, hlt]
      have hwk : w k < w a := hl k hlt
      rw [h1]
      by_cases hwb : w k < w b
      · simp [meshBox, hwb, pat59Dual]
      · simp [meshBox, hwb, hwk, pat59Dual]
    · have hbk : b < k := by
        have : k.1 ≠ b.1 := fun h => hkb (Fin.ext h)
        rw [Fin.lt_def] at hgt ⊢; omega
      have h1 : meshBox a b k = 2 := by
        simp [meshBox, not_lt_of_gt (lt_trans hab hbk), not_lt_of_gt hbk]
      rw [h1]
      by_cases hwb : w k < w b
      · simp [meshBox, hwb, pat59Dual]
      · have hwb' : w b < w k := lt_of_le_of_ne (not_lt.mp hwb)
          (fun h => (ne_of_gt hbk) (w.injective h.symm))
        have hnwa : ¬w k < w a := fun hwa => hr k hbk ⟨hwb', hwa⟩
        simp [meshBox, hwb, hnwa, pat59Dual]

private lemma ncard_occ_pat60Dual {n : ℕ} (w : Equiv.Perm (Fin n)) :
    {p : Fin n × Fin n | IsMesh2Occ false pat60Dual w p.1 p.2}.ncard = (occSet60Dual w).ncard := by
  refine Set.ncard_congr (fun p _ => p.1.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; exact ((isMesh2Occ_pat60Dual_iff w a b).mp hp).2
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2 heq
    have h1' := ((isMesh2Occ_pat60Dual_iff w a1 b1).mp h1).1
    have h2' := ((isMesh2Occ_pat60Dual_iff w a2 b2).mp h2).1
    have h12 : a1.1 = a2.1 := heq
    exact Prod.ext (Fin.ext h12) (Fin.ext (h1'.trans ((congrArg (· + 1) h12).trans h2'.symm)))
  · intro i hi
    have hi1 : i + 1 < n := hi.1
    exact ⟨(⟨i, Nat.lt_of_succ_lt hi1⟩, ⟨i + 1, hi1⟩),
      (isMesh2Occ_pat60Dual_iff w _ _).mpr ⟨rfl, hi⟩, rfl⟩

private lemma ncard_occ_pat59Dual {n : ℕ} (w : Equiv.Perm (Fin n)) :
    {p : Fin n × Fin n | IsMesh2Occ false pat59Dual w p.1 p.2}.ncard = (occSet59Dual w).ncard := by
  refine Set.ncard_congr (fun p _ => p.1.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; exact ((isMesh2Occ_pat59Dual_iff w a b).mp hp).2
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2 heq
    have h1' := ((isMesh2Occ_pat59Dual_iff w a1 b1).mp h1).1
    have h2' := ((isMesh2Occ_pat59Dual_iff w a2 b2).mp h2).1
    have h12 : a1.1 = a2.1 := heq
    exact Prod.ext (Fin.ext h12) (Fin.ext (h1'.trans ((congrArg (· + 1) h12).trans h2'.symm)))
  · intro i hi
    have hi1 : i + 1 < n := hi.1
    exact ⟨(⟨i, Nat.lt_of_succ_lt hi1⟩, ⟨i + 1, hi1⟩),
      (isMesh2Occ_pat59Dual_iff w _ _).mpr ⟨rfl, hi⟩, rfl⟩

/-- Order-reversing involution on a finset `V <= Fin n`, fixing every element outside `V`. -/
private noncomputable def revFinsetFun {n : ℕ} (V : Finset (Fin n)) (x : Fin n) : Fin n :=
  if hx : x ∈ V then
    (V.orderIsoOfFin rfl) (((V.orderIsoOfFin rfl).symm ⟨x, hx⟩).rev)
  else x

private lemma revFinsetFun_mem {n : ℕ} (V : Finset (Fin n)) {x : Fin n} (hx : x ∈ V) :
    revFinsetFun V x ∈ V := by
  simp [revFinsetFun, hx]

private lemma revFinsetFun_of_notMem {n : ℕ} (V : Finset (Fin n)) {x : Fin n} (hx : x ∉ V) :
    revFinsetFun V x = x := by
  simp [revFinsetFun, hx]

private lemma revFinsetFun_invol {n : ℕ} (V : Finset (Fin n)) (x : Fin n) :
    revFinsetFun V (revFinsetFun V x) = x := by
  by_cases hx : x ∈ V
  · have hx' : revFinsetFun V x ∈ V := revFinsetFun_mem V hx
    have hsub : (⟨revFinsetFun V x, hx'⟩ : V) =
        (V.orderIsoOfFin rfl) (((V.orderIsoOfFin rfl).symm ⟨x, hx⟩).rev) := by
      apply Subtype.ext; simp [revFinsetFun, hx]
    have hrw : revFinsetFun V (revFinsetFun V x) =
        ((V.orderIsoOfFin rfl) (((V.orderIsoOfFin rfl).symm ⟨revFinsetFun V x, hx'⟩).rev)).1 :=
      dif_pos hx'
    rw [hrw, hsub, OrderIso.symm_apply_apply, Fin.rev_rev, OrderIso.apply_symm_apply]
  · simp [revFinsetFun, hx]

private lemma revFinsetFun_lt_iff {n : ℕ} (V : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ V) (hy : y ∈ V) :
    revFinsetFun V x < revFinsetFun V y ↔ y < x := by
  simp only [revFinsetFun, hx, hy, ↓reduceDIte]
  set e := V.orderIsoOfFin rfl
  exact Subtype.coe_lt_coe.trans (e.lt_iff_lt.trans
    (Fin.rev_lt_rev.trans (e.symm.lt_iff_lt.trans Subtype.mk_lt_mk)))

private noncomputable def revFinsetPerm {n : ℕ} (V : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  { toFun := revFinsetFun V
    invFun := revFinsetFun V
    left_inv := revFinsetFun_invol V
    right_inv := revFinsetFun_invol V }

/-- Reverse the relative value order of all entries `w k` with `i < k.1` and `(w k).1 < M`. -/
private noncomputable def suffixValSet {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) :
    Finset (Fin n) :=
  (univ.filter fun k : Fin n => i < k.1 ∧ (w k).1 < M).image w

private noncomputable def revSuffix {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  w.trans (revFinsetPerm (suffixValSet i M w))

private lemma mem_suffixValSet_iff {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) (k : Fin n) :
    w k ∈ suffixValSet i M w ↔ i < k.1 ∧ (w k).1 < M := by
  simp only [suffixValSet, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨k', hk', heq⟩ => w.injective heq ▸ hk', fun hk => ⟨k, hk, rfl⟩⟩

private lemma revSuffix_fix_le {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) {k : Fin n}
    (hk : k.1 ≤ i) : revSuffix i M w k = w k := by
  change revFinsetFun (suffixValSet i M w) (w k) = w k
  refine revFinsetFun_of_notMem _ ?_
  rw [mem_suffixValSet_iff]; omega

private lemma revSuffix_fix_ge {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) {k : Fin n}
    (hk : M ≤ (w k).1) : revSuffix i M w k = w k := by
  change revFinsetFun (suffixValSet i M w) (w k) = w k
  refine revFinsetFun_of_notMem _ ?_
  rw [mem_suffixValSet_iff]; omega

private lemma revSuffix_lt_M_iff {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) {k : Fin n}
    (hk : i < k.1) : (revSuffix i M w k).1 < M ↔ (w k).1 < M := by
  by_cases hlt : (w k).1 < M
  · have hmem : w k ∈ suffixValSet i M w := (mem_suffixValSet_iff i M w k).mpr ⟨hk, hlt⟩
    have hmem' : revSuffix i M w k ∈ suffixValSet i M w := revFinsetFun_mem _ hmem
    simp only [suffixValSet, mem_image, mem_filter, mem_univ, true_and] at hmem'
    rcases hmem' with ⟨k', ⟨_, hk'M⟩, heq⟩
    have hval : (revSuffix i M w k).1 = (w k').1 := congrArg Fin.val heq.symm
    exact ⟨fun _ => hlt, fun _ => by omega⟩
  · rw [revSuffix_fix_ge i M w (not_lt.mp hlt)]

private lemma suffixValSet_revSuffix {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) :
    suffixValSet i M (revSuffix i M w) = suffixValSet i M w := by
  ext y
  simp only [suffixValSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, ⟨hki, hkM⟩, rfl⟩
    have hkM' : (w k).1 < M := (revSuffix_lt_M_iff i M w hki).mp hkM
    have hmem : revSuffix i M w k ∈ suffixValSet i M w :=
      revFinsetFun_mem _ ((mem_suffixValSet_iff i M w k).mpr ⟨hki, hkM'⟩)
    simpa [suffixValSet] using hmem
  · rintro ⟨k, ⟨hki, hkM⟩, rfl⟩
    have hmem : w k ∈ suffixValSet i M w := (mem_suffixValSet_iff i M w k).mpr ⟨hki, hkM⟩
    have hmem' : revFinsetFun (suffixValSet i M w) (w k) ∈ suffixValSet i M w :=
      revFinsetFun_mem _ hmem
    simp only [suffixValSet, mem_image, mem_filter, mem_univ, true_and] at hmem'
    rcases hmem' with ⟨k', ⟨hk'i, hk'M⟩, heq⟩
    refine ⟨k', ⟨hk'i, (revSuffix_lt_M_iff i M w hk'i).mpr hk'M⟩, ?_⟩
    have hrev : revSuffix i M w k' = revFinsetFun (suffixValSet i M w) (w k') := rfl
    rw [hrev, heq]; exact revFinsetFun_invol (suffixValSet i M w) (w k)

private lemma revSuffix_invol {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) :
    revSuffix i M (revSuffix i M w) = w := by
  ext k
  have h1 : revSuffix i M (revSuffix i M w) k =
      revFinsetFun (suffixValSet i M (revSuffix i M w)) (revSuffix i M w k) := rfl
  have h2 : revSuffix i M w k = revFinsetFun (suffixValSet i M w) (w k) := rfl
  rw [h1, suffixValSet_revSuffix, h2, revFinsetFun_invol]

private lemma revSuffix_suffix_image {n : ℕ} (i M j : ℕ) (w : Equiv.Perm (Fin n)) (hji : j ≤ i) :
    (univ.filter fun k : Fin n => j < k.1).image (revSuffix i M w) =
      (univ.filter fun k : Fin n => j < k.1).image w := by
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hkj, rfl⟩
    by_cases hmem : w k ∈ suffixValSet i M w
    · have hmem' : revSuffix i M w k ∈ suffixValSet i M w := revFinsetFun_mem _ hmem
      simp only [suffixValSet, mem_image, mem_filter, mem_univ, true_and] at hmem'
      rcases hmem' with ⟨k', ⟨hk'i, _⟩, heq⟩
      exact ⟨k', by omega, heq⟩
    · refine ⟨k, hkj, ?_⟩
      exact (revFinsetFun_of_notMem (suffixValSet i M w) hmem).symm
  · rintro ⟨k, hkj, rfl⟩
    by_cases hmem : w k ∈ suffixValSet i M w
    · have hmem' : revFinsetFun (suffixValSet i M w) (w k) ∈ suffixValSet i M w :=
        revFinsetFun_mem _ hmem
      simp only [suffixValSet, mem_image, mem_filter, mem_univ, true_and] at hmem'
      rcases hmem' with ⟨k', ⟨hk'i, _⟩, heq⟩
      refine ⟨k', by omega, ?_⟩
      exact (congrArg (revFinsetFun (suffixValSet i M w)) heq).trans (revFinsetFun_invol _ _)
    · refine ⟨k, hkj, ?_⟩
      exact revFinsetFun_of_notMem (suffixValSet i M w) hmem

private def prefBound {n : ℕ} (m : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun k : Fin n => k.1 < m).sup fun k => (w k).1 + 1

private lemma lt_prefBound_iff {n : ℕ} (m : ℕ) (w : Equiv.Perm (Fin n)) (v : ℕ) :
    v < prefBound m w ↔ ∃ k : Fin n, k.1 < m ∧ v ≤ (w k).1 := by
  unfold prefBound
  rw [Finset.lt_sup_iff]
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨k, hk, hv⟩ => ⟨k, hk, by omega⟩, fun ⟨k, hk, hv⟩ => ⟨k, hk, by omega⟩⟩

private lemma isLRMax_iff_prefBound {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) :
    (∀ k : Fin n, k < a → w k < w a) ↔ prefBound a.1 w ≤ (w a).1 := by
  constructor
  · intro h
    unfold prefBound
    refine Finset.sup_le fun k hk => ?_
    have hlt := h k ((mem_filter.mp hk).2)
    rw [Fin.lt_def] at hlt; omega
  · intro h k hka
    have hle : (w k).1 + 1 ≤ prefBound a.1 w :=
      Finset.le_sup (f := fun j : Fin n => (w j).1 + 1) (mem_filter.mpr ⟨mem_univ k, hka⟩)
    rw [Fin.lt_def]; omega

private noncomputable def psiStep {n : ℕ} (i : ℕ) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if hi : i < n then
    let a : Fin n := ⟨i, hi⟩
    if prefBound i w ≤ (w a).1 then
      revSuffix i (w a).1 (revSuffix i (prefBound i w) w)
    else w
  else w

private noncomputable def psiStepInv {n : ℕ} (i : ℕ) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if hi : i < n then
    let a : Fin n := ⟨i, hi⟩
    if prefBound i w ≤ (w a).1 then
      revSuffix i (prefBound i w) (revSuffix i (w a).1 w)
    else w
  else w

private lemma prefBound_revSuffix {n : ℕ} (i M : ℕ) (w : Equiv.Perm (Fin n)) :
    prefBound i (revSuffix i M w) = prefBound i w := by
  unfold prefBound
  refine Finset.sup_congr rfl fun k hk => ?_
  have hki : k.1 < i := (mem_filter.mp hk).2
  rw [revSuffix_fix_le i M w (le_of_lt hki)]

private noncomputable def psiStepEquiv (n i : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  { toFun := psiStep i
    invFun := psiStepInv i
    left_inv := fun w => by
      unfold psiStep psiStepInv
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        by_cases hlr : prefBound i w ≤ (w ⟨i, hi⟩).1
        · set w1 := revSuffix i (prefBound i w) w
          set w2 := revSuffix i (w ⟨i, hi⟩).1 w1
          have hpb : prefBound i w2 = prefBound i w := by
            simp [w2, w1, prefBound_revSuffix]
          have hwa : w2 ⟨i, hi⟩ = w ⟨i, hi⟩ := by
            simp [w2, w1, revSuffix_fix_le]
          simp only [hlr, ↓reduceIte, hpb, hwa]
          change revSuffix i (prefBound i w) (revSuffix i (w ⟨i, hi⟩).1 w2) = w
          simp [w2, w1, revSuffix_invol]
        · simp [hlr]
      · simp [hi]
    right_inv := fun w => by
      unfold psiStep psiStepInv
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]
        by_cases hlr : prefBound i w ≤ (w ⟨i, hi⟩).1
        · set w1 := revSuffix i (w ⟨i, hi⟩).1 w
          set w2 := revSuffix i (prefBound i w) w1
          have hpb : prefBound i w2 = prefBound i w := by
            simp [w2, w1, prefBound_revSuffix]
          have hwa : w2 ⟨i, hi⟩ = w ⟨i, hi⟩ := by
            simp [w2, w1, revSuffix_fix_le]
          simp only [hlr, ↓reduceIte, hpb, hwa]
          change revSuffix i (w ⟨i, hi⟩).1 (revSuffix i (prefBound i w) w2) = w
          simp [w2, w1, revSuffix_invol]
        · simp [hlr]
      · simp [hi] }

private noncomputable def psiPrefEquiv (n : ℕ) : ℕ → Equiv.Perm (Equiv.Perm (Fin n))
  | 0 => Equiv.refl _
  | m + 1 => (psiPrefEquiv n m).trans (psiStepEquiv n m)

private lemma psiStep_fix_le {n : ℕ} (i : ℕ) (w : Equiv.Perm (Fin n)) {k : Fin n}
    (hk : k.1 ≤ i) : psiStep i w k = w k := by
  unfold psiStep
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]
    split_ifs
    · rw [revSuffix_fix_le _ _ _ hk, revSuffix_fix_le _ _ _ hk]
    · rfl
  · simp [hi]

private lemma psiStep_suffix_image {n : ℕ} (i j : ℕ) (w : Equiv.Perm (Fin n)) (hji : j ≤ i) :
    (univ.filter fun k : Fin n => j < k.1).image (psiStep i w) =
      (univ.filter fun k : Fin n => j < k.1).image w := by
  unfold psiStep
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]
    split_ifs
    · rw [revSuffix_suffix_image _ _ _ _ hji, revSuffix_suffix_image _ _ _ _ hji]
    · rfl
  · simp [hi]

/-- Joint inductive invariant of the iterated suffix value-order-reversal bijection `Psi_n`. -/
private lemma psiPref_invariant {n : ℕ} (m : ℕ) (hm : m ≤ n) (w : Equiv.Perm (Fin n)) :
    let wm := psiPrefEquiv n m w
    let P := prefBound m w
    prefBound m wm = P ∧
    (∀ k : Fin n, k.1 < m → ((∀ j : Fin n, j < k → wm j < wm k) ↔
      (∀ j : Fin n, j < k → w j < w k))) ∧
    (∀ k : Fin n, k.1 < m → (∀ j : Fin n, j < k → w j < w k) → wm k = w k) ∧
    (∀ k : Fin n, m ≤ k.1 → P ≤ (w k).1 → wm k = w k) ∧
    (∀ k : Fin n, m ≤ k.1 → ((wm k).1 + 1 < P ↔ (w k).1 + 1 < P)) ∧
    (∀ k1 k2 : Fin n, m ≤ k1.1 → m ≤ k2.1 →
      (w k1).1 + 1 < P → (w k2).1 + 1 < P → (wm k1 < wm k2 ↔ w k2 < w k1)) ∧
    (∀ i : ℕ, i + 1 < m → (i ∈ occSet59Dual wm ↔ i ∈ occSet60Dual w)) := by
  induction m with
  | zero =>
    have hP : prefBound 0 w = 0 := by
      unfold prefBound
      have : (univ.filter fun k : Fin n => k.1 < 0) = ∅ := by ext k; simp
      rw [this]; rfl
    refine ⟨rfl, fun k hk => by omega, fun k hk => by omega,
      fun k _ _ => rfl, fun k _ => by simp [hP],
      fun k1 _ _ _ h1 => by simp [hP] at h1, fun i hi => by omega⟩
  | succ m ih =>
    have hm_lt : m < n := hm
    rcases ih (le_of_lt hm_lt) with ⟨hpb, hlrm, hlrv, hfix, hltP, hrev, hocc⟩
    set wm := psiPrefEquiv n m w
    set P := prefBound m w
    let a : Fin n := ⟨m, hm_lt⟩
    have hnext : psiPrefEquiv n (m + 1) w = psiStep m wm := rfl
    have hpb_succ : ∀ u : Equiv.Perm (Fin n),
        prefBound (m + 1) u = max (prefBound m u) ((u a).1 + 1) := by
      intro u
      unfold prefBound
      have hfilt : (univ.filter fun k : Fin n => k.1 < m + 1) =
          insert a (univ.filter fun k : Fin n => k.1 < m) := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hk
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr h
        · intro h; rcases h with rfl | hk
          · exact Nat.lt_succ_self m
          · omega
      rw [hfilt, Finset.sup_insert, max_comm]
    have hstep_le : ∀ k : Fin n, k.1 ≤ m → psiStep m wm k = wm k :=
      fun k hk => psiStep_fix_le m wm hk
    by_cases hlr : P ≤ (w a).1
    · have hwma : wm a = w a := hfix a le_rfl hlr
      have hlr_wm : prefBound m wm ≤ (wm a).1 := by rw [hpb, hwma]; exact hlr
      have hP' : prefBound (m + 1) w = (w a).1 + 1 := by
        rw [hpb_succ]; change max P ((w a).1 + 1) = (w a).1 + 1; omega
      have hlt_P0 : ∀ k : Fin n, m < k.1 → ((w k).1 < P ↔ (w k).1 + 1 < P) := by
        intro k hkm
        constructor
        · intro hk
          rcases (lt_prefBound_iff m w (w k).1).mp hk with ⟨j, hjm, hjk⟩
          have hne : (w k).1 ≠ (w j).1 := fun h =>
            (show k ≠ j from fun e => by subst e; omega) (w.injective (Fin.ext h))
          have : (w k).1 + 1 ≤ (w j).1 := by omega
          exact (lt_prefBound_iff m w ((w k).1 + 1)).mpr ⟨j, hjm, this⟩
        · intro hk; omega
      have hlt_P0_wm : ∀ k : Fin n, m < k.1 → ((wm k).1 < P ↔ (w k).1 < P) := by
        intro k hkm
        by_cases h1 : (w k).1 + 1 < P
        · have h1' : (wm k).1 + 1 < P := (hltP k (le_of_lt hkm)).mpr h1
          omega
        · have hge : P ≤ (w k).1 := by
            by_contra hlt; exact h1 ((hlt_P0 k hkm).mp (Nat.lt_of_not_le hlt))
          rw [hfix k (le_of_lt hkm) hge]
      set u1 := revSuffix m P wm
      have hu1_ord : ∀ k1 k2 : Fin n, m < k1.1 → m < k2.1 →
          (w k1).1 < (w a).1 → (w k2).1 < (w a).1 → (u1 k1 < u1 k2 ↔ w k1 < w k2) := by
        intro k1 k2 hk1 hk2 h1a h2a
        have hu1_lt : ∀ k : Fin n, m < k.1 → ((u1 k).1 < P ↔ (w k).1 < P) := fun k hk =>
          (revSuffix_lt_M_iff m P wm hk).trans (hlt_P0_wm k hk)
        by_cases h1P : (w k1).1 < P <;> by_cases h2P : (w k2).1 < P
        · have hm1 : wm k1 ∈ suffixValSet m P wm :=
            (mem_suffixValSet_iff m P wm k1).mpr ⟨hk1, (hlt_P0_wm k1 hk1).mpr h1P⟩
          have hm2 : wm k2 ∈ suffixValSet m P wm :=
            (mem_suffixValSet_iff m P wm k2).mpr ⟨hk2, (hlt_P0_wm k2 hk2).mpr h2P⟩
          change revFinsetFun _ (wm k1) < revFinsetFun _ (wm k2) ↔ w k1 < w k2
          rw [revFinsetFun_lt_iff _ hm1 hm2]
          exact hrev k2 k1 (le_of_lt hk2) (le_of_lt hk1)
            ((hlt_P0 k2 hk2).mp h2P) ((hlt_P0 k1 hk1).mp h1P)
        · have hu11 : (u1 k1).1 < P := (hu1_lt k1 hk1).mpr h1P
          have hu12 : P ≤ (u1 k2).1 := not_lt.mp (mt (hu1_lt k2 hk2).mp h2P)
          rw [Fin.lt_def, Fin.lt_def]; omega
        · have hu11 : P ≤ (u1 k1).1 := not_lt.mp (mt (hu1_lt k1 hk1).mp h1P)
          have hu12 : (u1 k2).1 < P := (hu1_lt k2 hk2).mpr h2P
          rw [Fin.lt_def, Fin.lt_def]; omega
        · have hge1 : P ≤ (w k1).1 := not_lt.mp h1P
          have hge2 : P ≤ (w k2).1 := not_lt.mp h2P
          have hw1 : wm k1 = w k1 := hfix k1 (le_of_lt hk1) hge1
          have hw2 : wm k2 = w k2 := hfix k2 (le_of_lt hk2) hge2
          have hu1_eq : u1 k1 = w k1 := (revSuffix_fix_ge m P wm (by omega)).trans hw1
          have hu2_eq : u1 k2 = w k2 := (revSuffix_fix_ge m P wm (by omega)).trans hw2
          rw [hu1_eq, hu2_eq]
      have hu1_lt_wa : ∀ k : Fin n, m < k.1 → ((u1 k).1 < (w a).1 ↔ (w k).1 < (w a).1) := by
        intro k hk
        by_cases hkP : (w k).1 < P
        · have hu1P : (u1 k).1 < P :=
            ((revSuffix_lt_M_iff m P wm hk).trans (hlt_P0_wm k hk)).mpr hkP
          omega
        · have hge : P ≤ (w k).1 := not_lt.mp hkP
          have hw1 : wm k = w k := hfix k (le_of_lt hk) hge
          have hu1_eq : u1 k = w k := (revSuffix_fix_ge m P wm (by omega)).trans hw1
          rw [hu1_eq]
      have hu1_fix_ge : ∀ k : Fin n, m < k.1 → (w a).1 ≤ (w k).1 → u1 k = w k := by
        intro k hk hge
        have hw1 : wm k = w k := hfix k (le_of_lt hk) (le_trans hlr hge)
        exact (revSuffix_fix_ge m P wm (by omega)).trans hw1
      set u2 := revSuffix m (w a).1 u1
      have hwm1_eq : psiStep m wm = u2 := by
        unfold psiStep
        rw [dif_pos hm_lt, if_pos hlr_wm]
        change revSuffix m (wm a).1 (revSuffix m (prefBound m wm) wm) = u2
        rw [hpb, hwma]
      rw [hnext, hwm1_eq]
      have hu2_le : ∀ k : Fin n, k.1 ≤ m → u2 k = wm k := fun k hk => by
        rw [← hwm1_eq]; exact hstep_le k hk
      have hu2_lt_wa : ∀ k : Fin n, m < k.1 → ((u2 k).1 < (w a).1 ↔ (w k).1 < (w a).1) :=
        fun k hk => (revSuffix_lt_M_iff m (w a).1 u1 hk).trans (hu1_lt_wa k hk)
      have hu2_rev : ∀ k1 k2 : Fin n, m < k1.1 → m < k2.1 →
          (w k1).1 < (w a).1 → (w k2).1 < (w a).1 → (u2 k1 < u2 k2 ↔ w k2 < w k1) := by
        intro k1 k2 hk1 hk2 h1 h2
        have hm1 : u1 k1 ∈ suffixValSet m (w a).1 u1 :=
          (mem_suffixValSet_iff m (w a).1 u1 k1).mpr ⟨hk1, (hu1_lt_wa k1 hk1).mpr h1⟩
        have hm2 : u1 k2 ∈ suffixValSet m (w a).1 u1 :=
          (mem_suffixValSet_iff m (w a).1 u1 k2).mpr ⟨hk2, (hu1_lt_wa k2 hk2).mpr h2⟩
        change revFinsetFun _ (u1 k1) < revFinsetFun _ (u1 k2) ↔ w k2 < w k1
        rw [revFinsetFun_lt_iff _ hm1 hm2]
        exact hu1_ord k2 k1 hk2 hk1 h2 h1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpb_succ, hP']
        have h1 : prefBound m u2 = P := by
          rw [← hpb]; unfold prefBound
          exact Finset.sup_congr rfl fun k hk =>
            by rw [hu2_le k (le_of_lt (mem_filter.mp hk).2)]
        rw [h1, hu2_le a le_rfl, hwma]; omega
      · intro k hkm
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with hk_eq | hlt
        · have hka : k = a := Fin.ext hk_eq; subst k
          rw [isLRMax_iff_prefBound, isLRMax_iff_prefBound, hu2_le a le_rfl, hwma]
          have h1 : prefBound a.1 u2 = P := by
            change prefBound m u2 = P; rw [← hpb]; unfold prefBound
            exact Finset.sup_congr rfl fun j hj =>
              by rw [hu2_le j (le_of_lt (mem_filter.mp hj).2)]
          rw [h1]
        · have h1 : (∀ j : Fin n, j < k → u2 j < u2 k) ↔ (∀ j : Fin n, j < k → wm j < wm k) :=
            forall_congr' fun j => imp_congr_right fun hjk => by
              rw [hu2_le j (by rw [Fin.lt_def] at hjk; omega), hu2_le k (le_of_lt hlt)]
          exact h1.trans (hlrm k hlt)
      · intro k hkm hklr
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with hk_eq | hlt
        · have hka : k = a := Fin.ext hk_eq; subst hka
          rw [hu2_le a le_rfl, hwma]
        · rw [hu2_le k (le_of_lt hlt), hlrv k hlt hklr]
      · intro k hkm hge
        rw [hP'] at hge
        have hgt : (w a).1 ≤ (w k).1 := by omega
        have hu1k : u1 k = w k := hu1_fix_ge k hkm hgt
        exact (revSuffix_fix_ge m (w a).1 u1 (by omega)).trans hu1k
      · intro k hkm
        rw [hP']
        have hiff := hu2_lt_wa k hkm
        have hne1 : (w k).1 ≠ (w a).1 := fun h =>
          (show k ≠ a from fun e => by subst e; dsimp [a] at hkm; omega) (w.injective (Fin.ext h))
        have hne2 : (u2 k).1 ≠ (w a).1 := fun h => by
          have : u2 k = u2 a := Fin.ext (by rw [h, hu2_le a le_rfl, hwma])
          have : k = a := u2.injective this
          subst this; dsimp [a] at hkm; omega
        omega
      · intro k1 k2 hk1 hk2 h1 h2
        rw [hP'] at h1 h2
        exact hu2_rev k1 k2 hk1 hk2 (by omega) (by omega)
      · intro i him
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp him) with hi_eq | hi_lt
        · have hmi : i + 1 = m := hi_eq
          have hi_lt_m : i < m := by omega
          let ai : Fin n := ⟨i, by omega⟩
          let bi : Fin n := ⟨i + 1, by omega⟩
          have hba_eq : bi = a := Fin.ext hmi
          rw [mem_occSet59Dual_iff u2 ai bi rfl, mem_occSet60Dual_iff w ai bi rfl]
          have hu2_ai : u2 ai = wm ai := hu2_le ai (by dsimp [ai]; omega)
          have hu2_bi : u2 bi = w a := by rw [hba_eq, hu2_le a le_rfl, hwma]
          have hnot_w : ¬w bi < w ai := by
            rw [hba_eq, Fin.lt_def]
            have : (w ai).1 + 1 ≤ P :=
              Finset.le_sup (f := fun j : Fin n => (w j).1 + 1)
                (mem_filter.mpr ⟨mem_univ ai, hi_lt_m⟩)
            omega
          have hnot_u2 : ¬u2 bi < u2 ai := by
            rw [hu2_ai, hu2_bi, Fin.lt_def]
            have : (wm ai).1 + 1 ≤ prefBound m wm :=
              Finset.le_sup (f := fun j : Fin n => (wm j).1 + 1)
                (mem_filter.mpr ⟨mem_univ ai, hi_lt_m⟩)
            rw [hpb] at this; omega
          simp [hnot_w, hnot_u2]
        · rw [← hocc i hi_lt]
          let ai : Fin n := ⟨i, by omega⟩
          let bi : Fin n := ⟨i + 1, by omega⟩
          rw [mem_occSet59Dual_iff u2 ai bi rfl, mem_occSet59Dual_iff wm ai bi rfl]
          have hai : u2 ai = wm ai := hu2_le ai (by dsimp [ai]; omega)
          have hbi : u2 bi = wm bi := hu2_le bi (by dsimp [bi]; omega)
          have himg : (univ.filter fun k : Fin n => i + 1 < k.1).image u2 =
              (univ.filter fun k : Fin n => i + 1 < k.1).image wm := by
            rw [← hwm1_eq]; exact psiStep_suffix_image m (i + 1) wm (by omega)
          refine and_congr (by rw [hai, hbi]) (and_congr
            (forall_congr' fun k => imp_congr_right fun hka => by
              rw [hu2_le k (by rw [Fin.lt_def] at hka; dsimp [ai] at hka; omega), hai]) ?_)
          rw [hai, hbi]
          have h1 : (∀ k : Fin n, bi < k → ¬(wm bi < u2 k ∧ u2 k < wm ai)) ↔
              ∀ y ∈ (univ.filter fun k : Fin n => i + 1 < k.1).image u2,
                ¬(wm bi < y ∧ y < wm ai) := by
            simp only [mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun h _ ⟨k, hk, he⟩ => he ▸ h k hk, fun h k hk => h (u2 k) ⟨k, hk, rfl⟩⟩
          have h2 : (∀ k : Fin n, bi < k → ¬(wm bi < wm k ∧ wm k < wm ai)) ↔
              ∀ y ∈ (univ.filter fun k : Fin n => i + 1 < k.1).image wm,
                ¬(wm bi < y ∧ y < wm ai) := by
            simp only [mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun h _ ⟨k, hk, he⟩ => he ▸ h k hk, fun h k hk => h (wm k) ⟨k, hk, rfl⟩⟩
          rw [h1, h2, himg]
    · have hwa_lt : (w a).1 < P := Nat.lt_of_not_le hlr
      have hwa_lt1 : (w a).1 + 1 < P := by
        rcases (lt_prefBound_iff m w (w a).1).mp hwa_lt with ⟨j, hjm, hja⟩
        have hne : (w a).1 ≠ (w j).1 := fun h =>
          (show a ≠ j from fun e => by subst e; dsimp [a] at hjm; omega) (w.injective (Fin.ext h))
        exact (lt_prefBound_iff m w ((w a).1 + 1)).mpr ⟨j, hjm, by omega⟩
      have hwma_lt1 : (wm a).1 + 1 < P := (hltP a le_rfl).mpr hwa_lt1
      have hnlr_wm : ¬prefBound m wm ≤ (wm a).1 := by rw [hpb]; omega
      have hwm1_eq : psiStep m wm = wm := by
        unfold psiStep; rw [dif_pos hm_lt]; exact if_neg hnlr_wm
      rw [hnext, hwm1_eq]
      have hP' : prefBound (m + 1) w = P := by
        rw [hpb_succ]; change max P ((w a).1 + 1) = P; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpb_succ, hpb, hP']; omega
      · intro k hkm
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with hk_eq | hlt
        · have hka : k = a := Fin.ext hk_eq; subst k
          rw [isLRMax_iff_prefBound, isLRMax_iff_prefBound]
          exact ⟨fun h => absurd h hnlr_wm, fun h => absurd h hlr⟩
        · exact hlrm k hlt
      · intro k hkm hklr
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkm) with hk_eq | hlt
        · have hka : k = a := Fin.ext hk_eq; subst hka
          exact absurd ((isLRMax_iff_prefBound w a).mp hklr) hlr
        · exact hlrv k hlt hklr
      · intro k hkm hge; rw [hP'] at hge; exact hfix k (le_of_lt hkm) hge
      · intro k hkm; rw [hP']; exact hltP k (le_of_lt hkm)
      · intro k1 k2 hk1 hk2 h1 h2
        rw [hP'] at h1 h2
        exact hrev k1 k2 (le_of_lt hk1) (le_of_lt hk2) h1 h2
      · intro i him
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp him) with hi_eq | hi_lt
        · have hmi : i + 1 = m := hi_eq
          let ai : Fin n := ⟨i, by omega⟩
          let bi : Fin n := ⟨i + 1, by omega⟩
          have hba : bi = a := Fin.ext hmi
          rw [mem_occSet59Dual_iff wm ai bi rfl, mem_occSet60Dual_iff w ai bi rfl]
          by_cases hailr : ∀ j : Fin n, j < ai → w j < w ai
          · have hai_m : ai.1 < m := by dsimp [ai]; omega
            have hailr_wm : ∀ j : Fin n, j < ai → wm j < wm ai := (hlrm ai hai_m).mpr hailr
            have hwmai : wm ai = w ai := hlrv ai hai_m hailr
            have hP_eq : P = (w ai).1 + 1 := by
              have hmi' : m = i + 1 := hmi.symm
              have hle1 : prefBound i w ≤ (w ai).1 := (isLRMax_iff_prefBound w ai).mp hailr
              have hfilt : (univ.filter fun k : Fin n => k.1 < m) =
                  insert ai (univ.filter fun k : Fin n => k.1 < i) := by
                ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
                constructor
                · intro hk
                  rcases eq_or_lt_of_le (by omega : k.1 ≤ i) with h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr h
                · intro h; rcases h with rfl | hk
                  · exact hai_m
                  · omega
              change (univ.filter fun k : Fin n => k.1 < m).sup (fun k => (w k).1 + 1) =
                (w ai).1 + 1
              rw [hfilt, Finset.sup_insert]
              change max ((w ai).1 + 1) (prefBound i w) = (w ai).1 + 1; omega
            have hbai_w : w bi < w ai := by rw [hba, Fin.lt_def]; omega
            have hbai_wm : wm bi < wm ai := by rw [hba, hwmai, Fin.lt_def]; omega
            have hiff1 : wm bi < wm ai ↔ w bi < w ai := ⟨fun _ => hbai_w, fun _ => hbai_wm⟩
            have hiff2 : (∀ k < ai, wm k < wm ai) ↔ (∀ k < ai, w k < w ai) :=
              ⟨fun _ => hailr, fun _ => hailr_wm⟩
            refine and_congr hiff1 (and_congr hiff2 ?_)
            rw [hba, hwmai]
            constructor
            · intro hmax k hbk
              have hkm : m ≤ k.1 := by rw [Fin.lt_def] at hbk; dsimp [a] at hbk; omega
              by_cases hka : (w k).1 + 1 < P
              · have hne : wm k ≠ wm a := fun h => ne_of_gt hbk (wm.injective h)
                have hk_lt_ai : wm k < w ai := by
                  have := (hltP k hkm).mpr hka; rw [Fin.lt_def]; omega
                have hnot : ¬wm a < wm k := fun hlt => hmax k hbk ⟨hlt, hk_lt_ai⟩
                have hlt' : wm k < wm a := lt_of_le_of_ne (not_lt.mp hnot) hne
                exact (hrev k a hkm le_rfl hka hwa_lt1).mp hlt'
              · rw [Fin.lt_def]; omega
            · intro hmin k hbk ⟨h1, h2⟩
              have hkm : m ≤ k.1 := by rw [Fin.lt_def] at hbk; dsimp [a] at hbk; omega
              have hka_wm : (wm k).1 + 1 < P := by
                rw [Fin.lt_def] at h2; omega
              have hka_w : (w k).1 + 1 < P := (hltP k hkm).mp hka_wm
              have : w k < w a := (hrev a k le_rfl hkm hwa_lt1 hka_w).mp h1
              exact lt_asymm this (hmin k hbk)
          · have hnailr_wm : ¬∀ j : Fin n, j < ai → wm j < wm ai :=
              mt (hlrm ai (by dsimp [ai]; omega)).mp hailr
            simp [hailr, hnailr_wm]
        · exact hocc i hi_lt

private lemma occSet59Dual_psi (n : ℕ) (w : Equiv.Perm (Fin n)) :
    occSet59Dual (psiPrefEquiv n n w) = occSet60Dual w := by
  have h := (psiPref_invariant n le_rfl w).2.2.2.2.2.2
  ext i
  by_cases hi : i + 1 < n
  · exact h i hi
  · constructor <;> intro hm <;> exact absurd hm.1 hi

private lemma meshDistPoly_59_eq_60 (n : ℕ) :
    meshDistPoly true meshPattern59 n = meshDistPoly true meshPattern60 n := by
  rw [meshDistPoly_59_eq_dual, meshDistPoly_60_eq_dual]
  unfold meshDistPoly
  refine (Fintype.sum_equiv (psiPrefEquiv n n) _ _ fun w => ?_).symm
  rw [ncard_occ_pat60Dual, ncard_occ_pat59Dual, occSet59Dual_psi]

private def IsNonAdjSet (m : ℕ) (S : Set ℕ) : Prop :=
  (∀ i ∈ S, i < m) ∧ ∀ i ∈ S, i + 1 ∉ S

private lemma occSet60Dual_nonAdj {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsNonAdjSet (n - 1) (occSet60Dual w) := by
  refine ⟨fun i hi => by have := hi.1; omega, fun i hi hi1 => ?_⟩
  have h1 : i + 1 < n := hi.1
  have h2 : i + 2 < n := hi1.1
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, h1⟩
  let c : Fin n := ⟨i + 2, h2⟩
  have hba : w b < w a := ((mem_occSet60Dual_iff w a b rfl).mp hi).1
  have hab : w a < w b := ((mem_occSet60Dual_iff w b c rfl).mp hi1).2.1 a
    (by rw [Fin.lt_def]; change i < i + 1; omega)
  exact lt_asymm hba hab

private lemma exists_perm_occSet60Dual {n : ℕ} (S : Set ℕ) (hS : IsNonAdjSet (n - 1) S) :
    ∃ w : Equiv.Perm (Fin n), occSet60Dual w = S := by
  classical
  let f : Fin n → Fin n := fun k =>
    if hk : k.1 ∈ S then ⟨k.1 + 1, by have := hS.1 k.1 hk; omega⟩
    else if hk' : 0 < k.1 ∧ k.1 - 1 ∈ S then ⟨k.1 - 1, by omega⟩
    else k
  have hf_invol : ∀ k : Fin n, f (f k) = k := by
    intro k
    by_cases h1 : k.1 ∈ S
    · have h2 : k.1 + 1 ∉ S := hS.2 k.1 h1
      have hfk : f k = ⟨k.1 + 1, by have := hS.1 k.1 h1; omega⟩ := by simp [f, h1]
      rw [hfk]
      have h3 : 0 < k.1 + 1 ∧ k.1 + 1 - 1 ∈ S := ⟨Nat.succ_pos _, h1⟩
      change (if hk : k.1 + 1 ∈ S then _
        else if hk' : 0 < k.1 + 1 ∧ k.1 + 1 - 1 ∈ S then _ else _) = k
      rw [dif_neg h2, dif_pos h3]; ext; dsimp
    · by_cases h2 : 0 < k.1 ∧ k.1 - 1 ∈ S
      · have hfk : f k = ⟨k.1 - 1, by omega⟩ := by simp [f, h1, h2]
        rw [hfk]
        simp only [f, h2.2, ↓reduceDIte]
        ext; dsimp; omega
      · have hfk : f k = k := by simp [f, h1, h2]
        rw [hfk, hfk]
  let w : Equiv.Perm (Fin n) :=
    { toFun := f, invFun := f, left_inv := hf_invol, right_inv := hf_invol }
  refine ⟨w, ?_⟩
  have hval : ∀ k : Fin n, (w k).1 =
      if k.1 ∈ S then k.1 + 1 else if 0 < k.1 ∧ k.1 - 1 ∈ S then k.1 - 1 else k.1 := by
    intro k
    change (f k).1 = _
    by_cases h1 : k.1 ∈ S
    · simp [f, h1]
    · by_cases h2 : 0 < k.1 ∧ k.1 - 1 ∈ S <;> simp [f, h1, h2]
  ext i
  by_cases hi : i + 1 < n
  · let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, hi⟩
    rw [mem_occSet60Dual_iff w a b rfl]
    by_cases his : i ∈ S
    · have hnis1 : i + 1 ∉ S := hS.2 i his
      have hnis0 : ¬(0 < i ∧ i - 1 ∈ S) := by
        rintro ⟨hp, hm⟩; exact hS.2 (i - 1) hm (by rwa [Nat.sub_add_cancel hp])
      have hwa : (w a).1 = i + 1 := by simp [hval a, a, his]
      have hwb : (w b).1 = i := by simp [hval b, b, hnis1, his]
      simp only [his, iff_true]
      refine ⟨by rw [Fin.lt_def, hwb, hwa]; omega, fun k hka => ?_, fun k hbk => ?_⟩
      · have hki : k.1 < i := hka
        rw [Fin.lt_def, hwa]
        by_cases hks : k.1 ∈ S
        · have hk_ne : k.1 ≠ i - 1 := fun h => hnis0 ⟨by omega, h ▸ hks⟩
          simp only [hval k, hks, ↓reduceIte]; omega
        · rw [hval k, if_neg hks]; split_ifs <;> omega
      · have hbe : b.1 = i + 1 := rfl
        have hik : i + 1 < k.1 := hbe ▸ (Fin.lt_def.mp hbk)
        rw [Fin.lt_def, hwb]
        by_cases hks : k.1 ∈ S
        · simp only [hval k, hks, ↓reduceIte]; omega
        · by_cases hks' : 0 < k.1 ∧ k.1 - 1 ∈ S
          · have hkne : k.1 ≠ i + 2 := fun h => hnis1 (by simpa [h] using hks'.2)
            rw [hval k, if_neg hks, if_pos hks']; omega
          · simp only [hval k, hks, hks', ↓reduceIte]; omega
    · simp only [his, iff_false, not_and]
      intro hba _ _
      rw [Fin.lt_def] at hba
      have hwa_le : (w a).1 ≤ i := by
        have hva := hval a; have ha_eq : a.1 = i := rfl
        rw [ha_eq, if_neg his] at hva; split_ifs at hva <;> omega
      have hwb_ge : i + 1 ≤ (w b).1 := by
        by_cases h1 : i + 1 ∈ S <;> simp [hval b, b, his, h1]
      omega
  · constructor
    · intro h; exact absurd h.1 hi
    · intro hs; exact absurd (hS.1 i hs) (by omega)

private lemma ncard_nonAdjSets (m : ℕ) :
    {S : Set ℕ | IsNonAdjSet m S}.ncard = fibSeq (m + 2) := by
  have hfin : ∀ k : ℕ, {S : Set ℕ | IsNonAdjSet k S}.Finite := fun k =>
    (Set.finite_Iio k).finite_subsets.subset fun S hS i hi => hS.1 i hi
  induction m using Nat.strong_induction_on with
  | h m ih =>
  rcases m with _ | m
  · have : {S : Set ℕ | IsNonAdjSet 0 S} = {∅} := by
      ext S; simp only [Set.mem_ofPred, IsNonAdjSet, not_lt_zero, Set.mem_singleton_iff]
      exact ⟨fun h => Set.eq_empty_of_forall_notMem h.1, fun h => by subst h; simp⟩
    rw [this, Set.ncard_singleton]; rfl
  · rcases m with _ | m
    · have : {S : Set ℕ | IsNonAdjSet 1 S} = {∅, {0}} := by
        ext S; simp only [Set.mem_ofPred, IsNonAdjSet, Nat.lt_one_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · intro ⟨h1, _⟩
          by_cases h0 : 0 ∈ S
          · right; ext x; exact ⟨fun hx => by simp [h1 x hx],
              fun hx => (Set.mem_singleton_iff.mp hx) ▸ h0⟩
          · left; ext x; simp only [Set.mem_empty_iff_false, iff_false]
            intro hx; exact h0 (h1 x hx ▸ hx)
        · rintro (rfl | rfl) <;> simp
      rw [this, Set.ncard_pair (by simp)]; rfl
    · let A := {S : Set ℕ | IsNonAdjSet (m + 2) S ∧ m + 1 ∉ S}
      let B := {S : Set ℕ | IsNonAdjSet (m + 2) S ∧ m + 1 ∈ S}
      have hunion : {S : Set ℕ | IsNonAdjSet (m + 2) S} = A ∪ B := by
        ext S; simp only [Set.mem_ofPred, Set.mem_union, A, B]
        by_cases h : m + 1 ∈ S <;> simp [h]
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => ha.2 hb.2
      have hA : A = {S : Set ℕ | IsNonAdjSet (m + 1) S} := by
        ext S; simp only [A, Set.mem_ofPred, IsNonAdjSet]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnm⟩
          exact ⟨fun i hi => by have := h1 i hi; have : i ≠ m + 1 := fun e => hnm (e ▸ hi); omega,
            h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨fun i hi => lt_trans (h1 i hi) (Nat.lt_succ_self _), h2⟩,
            fun hm => lt_irrefl _ (h1 _ hm)⟩
      have hB : B.ncard = {S : Set ℕ | IsNonAdjSet m S}.ncard := by
        refine (Set.ncard_congr (fun S _ => insert (m + 1) S) ?_ ?_ ?_).symm
        · intro S ⟨h1, h2⟩
          refine ⟨⟨?_, ?_⟩, Set.mem_insert _ _⟩
          · intro i hi
            rcases Set.mem_insert_iff.mp hi with rfl | hi'
            · omega
            · have := h1 i hi'; omega
          · intro i hi hi1
            rcases Set.mem_insert_iff.mp hi with rfl | hi'
            · rcases Set.mem_insert_iff.mp hi1 with h | h
              · omega
              · have := h1 _ h; omega
            · rcases Set.mem_insert_iff.mp hi1 with h | h
              · have := h1 i hi'; omega
              · exact h2 i hi' h
        · intro S1 S2 h1 h2 heq
          have hn1 : m + 1 ∉ S1 := fun h => by have := h1.1 _ h; omega
          have hn2 : m + 1 ∉ S2 := fun h => by have := h2.1 _ h; omega
          ext x
          have hx := Set.ext_iff.mp heq x
          simp only [Set.mem_insert_iff] at hx
          by_cases hxm : x = m + 1
          · subst hxm; simp [hn1, hn2]
          · simpa [hxm] using hx
        · intro S ⟨⟨h1, h2⟩, hm⟩
          refine ⟨S \ {m + 1}, ⟨?_, ?_⟩, Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hm)⟩
          · intro i ⟨hi, hne⟩
            have hne' : i ≠ m + 1 := hne
            have hne'' : i ≠ m := fun e => h2 m (e ▸ hi) hm
            have := h1 i hi; omega
          · intro i ⟨hi, _⟩ ⟨hi1, _⟩; exact h2 i hi hi1
      rw [hunion, Set.ncard_union_eq hdisj ((hfin _).subset fun _ h => h.1)
        ((hfin _).subset fun _ h => h.1), hA, ih (m + 1) (by omega), hB, ih m (by omega)]
      change fibSeq (m + 3) + fibSeq (m + 2) = fibSeq (m + 2) + fibSeq (m + 3)
      exact add_comm _ _

private lemma nonAdj_ncard_le (m : ℕ) {S : Set ℕ} (hS : IsNonAdjSet m S) :
    S.ncard ≤ (m + 1) / 2 := by
  induction m using Nat.strong_induction_on generalizing S with
  | h m ih =>
    rcases m with _ | _ | m
    · have : S = ∅ := Set.eq_empty_of_forall_notMem fun i hi => Nat.not_lt_zero i (hS.1 i hi)
      simp [this]
    · have hsub : S ⊆ {0} := fun i hi => Set.mem_singleton_iff.mpr (by have := hS.1 i hi; omega)
      exact le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton 0))
        (by rw [Set.ncard_singleton])
    · let S' := S \ {m, m + 1}
      have hS' : IsNonAdjSet m S' :=
        ⟨fun i ⟨hi, hni⟩ => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hni
          have := hS.1 i hi; omega,
         fun i ⟨hi, _⟩ ⟨hi1, _⟩ => hS.2 i hi hi1⟩
      have hcap : (S ∩ {m, m + 1}).ncard ≤ 1 := by
        by_cases hm : m ∈ S
        · have hm1 : m + 1 ∉ S := hS.2 m hm
          have : S ∩ {m, m + 1} = {m} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · intro ⟨hx, h⟩; rcases h with rfl | rfl
              · rfl
              · exact absurd hx hm1
            · rintro rfl; exact ⟨hm, Or.inl rfl⟩
          rw [this, Set.ncard_singleton]
        · have : S ∩ {m, m + 1} ⊆ {m + 1} := by
            intro x ⟨hx, hxm⟩
            rcases Set.mem_insert_iff.mp hxm with rfl | h
            · exact absurd hx hm
            · exact h
          exact le_trans (Set.ncard_le_ncard this (Set.finite_singleton _))
            (by rw [Set.ncard_singleton])
      have hfin : S.Finite := (Set.finite_Iio (m + 2)).subset hS.1
      have hsplit : S = S' ∪ (S ∩ {m, m + 1}) := (Set.sdiff_union_inter S {m, m + 1}).symm
      have hd : Disjoint S' (S ∩ {m, m + 1}) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
      have hcard : S.ncard = S'.ncard + (S ∩ {m, m + 1}).ncard :=
        (congrArg Set.ncard hsplit).trans (Set.ncard_union_eq hd
          (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1))
      have := ih m (by omega) hS'
      omega

private lemma nonAdj_even_eq_iff (m : ℕ) {S : Set ℕ} (hS : IsNonAdjSet (2 * m - 1) S) :
    S.ncard = m ↔ S = {i | ∃ r < m, i = 2 * r} := by
  induction m generalizing S with
  | zero =>
    simp only [Set.ncard_eq_zero ((Set.finite_Iio 0).subset hS.1), not_lt_zero, false_and,
      exists_false, Set.ofPred_false]
  | succ m ih =>
    rcases m with _ | m
    · have hsub : S ⊆ {0} := fun i hi => Set.mem_singleton_iff.mpr (by have := hS.1 i hi; omega)
      constructor
      · intro hc
        have hne : S.Nonempty :=
          (Set.ncard_pos ((Set.finite_singleton 0).subset hsub)).mp (by omega)
        rcases hne with ⟨x, hx⟩
        have hx0 : x = 0 := Set.mem_singleton_iff.mp (hsub hx)
        ext y
        exact ⟨fun hy => ⟨0, Nat.zero_lt_one, Set.mem_singleton_iff.mp (hsub hy)⟩,
          fun ⟨r, hr, hy⟩ => by
            have h : y = 0 := by dsimp at hr hy; omega
            rw [h, ← hx0]; exact hx⟩
      · rintro rfl
        have : {i : ℕ | ∃ r < 1, i = 2 * r} = {0} := by ext y; simp
        rw [this, Set.ncard_singleton]
    · have hbound : ∀ i ∈ S, i < 2 * m + 3 := fun i hi => by have := hS.1 i hi; omega
      have hfin : S.Finite := (Set.finite_Iio (2 * m + 3)).subset hbound
      constructor
      · intro hc
        have h2m2 : 2 * m + 2 ∈ S := by
          by_contra hnot
          have hlt2 : ∀ i ∈ S, i < 2 * m + 2 := fun i hi => by
            have hb := hbound i hi
            have hne : i ≠ 2 * m + 2 := fun e => hnot (e ▸ hi)
            omega
          have hle := nonAdj_ncard_le (2 * m + 2) ⟨hlt2, hS.2⟩
          have hdiv : (2 * m + 2 + 1) / 2 = m + 1 := by omega
          omega
        have h2m1 : 2 * m + 1 ∉ S := fun h => hS.2 (2 * m + 1) h h2m2
        let S' := S \ {2 * m + 2}
        have hS' : IsNonAdjSet (2 * (m + 1) - 1) S' :=
          ⟨fun i ⟨hi, hni⟩ => by
            have : i ≠ 2 * m + 2 := hni
            have : i ≠ 2 * m + 1 := fun e => h2m1 (e ▸ hi)
            have := hbound i hi; omega,
           fun i ⟨hi, _⟩ ⟨hi1, _⟩ => hS.2 i hi hi1⟩
        have hc' : S'.ncard = m + 1 := by
          have := Set.ncard_sdiff_singleton_of_mem h2m2; dsimp [S']; omega
        have heq' := (ih hS').mp hc'
        ext y
        by_cases hy : y = 2 * m + 2
        · subst hy
          simp only [h2m2, Set.mem_ofPred, true_iff]
          exact ⟨m + 1, by omega, by omega⟩
        · have : y ∈ S ↔ y ∈ S' := ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
          rw [this, heq']
          simp only [Set.mem_ofPred]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩
          · rintro ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩
      · rintro rfl
        have heq : {i : ℕ | ∃ r < m + 2, i = 2 * r} =
            insert (2 * (m + 1)) {i : ℕ | ∃ r < m + 1, i = 2 * r} := by
          ext y; simp only [Set.mem_ofPred, Set.mem_insert_iff]
          constructor
          · rintro ⟨r, hr, rfl⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hr'
            · exact Or.inl rfl
            · exact Or.inr ⟨r, hr', rfl⟩
          · rintro (rfl | ⟨r, hr, rfl⟩)
            · exact ⟨m + 1, by omega, rfl⟩
            · exact ⟨r, by omega, rfl⟩
        have hS0 : IsNonAdjSet (2 * (m + 1) - 1) {i : ℕ | ∃ r < m + 1, i = 2 * r} := by
          refine ⟨?_, ?_⟩
          · rintro _ ⟨r, hr, rfl⟩; omega
          · rintro _ ⟨r1, _, rfl⟩ ⟨r2, _, h2⟩; omega
        have hnot : 2 * (m + 1) ∉ {i : ℕ | ∃ r < m + 1, i = 2 * r} := by
          rintro ⟨r, hr, h⟩; omega
        have hfin0 : {i : ℕ | ∃ r < m + 1, i = 2 * r}.Finite :=
          (Set.finite_Iio (2 * (m + 1))).subset fun _ ⟨r, hr, e⟩ => Set.mem_Iio.mpr (by omega)
        rw [heq, Set.ncard_insert_of_notMem hnot hfin0, (ih hS0).mpr rfl]

/-- Ballot `m`-subsets of `Fin (2 * m)`: in every prefix `[0, t)`, elements in `A` are at least as
numerous as elements outside `A`. Counted via Andre's reflection bijection. -/
private def IsBallotFinset (m : ℕ) (A : Finset (Fin (2 * m))) : Prop :=
  A.card = m ∧ ∀ t : ℕ, t ≤ 2 * m →
    t ≤ 2 * (A.filter fun x : Fin (2 * m) => x.1 < t).card

private lemma ncard_ballotFinsets (m : ℕ) :
    {A : Finset (Fin (2 * m)) | IsBallotFinset m A}.ncard = catalanNum m := by
  classical
  rcases m with _ | m
  · have : {A : Finset (Fin 0) | IsBallotFinset 0 A} = {∅} := by
      ext A; have hA : A = ∅ := eq_empty_of_isEmpty A; subst hA; simp [IsBallotFinset]
    rw [this, Set.ncard_singleton]; rfl
  · set M := m + 1
    let allM := univ.filter fun A : Finset (Fin (2 * M)) => A.card = M
    let good := univ.filter fun A : Finset (Fin (2 * M)) => IsBallotFinset M A
    let bad := univ.filter fun A : Finset (Fin (2 * M)) => A.card = M ∧ ¬IsBallotFinset M A
    let target := univ.filter fun B : Finset (Fin (2 * M)) => B.card = M + 1
    have hpart : good.card + bad.card = allM.card := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ hg hb => hb.2 hg)]
      congr 1; ext A
      simp only [mem_union, mem_filter, mem_univ, true_and, allM]
      exact ⟨fun h => h.elim (fun hg => hg.1) (fun hb => hb.1),
        fun hc => if h : IsBallotFinset M A then Or.inl h else Or.inr ⟨hc, h⟩⟩
    have hallM : allM.card = (2 * M).choose M := by
      have : allM = (univ : Finset (Fin (2 * M))).powersetCard M := by
        ext A; simp [allM, mem_powersetCard]
      rw [this, card_powersetCard, card_univ, Fintype.card_fin]
    have htarget : target.card = (2 * M).choose (M + 1) := by
      have : target = (univ : Finset (Fin (2 * M))).powersetCard (M + 1) := by
        ext A; simp [target, mem_powersetCard]
      rw [this, card_powersetCard, card_univ, Fintype.card_fin]
    let prefCnt (A : Finset (Fin (2 * M))) (t : ℕ) : ℕ :=
      (A.filter fun x : Fin (2 * M) => x.1 < t).card
    have hpref0 : ∀ A, prefCnt A 0 = 0 := fun A => by simp [prefCnt]
    have hpref_all : ∀ A, prefCnt A (2 * M) = A.card := fun A => by
      have : A.filter (fun x : Fin (2 * M) => x.1 < 2 * M) = A :=
        filter_true_of_mem fun x _ => x.2
      dsimp [prefCnt]; rw [this]
    have hpref_step : ∀ (A : Finset (Fin (2 * M))) (t : ℕ) (ht : t < 2 * M),
        prefCnt A (t + 1) = prefCnt A t + if (⟨t, ht⟩ : Fin (2 * M)) ∈ A then 1 else 0 := by
      intro A t ht
      by_cases hm : (⟨t, ht⟩ : Fin (2 * M)) ∈ A
      · have : A.filter (fun x : Fin (2 * M) => x.1 < t + 1) =
            insert ⟨t, ht⟩ (A.filter fun x : Fin (2 * M) => x.1 < t) := by
          ext x; simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨hx, hlt⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr ⟨hx, h⟩
          · intro h; rcases h with rfl | ⟨hx, hlt⟩
            · exact ⟨hm, Nat.lt_succ_self t⟩
            · exact ⟨hx, by omega⟩
        dsimp [prefCnt]; rw [this, card_insert_of_notMem (by simp), if_pos hm]
      · have : A.filter (fun x : Fin (2 * M) => x.1 < t + 1) =
            A.filter (fun x : Fin (2 * M) => x.1 < t) := by
          ext x; simp only [mem_filter]
          refine and_congr_right fun hx => ⟨fun hlt => ?_, fun hlt => by omega⟩
          have : x.1 ≠ t := fun h =>
            hm ((show (⟨t, ht⟩ : Fin (2 * M)) = x from Fin.ext h.symm).symm ▸ hx)
          omega
        dsimp [prefCnt]; rw [this, if_neg hm, add_zero]
    let flipPref (t : ℕ) (A : Finset (Fin (2 * M))) : Finset (Fin (2 * M)) :=
      univ.filter fun x : Fin (2 * M) => if x.1 < t then x ∉ A else x ∈ A
    have hflip_invol : ∀ t A, flipPref t (flipPref t A) = A := by
      intro t A; ext x
      by_cases hx : x.1 < t <;> simp [flipPref, hx]
    have hflip_pref : ∀ t s A, s ≤ t → t ≤ 2 * M → prefCnt (flipPref t A) s = s - prefCnt A s := by
      intro t s A hst ht
      have hpart_s : (univ.filter fun x : Fin (2 * M) => x.1 < s).card =
          prefCnt (flipPref t A) s + prefCnt A s := by
        rw [← card_union_of_disjoint]
        · congr 1; ext x
          simp only [mem_filter, mem_univ, true_and, mem_union, flipPref]
          by_cases hxs : x.1 < s
          · have hxt : x.1 < t := lt_of_lt_of_le hxs hst
            by_cases hxa : x ∈ A <;> simp [hxs, hxt, hxa]
          · simp [hxs]
        · refine disjoint_left.mpr fun x h1 h2 => ?_
          simp only [mem_filter, mem_univ, true_and, flipPref] at h1 h2
          have hxt : x.1 < t := lt_of_lt_of_le h1.2 hst
          simp [hxt, h2.1] at h1
      have hcs : (univ.filter fun x : Fin (2 * M) => x.1 < s).card = s := by
        have hle : s ≤ 2 * M := le_trans hst ht
        have hbij_s : (univ.filter fun x : Fin (2 * M) => x.1 < s).card = (range s).card :=
          card_bij (fun (x : Fin (2 * M)) _ => x.1)
            (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun i hi => ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) hle⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)
        exact hbij_s.trans (card_range s)
      omega
    have hflip_card : ∀ t A, t ≤ 2 * M →
        (flipPref t A).card = A.card + t - 2 * prefCnt A t := by
      intro t A ht
      have h1 : (flipPref t A).card = prefCnt (flipPref t A) t +
          (A.filter fun x : Fin (2 * M) => t ≤ x.1).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext x
          simp only [mem_union, mem_filter, mem_univ, true_and, flipPref]
          by_cases hxt : x.1 < t <;> simp [hxt, show t ≤ x.1 ↔ ¬x.1 < t from not_lt.symm]
        · refine disjoint_left.mpr fun x h1 h2 => ?_
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have h2 : A.card = prefCnt A t + (A.filter fun x : Fin (2 * M) => t ≤ x.1).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext x; simp only [mem_union, mem_filter]
          by_cases hxt : x.1 < t
          · simp [hxt, not_le_of_gt hxt]
          · simp [hxt, Nat.le_of_not_lt hxt]
        · refine disjoint_left.mpr fun x h1 h2 => ?_
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have h3 := hflip_pref t t A le_rfl ht
      have h4 : prefCnt A t ≤ t := by
        have := hflip_pref t t A le_rfl ht
        have : prefCnt A t ≤ (univ.filter fun x : Fin (2 * M) => x.1 < t).card :=
          card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
        have hct : (univ.filter fun x : Fin (2 * M) => x.1 < t).card = t := by
          have hbij_t : (univ.filter fun x : Fin (2 * M) => x.1 < t).card = (range t).card :=
            card_bij (fun (x : Fin (2 * M)) _ => x.1)
              (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun i hi => ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) ht⟩,
                mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)
          exact hbij_t.trans (card_range t)
        omega
      omega
    let viol (A : Finset (Fin (2 * M))) (t : ℕ) : Prop :=
      t ≤ 2 * M ∧ 2 * prefCnt A t < t
    let refl (A : Finset (Fin (2 * M))) (t : ℕ) : Prop :=
      t ≤ 2 * M ∧ t < 2 * prefCnt A t
    have hbad_ex : ∀ A ∈ bad, ∃ t, viol A t := by
      intro A hA
      rcases (mem_filter.mp hA).2 with ⟨_, hnb⟩
      unfold IsBallotFinset at hnb; push Not at hnb
      rcases hnb (mem_filter.mp hA).2.1 with ⟨t, ht, hlt⟩
      exact ⟨t, ht, hlt⟩
    have htgt_ex : ∀ B ∈ target, ∃ t, refl B t := by
      intro B hB
      have hc : B.card = M + 1 := (mem_filter.mp hB).2
      exact ⟨2 * M, le_rfl, by rw [hpref_all, hc]; omega⟩
    have hbad_eq : ∀ A ∈ bad, ∀ h : ∃ t, viol A t,
        let t0 := Nat.find h
        t0 ≤ 2 * M ∧ t0 = 2 * prefCnt A t0 + 1 ∧ ∀ s < t0, s ≤ 2 * prefCnt A s := by
      intro A _ h
      set t0 := Nat.find h
      rcases Nat.find_spec h with ⟨ht0, hlt0⟩
      have hpos : 0 < t0 := by
        by_contra hz
        have h0 : Nat.find h = 0 := Nat.eq_zero_of_not_pos hz
        rw [h0, hpref0] at hlt0; omega
      have hmin : ∀ s < t0, s ≤ 2 * prefCnt A s := fun s hs =>
        not_lt.mp fun hlt => Nat.find_min h hs ⟨by omega, hlt⟩
      have hprev := hmin (t0 - 1) (by omega)
      have hst := hpref_step A (t0 - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at hst
      have ht0_def : Nat.find h = t0 := rfl; rw [ht0_def] at ht0 hlt0
      split_ifs at hst <;> exact ⟨ht0, by omega, hmin⟩
    have htgt_eq : ∀ B ∈ target, ∀ h : ∃ t, refl B t,
        let t0 := Nat.find h
        t0 ≤ 2 * M ∧ 2 * prefCnt B t0 = t0 + 1 ∧ ∀ s < t0, 2 * prefCnt B s ≤ s := by
      intro B _ h
      set t0 := Nat.find h
      rcases Nat.find_spec h with ⟨ht0, hlt0⟩
      have hpos : 0 < t0 := by
        by_contra hz
        have h0 : Nat.find h = 0 := Nat.eq_zero_of_not_pos hz
        rw [h0, hpref0] at hlt0; omega
      have hmin : ∀ s < t0, 2 * prefCnt B s ≤ s := fun s hs =>
        not_lt.mp fun hlt => Nat.find_min h hs ⟨by omega, hlt⟩
      have hprev := hmin (t0 - 1) (by omega)
      have hst := hpref_step B (t0 - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at hst
      have ht0_def : Nat.find h = t0 := rfl; rw [ht0_def] at ht0 hlt0
      split_ifs at hst <;> exact ⟨ht0, by omega, hmin⟩
    have hbij : bad.card = target.card := by
      refine card_bij (fun A hA => flipPref (Nat.find (hbad_ex A hA)) A) ?_ ?_ ?_
      · intro A hA
        have ⟨ht0, heq0, _⟩ := hbad_eq A hA (hbad_ex A hA)
        have hcA : A.card = M := (mem_filter.mp hA).2.1
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hflip_card _ A ht0, hcA]; omega
      · intro A1 hA1 A2 hA2 heq
        set t1 := Nat.find (hbad_ex A1 hA1)
        set t2 := Nat.find (hbad_ex A2 hA2)
        have ⟨ht1, heq1, hmin1⟩ := hbad_eq A1 hA1 (hbad_ex A1 hA1)
        have ⟨ht2, heq2, hmin2⟩ := hbad_eq A2 hA2 (hbad_ex A2 hA2)
        set B := flipPref t1 A1
        have hfind_B : ∀ (t : ℕ) (A : Finset (Fin (2 * M))),
            t ≤ 2 * M → t = 2 * prefCnt A t + 1 → (∀ s < t, s ≤ 2 * prefCnt A s) →
            refl (flipPref t A) t ∧ ∀ s < t, ¬refl (flipPref t A) s := by
          intro t A ht heqt hmint
          refine ⟨⟨ht, by rw [hflip_pref t t A le_rfl ht]; omega⟩, fun s hs ⟨_, hlt⟩ => ?_⟩
          rw [hflip_pref t s A (le_of_lt hs) ht] at hlt
          have := hmint s hs; omega
        have hb1 := hfind_B t1 A1 ht1 heq1 hmin1
        have hb2 := hfind_B t2 A2 ht2 heq2 hmin2
        rw [← heq] at hb2
        have ht12 : t1 = t2 := by
          rcases lt_trichotomy t1 t2 with h | h | h
          · exact absurd hb1.1 (hb2.2 t1 h)
          · exact h
          · exact absurd hb2.1 (hb1.2 t2 h)
        have : flipPref t1 (flipPref t1 A1) = flipPref t1 (flipPref t2 A2) :=
          congrArg (flipPref t1) heq
        rwa [← ht12, hflip_invol, hflip_invol] at this
      · intro B hB
        set t0 := Nat.find (htgt_ex B hB)
        have ⟨ht0, heq0, hmin0⟩ := htgt_eq B hB (htgt_ex B hB)
        let A := flipPref t0 B
        have hcB : B.card = M + 1 := (mem_filter.mp hB).2
        have heq0' : 2 * prefCnt B t0 = t0 + 1 := heq0
        have hcA : A.card = M := by dsimp [A]; rw [hflip_card t0 B ht0, hcB]; omega
        have hv0 : viol A t0 := ⟨ht0, by dsimp [A]; rw [hflip_pref t0 t0 B le_rfl ht0]; omega⟩
        have hA : A ∈ bad :=
          mem_filter.mpr ⟨mem_univ A, hcA, fun hg => not_lt_of_ge (hg.2 t0 ht0) hv0.2⟩
        have ht_eq : Nat.find (hbad_ex A hA) = t0 := by
          refine (Nat.find_eq_iff (hbad_ex A hA)).mpr ⟨hv0, fun s hs ⟨_, hlt⟩ => ?_⟩
          dsimp [A] at hlt; rw [hflip_pref t0 s B (le_of_lt hs) ht0] at hlt
          have := hmin0 s hs; omega
        exact ⟨A, hA, by rw [ht_eq]; exact hflip_invol t0 B⟩
    have hcat : (2 * M).choose M = catalanNum M + (2 * M).choose (M + 1) := by
      unfold catalanNum
      have hid : (2 * M).choose (M + 1) * (M + 1) = (2 * M).choose M * M := by
        have h1 := Nat.choose_succ_right_eq (2 * M) M
        have : 2 * M - M = M := by omega
        rw [this] at h1; linarith
      have htot : (2 * M).choose M * (M + 1) =
          (2 * M).choose M + (2 * M).choose (M + 1) * (M + 1) := by linarith
      have hdvd : M + 1 ∣ (2 * M).choose M := ⟨(2 * M).choose M - (2 * M).choose (M + 1), by
        have hle : (2 * M).choose (M + 1) ≤ (2 * M).choose M := by nlinarith
        zify [hle] at htot ⊢; linarith⟩
      rcases hdvd with ⟨q, hq⟩
      have hdiv : (M + 1) * q / (M + 1) = q := Nat.mul_div_cancel_left q (by omega)
      rw [hq, hdiv]
      rw [hq] at htot
      have : (2 * M).choose (M + 1) = q * M := by nlinarith
      rw [this]; ring
    rw [hallM, hbij, htarget] at hpart
    have hgc : good.card = catalanNum M := by omega
    rw [← hgc, Set.ncard_eq_toFinset_card']
    congr 1; ext A; simp [good]

private lemma even_max_occ60_eq_catalan (m : ℕ) :
    {w : Equiv.Perm (Fin (2 * m)) | (occSet60Dual w).ncard = m}.ncard = catalanNum m := by
  classical
  rcases m with _ | m
  · have : {w : Equiv.Perm (Fin 0) | (occSet60Dual w).ncard = 0} = Set.univ := by
      ext w; simp [occSet60Dual]
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    simp [catalanNum]
  · set M := m + 1
    let E : Set ℕ := {i | ∃ r < M, i = 2 * r}
    have hchar : ∀ w : Equiv.Perm (Fin (2 * M)),
        (occSet60Dual w).ncard = M ↔
          (∀ r1 r2 : Fin M, r1 < r2 →
            w ⟨2 * r1.1, by omega⟩ < w ⟨2 * r2.1, by omega⟩ ∧
            w ⟨2 * r1.1 + 1, by omega⟩ < w ⟨2 * r2.1 + 1, by omega⟩) ∧
          (∀ r : Fin M, w ⟨2 * r.1 + 1, by omega⟩ < w ⟨2 * r.1, by omega⟩) := by
      intro w
      rw [nonAdj_even_eq_iff M (occSet60Dual_nonAdj w)]
      constructor
      · intro heq
        have hmem : ∀ r : Fin M, 2 * r.1 ∈ occSet60Dual w := fun r =>
          heq ▸ ⟨r.1, r.2, rfl⟩
        have hpair : ∀ r : Fin M,
            let a : Fin (2 * M) := ⟨2 * r.1, by omega⟩
            let b : Fin (2 * M) := ⟨2 * r.1 + 1, by omega⟩
            w b < w a ∧ (∀ k : Fin (2 * M), k < a → w k < w a) ∧
              (∀ k : Fin (2 * M), b < k → w b < w k) := fun r =>
          (mem_occSet60Dual_iff w ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ rfl).mp (hmem r)
        refine ⟨fun r1 r2 h12 => ⟨(hpair r2).2.1 ⟨2 * r1.1, by omega⟩
            (by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp h12; omega),
          (hpair r1).2.2 ⟨2 * r2.1 + 1, by omega⟩
            (by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp h12; omega)⟩,
          fun r => (hpair r).1⟩
      · rintro ⟨hmono, hdesc⟩
        refine Set.Subset.antisymm ?_ ?_
        · intro i hi
          by_contra hni
          have hodd : ∃ r : Fin M, i = 2 * r.1 + 1 := by
            have hi1 : i + 1 < 2 * M := hi.1
            have : i % 2 = 1 := by
              by_contra hev
              exact hni ⟨i / 2, by omega, by omega⟩
            have hlt_M : i / 2 < M := by omega
            refine ⟨⟨i / 2, hlt_M⟩, ?_⟩; dsimp; omega
          rcases hodd with ⟨r, rfl⟩
          have h1 := ((mem_occSet60Dual_iff w ⟨2 * r.1 + 1, by omega⟩
            ⟨2 * r.1 + 2, hi.1⟩ rfl).mp hi).2.1 ⟨2 * r.1, by omega⟩
            (by rw [Fin.lt_def]; dsimp; omega)
          exact lt_asymm h1 (hdesc r)
        · rintro _ ⟨r, hr, rfl⟩
          let rf : Fin M := ⟨r, hr⟩
          refine (mem_occSet60Dual_iff w ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ rfl).mpr
            ⟨hdesc rf, fun k hk => ?_, fun k hk => ?_⟩
          · have hkr : k.1 < 2 * r := hk
            let q : Fin M := ⟨k.1 / 2, by omega⟩
            have hqr : q < rf := by rw [Fin.lt_def]; dsimp [q, rf]; omega
            by_cases hev : k.1 % 2 = 0
            · have hk_eq : k = ⟨2 * q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
              rw [hk_eq]; exact (hmono q rf hqr).1
            · have hk_eq : k = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
              rw [hk_eq]; exact lt_trans (hdesc q) (hmono q rf hqr).1
          · have hrk : 2 * r + 1 < k.1 := hk
            let q : Fin M := ⟨k.1 / 2, by omega⟩
            have hrq : rf < q := by rw [Fin.lt_def]; dsimp [q, rf]; omega
            by_cases hev : k.1 % 2 = 0
            · have hk_eq : k = ⟨2 * q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
              rw [hk_eq]; exact lt_trans (hmono rf q hrq).2 (hdesc q)
            · have hk_eq : k = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
              rw [hk_eq]; exact (hmono rf q hrq).2
    rw [← ncard_ballotFinsets M]
    let oddSet (w : Equiv.Perm (Fin (2 * M))) : Finset (Fin (2 * M)) :=
      univ.image fun r : Fin M => w ⟨2 * r.1 + 1, by omega⟩
    have hcard_odd : ∀ w, (oddSet w).card = M := fun w => by
      rw [card_image_of_injective _ fun r1 r2 h => by
        have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega)]
      simp
    have hcard_compl : ∀ A : Finset (Fin (2 * M)), A.card = M → Aᶜ.card = M := fun A hA => by
      rw [card_compl, Fintype.card_fin, hA]; omega
    have hballot_iff_iso : ∀ (A : Finset (Fin (2 * M))) (hA : A.card = M),
        IsBallotFinset M A ↔ ∀ r : Fin M,
          ((A.orderIsoOfFin hA) r : Fin (2 * M)) <
            ((Aᶜ.orderIsoOfFin (hcard_compl A hA)) r : Fin (2 * M)) := by
      intro A hA
      set fA := A.orderIsoOfFin hA
      set fB := Aᶜ.orderIsoOfFin (hcard_compl A hA)
      have hcntA : ∀ (r : Fin M) (t : ℕ),
          r.1 < (A.filter fun x : Fin (2 * M) => x.1 < t).card ↔ (fA r : Fin (2 * M)).1 < t := by
        intro r t
        have himg : A.filter (fun x : Fin (2 * M) => x.1 < t) =
            (univ.filter fun s : Fin M =>
              (fA s : Fin (2 * M)).1 < t).image (fun s => (fA s).1) := by
          ext x; simp only [mem_filter, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hx, hxt⟩
            exact ⟨fA.symm ⟨x, hx⟩, by simpa using hxt, by simp⟩
          · rintro ⟨s, hst, rfl⟩; exact ⟨(fA s).2, hst⟩
        rw [himg, card_image_of_injective _ fun s1 s2 h => fA.injective (Subtype.ext h)]
        constructor
        · intro hcard
          by_contra hge
          have hsub : (univ.filter fun s : Fin M => (fA s : Fin (2 * M)).1 < t) ⊆ Iio r := by
            intro s hs
            rw [mem_Iio]
            by_contra hsr
            have hle : (fA r : Fin (2 * M)) ≤ (fA s : Fin (2 * M)) :=
              fA.monotone (not_lt.mp hsr)
            have := (mem_filter.mp hs).2; rw [Fin.le_def] at hle; omega
          have := le_trans (card_le_card hsub) (by simp [Fin.card_Iio] : (Iio r).card ≤ r.1)
          omega
        · intro hrt
          have hsub : Iic r ⊆ univ.filter (fun s : Fin M => (fA s : Fin (2 * M)).1 < t) := by
            intro s hs
            have hle : (fA s : Fin (2 * M)) ≤ (fA r : Fin (2 * M)) :=
              fA.monotone (mem_Iic.mp hs)
            exact mem_filter.mpr ⟨mem_univ s, by rw [Fin.le_def] at hle; omega⟩
          have hci : (Iic r).card = r.1 + 1 := by
            have : Iic r = insert r (Iio r) := by
              ext s; simp [le_iff_eq_or_lt]
            rw [this, card_insert_of_notMem (by simp), Fin.card_Iio]
          have := card_le_card hsub; omega
      have hcntB : ∀ (r : Fin M) (t : ℕ),
          r.1 < (Aᶜ.filter fun x : Fin (2 * M) => x.1 < t).card ↔ (fB r : Fin (2 * M)).1 < t := by
        intro r t
        have himg : Aᶜ.filter (fun x : Fin (2 * M) => x.1 < t) =
            (univ.filter fun s : Fin M =>
              (fB s : Fin (2 * M)).1 < t).image (fun s => (fB s).1) := by
          ext x; simp only [mem_filter, mem_image, mem_univ, true_and]
          exact ⟨fun ⟨hx, hxt⟩ => ⟨fB.symm ⟨x, hx⟩, by simpa using hxt, by simp⟩,
            fun ⟨s, hst, he⟩ => he ▸ ⟨(fB s).2, hst⟩⟩
        rw [himg, card_image_of_injective _ fun s1 s2 h => fB.injective (Subtype.ext h)]
        constructor
        · intro hcard
          by_contra hge
          have hsub : (univ.filter fun s : Fin M => (fB s : Fin (2 * M)).1 < t) ⊆ Iio r := by
            intro s hs; rw [mem_Iio]; by_contra hsr
            have hle : (fB r : Fin (2 * M)) ≤ (fB s : Fin (2 * M)) := fB.monotone (not_lt.mp hsr)
            have := (mem_filter.mp hs).2; rw [Fin.le_def] at hle; omega
          have := le_trans (card_le_card hsub) (by simp [Fin.card_Iio] : (Iio r).card ≤ r.1)
          omega
        · intro hrt
          have hsub : Iic r ⊆ univ.filter (fun s : Fin M => (fB s : Fin (2 * M)).1 < t) := by
            intro s hs
            have hle : (fB s : Fin (2 * M)) ≤ (fB r : Fin (2 * M)) := fB.monotone (mem_Iic.mp hs)
            exact mem_filter.mpr ⟨mem_univ s, by rw [Fin.le_def] at hle; omega⟩
          have hci : (Iic r).card = r.1 + 1 := by
            have : Iic r = insert r (Iio r) := by ext s; simp [le_iff_eq_or_lt]
            rw [this, card_insert_of_notMem (by simp), Fin.card_Iio]
          have := card_le_card hsub; omega
      have hsum_t : ∀ t ≤ 2 * M,
          (A.filter fun x : Fin (2 * M) => x.1 < t).card +
            (Aᶜ.filter fun x : Fin (2 * M) => x.1 < t).card = t := by
        intro t ht
        rw [← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 =>
          (mem_compl.mp (mem_filter.mp h2).1) (mem_filter.mp h1).1)]
        have : (A.filter fun x : Fin (2 * M) => x.1 < t) ∪
            (Aᶜ.filter fun x : Fin (2 * M) => x.1 < t) =
            univ.filter (fun x : Fin (2 * M) => x.1 < t) := by
          ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [this]
        refine (card_bij (fun (x : Fin (2 * M)) _ => x.1)
          (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun i hi => ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) ht⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)).trans (card_range t)
      constructor
      · intro ⟨_, hbal⟩ r
        set t := (fB r : Fin (2 * M)).1 + 1
        have ht : t ≤ 2 * M := (fB r : Fin (2 * M)).2
        have hb_gt : r.1 < (Aᶜ.filter fun x : Fin (2 * M) => x.1 < t).card :=
          (hcntB r t).mpr (Nat.lt_succ_self _)
        have := hbal t ht; have := hsum_t t ht
        have ha_gt : r.1 < (A.filter fun x : Fin (2 * M) => x.1 < t).card := by omega
        have hlt := (hcntA r t).mp ha_gt
        have hne : (fA r : Fin (2 * M)) ≠ (fB r : Fin (2 * M)) := fun h =>
          (mem_compl.mp (fB r).2) (h ▸ (fA r).2)
        exact lt_of_le_of_ne (by rw [Fin.le_def]; omega) hne
      · intro hlt
        refine ⟨hA, fun t ht => ?_⟩
        by_contra hgt
        set cA := (A.filter fun x : Fin (2 * M) => x.1 < t).card
        set cB := (Aᶜ.filter fun x : Fin (2 * M) => x.1 < t).card
        have hs := hsum_t t ht
        have hcAB : cA < cB := by omega
        have hcA_lt : cA < M := by
          have : cB ≤ M := le_trans (card_le_card (filter_subset _ _))
            (le_of_eq (hcard_compl A hA))
          omega
        let r : Fin M := ⟨cA, hcA_lt⟩
        have hb_lt : (fB r : Fin (2 * M)).1 < t := (hcntB r t).mp hcAB
        have ha_lt : (fA r : Fin (2 * M)).1 < t := lt_trans (hlt r) hb_lt
        exact lt_irrefl cA ((hcntA r t).mpr ha_lt)
    refine Set.ncard_congr (fun w _ => oddSet w) ?_ ?_ ?_
    · intro w hw
      rcases (hchar w).mp hw with ⟨hmono, hdesc⟩
      simp only [Set.mem_ofPred]
      have hA := hcard_odd w
      rw [hballot_iff_iso (oddSet w) hA]
      let gA : Fin M ↪o (oddSet w) :=
        OrderEmbedding.ofStrictMono
          (fun r => ⟨w ⟨2 * r.1 + 1, by omega⟩, mem_image.mpr ⟨r, mem_univ r, rfl⟩⟩)
          (fun r1 r2 h => Subtype.mk_lt_mk.mpr (hmono r1 r2 h).2)
      let gB : Fin M ↪o ((oddSet w)ᶜ : Finset (Fin (2 * M))) :=
        OrderEmbedding.ofStrictMono
          (fun r => ⟨w ⟨2 * r.1, by omega⟩, mem_compl.mpr fun hm => by
            rcases mem_image.mp hm with ⟨s, _, hs⟩
            have := congrArg Fin.val (w.injective hs); dsimp at this; omega⟩)
          (fun r1 r2 h => Subtype.mk_lt_mk.mpr (hmono r1 r2 h).1)
      have hiso_eq : ∀ {S : Finset (Fin (2 * M))} (hS : S.card = M) (g : Fin M ↪o S),
          ∀ r : Fin M, (S.orderIsoOfFin hS) r = g r := by
        intro S hS g r
        have hsurj : Function.Surjective g :=
          ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [hS]⟩).2
        let e : Fin M ≃o S :=
          { Equiv.ofBijective g ⟨g.injective, hsurj⟩ with
            map_rel_iff' := g.map_rel_iff' }
        have : S.orderIsoOfFin hS = e := Subsingleton.elim _ _
        rw [this]; rfl
      intro r
      rw [hiso_eq hA gA r, hiso_eq (hcard_compl _ hA) gB r]
      exact hdesc r
    · intro w1 w2 hw1 hw2 heq
      rcases (hchar w1).mp hw1 with ⟨hm1, _⟩
      rcases (hchar w2).mp hw2 with ⟨hm2, _⟩
      have hiso_eq : ∀ {S : Finset (Fin (2 * M))} (hS : S.card = M) (g : Fin M ↪o S),
          ∀ r : Fin M, (S.orderIsoOfFin hS) r = g r := by
        intro S hS g r
        have hsurj : Function.Surjective g :=
          ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [hS]⟩).2
        let e : Fin M ≃o S :=
          { Equiv.ofBijective g ⟨g.injective, hsurj⟩ with
            map_rel_iff' := g.map_rel_iff' }
        have : S.orderIsoOfFin hS = e := Subsingleton.elim _ _
        rw [this]; rfl
      have hodd_eq : ∀ r : Fin M,
          w1 ⟨2 * r.1 + 1, by omega⟩ = w2 ⟨2 * r.1 + 1, by omega⟩ := by
        intro r
        let g1 : Fin M ↪o oddSet w1 := OrderEmbedding.ofStrictMono
          (fun s => ⟨w1 ⟨2 * s.1 + 1, by omega⟩, mem_image.mpr ⟨s, mem_univ s, rfl⟩⟩)
          (fun a b h => Subtype.mk_lt_mk.mpr (hm1 a b h).2)
        let g2 : Fin M ↪o oddSet w1 := OrderEmbedding.ofStrictMono
          (fun s => ⟨w2 ⟨2 * s.1 + 1, by omega⟩, by
            rw [heq]; exact mem_image.mpr ⟨s, mem_univ s, rfl⟩⟩)
          (fun a b h => Subtype.mk_lt_mk.mpr (hm2 a b h).2)
        have h1 := hiso_eq (hcard_odd w1) g1 r
        have h2 := hiso_eq (hcard_odd w1) g2 r
        exact congrArg Subtype.val (h1.symm.trans h2)
      have hev_eq : ∀ r : Fin M,
          w1 ⟨2 * r.1, by omega⟩ = w2 ⟨2 * r.1, by omega⟩ := by
        intro r
        let g1 : Fin M ↪o ((oddSet w1)ᶜ : Finset (Fin (2 * M))) := OrderEmbedding.ofStrictMono
          (fun s => ⟨w1 ⟨2 * s.1, by omega⟩, mem_compl.mpr fun hm => by
            rcases mem_image.mp hm with ⟨t, _, ht⟩
            have := congrArg Fin.val (w1.injective ht); dsimp at this; omega⟩)
          (fun a b h => Subtype.mk_lt_mk.mpr (hm1 a b h).1)
        let g2 : Fin M ↪o ((oddSet w1)ᶜ : Finset (Fin (2 * M))) := OrderEmbedding.ofStrictMono
          (fun s => ⟨w2 ⟨2 * s.1, by omega⟩, mem_compl.mpr fun hm => by
            rw [heq] at hm
            rcases mem_image.mp hm with ⟨t, _, ht⟩
            have := congrArg Fin.val (w2.injective ht); dsimp at this; omega⟩)
          (fun a b h => Subtype.mk_lt_mk.mpr (hm2 a b h).1)
        have hc := hcard_compl (oddSet w1) (hcard_odd w1)
        exact congrArg Subtype.val ((hiso_eq hc g1 r).symm.trans (hiso_eq hc g2 r))
      ext k
      let r : Fin M := ⟨k.1 / 2, by omega⟩
      by_cases hk : k.1 % 2 = 0
      · have hke : k = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hke]; exact congrArg Fin.val (hev_eq r)
      · have hko : k = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hko]; exact congrArg Fin.val (hodd_eq r)
    · intro A hbal
      have hcA : A.card = M := hbal.1
      have hlt := (hballot_iff_iso A hcA).mp hbal
      set fA := A.orderIsoOfFin hcA
      set fB := Aᶜ.orderIsoOfFin (hcard_compl A hcA)
      let fn : Fin (2 * M) → Fin (2 * M) := fun k =>
        if k.1 % 2 = 0 then (fB ⟨k.1 / 2, by omega⟩).1 else (fA ⟨k.1 / 2, by omega⟩).1
      have hinj : Function.Injective fn := by
        intro k1 k2 h
        dsimp only [fn] at h
        by_cases h1 : k1.1 % 2 = 0 <;> by_cases h2 : k2.1 % 2 = 0 <;>
          simp only [h1, h2, ↓reduceIte] at h
        · have := congrArg Fin.val (fB.injective (Subtype.ext h)); dsimp at this
          exact Fin.ext (by omega)
        · exfalso; exact (mem_compl.mp (fB _).2) (h ▸ (fA _).2)
        · exfalso; exact (mem_compl.mp (fB _).2) (h.symm ▸ (fA _).2)
        · have := congrArg Fin.val (fA.injective (Subtype.ext h)); dsimp at this
          exact Fin.ext (by omega)
      let w : Equiv.Perm (Fin (2 * M)) :=
        Equiv.ofBijective fn ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
      have hwev : ∀ r : Fin M, w ⟨2 * r.1, by omega⟩ = (fB r).1 := fun r => by
        change fn ⟨2 * r.1, by omega⟩ = (fB r).1
        have h1 : (2 * r.1) % 2 = 0 := by omega
        have h2 : (⟨(2 * r.1) / 2, by omega⟩ : Fin M) = r := Fin.ext (by dsimp; omega)
        dsimp only [fn]; rw [if_pos h1, h2]
      have hwod : ∀ r : Fin M, w ⟨2 * r.1 + 1, by omega⟩ = (fA r).1 := fun r => by
        change fn ⟨2 * r.1 + 1, by omega⟩ = (fA r).1
        have h1 : ¬(2 * r.1 + 1) % 2 = 0 := by omega
        have h2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin M) = r := Fin.ext (by dsimp; omega)
        dsimp only [fn]; rw [if_neg h1, h2]
      refine ⟨w, (hchar w).mpr ⟨fun r1 r2 h => ?_, fun r => ?_⟩, ?_⟩
      · rw [hwev, hwev, hwod, hwod]
        exact ⟨fB.strictMono h, fA.strictMono h⟩
      · rw [hwod, hwev]; exact hlt r
      · ext x; simp only [oddSet, mem_image, mem_univ, true_and, hwod]
        exact ⟨fun ⟨r, hr⟩ => hr ▸ (fA r).2, fun hx => ⟨fA.symm ⟨x, hx⟩, by simp⟩⟩

/-- Theorem 2: Self-contained iterated suffix value-order-reversal bijection `Psi_n` preserving
exact occurrence-position sets between the duals of Nr. 60 and Nr. 59 (yielding an independent
proof of the distributional equivalence first established by Su, Kitaev, and Zhang,
arXiv:2605.19429, Theorem 6.1), together with exact Fibonacci support cardinality `F(n + 1)` and
Catalan top-degree coefficients `C(m)`. -/
theorem marked_occurrence_bijection_and_support :
    (∀ n : ℕ, ∃ psi : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n),
      ∀ w : Equiv.Perm (Fin n), occSet59Dual (psi w) = occSet60Dual w ∧
        ∀ k : Fin n, ((∀ j : Fin n, j < k → psi w j < psi w k) ↔
          (∀ j : Fin n, j < k → w j < w k))) ∧
    (∀ n : ℕ, meshDistPoly true meshPattern59 n = meshDistPoly true meshPattern60 n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (Set.range (@occSet60Dual n)).ncard = fibSeq (n + 1) ∧
      (Set.range (@occSet59Dual n)).ncard = fibSeq (n + 1)) ∧
    (∀ n k : ℕ, n / 2 < k →
      (meshDistPoly true meshPattern59 n).coeff k = 0 ∧
      (meshDistPoly true meshPattern60 n).coeff k = 0) ∧
    (∀ m : ℕ,
      (meshDistPoly true meshPattern59 (2 * m)).coeff m = catalanNum m ∧
      (meshDistPoly true meshPattern60 (2 * m)).coeff m = catalanNum m) := by
  refine ⟨?_, meshDistPoly_59_eq_60, ?_, ?_, ?_⟩
  · intro n
    refine ⟨psiPrefEquiv n n, fun w => ⟨occSet59Dual_psi n w, fun k => ?_⟩⟩
    exact (psiPref_invariant n le_rfl w).2.1 k k.2
  · intro n hn
    have hrange60 : Set.range (@occSet60Dual n) = {S : Set ℕ | IsNonAdjSet (n - 1) S} := by
      ext S; simp only [Set.mem_range, Set.mem_ofPred]
      exact ⟨fun ⟨w, hw⟩ => hw ▸ occSet60Dual_nonAdj w, exists_perm_occSet60Dual S⟩
    have hrange59 : Set.range (@occSet59Dual n) = Set.range (@occSet60Dual n) := by
      ext S; simp only [Set.mem_range]
      exact ⟨fun ⟨v, hv⟩ => ⟨(psiPrefEquiv n n).symm v, by
          rw [← occSet59Dual_psi, Equiv.apply_symm_apply, hv]⟩,
        fun ⟨w, hw⟩ => ⟨psiPrefEquiv n n w, (occSet59Dual_psi n w).trans hw⟩⟩
    have hfib : fibSeq (n - 1 + 2) = fibSeq (n + 1) := by congr 1; omega
    rw [hrange59, hrange60, ncard_nonAdjSets, hfib]
    exact ⟨rfl, rfl⟩
  · intro n k hk
    rw [meshDistPoly_59_eq_60]
    suffices h : (meshDistPoly true meshPattern60 n).coeff k = 0 from ⟨h, h⟩
    rw [meshDistPoly_60_eq_dual]
    unfold meshDistPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ncard_occ_pat60Dual, Polynomial.coeff_X_pow]
    have hle : (occSet60Dual w).ncard ≤ n / 2 := by
      rcases n with _ | n'
      · have : occSet60Dual w = ∅ := by ext i; simp [occSet60Dual]
        simp [this]
      · have := nonAdj_ncard_le n' (occSet60Dual_nonAdj w)
        omega
    have hne : k ≠ (occSet60Dual w).ncard := by omega
    simp [hne]
  · intro m
    rw [meshDistPoly_59_eq_60]
    suffices h : (meshDistPoly true meshPattern60 (2 * m)).coeff m = catalanNum m from ⟨h, h⟩
    classical
    rw [meshDistPoly_60_eq_dual]
    unfold meshDistPoly
    rw [Polynomial.finsetSum_coeff]
    simp only [ncard_occ_pat60Dual, Polynomial.coeff_X_pow]
    rw [← even_max_occ60_eq_catalan m, Set.ncard_eq_toFinset_card']
    have : (∑ w : Equiv.Perm (Fin (2 * m)),
        if m = (occSet60Dual w).ncard then (1 : ℕ) else 0) =
        (univ.filter fun w : Equiv.Perm (Fin (2 * m)) => (occSet60Dual w).ncard = m).card := by
      rw [card_filter]
      exact sum_congr rfl fun w _ => by
        by_cases h : (occSet60Dual w).ncard = m
        · simp [h]
        · have h' : m ≠ (occSet60Dual w).ncard := Ne.symm h; simp [h, h']
    rw [this]; congr 1; ext w; simp

/-- Theorem 3 (Sara Billey's OEIS A399986 conjecture; Billey, Chau, and Liu, arXiv:2610.31795,
Section 5, Problem (a) for `k = 3`): for every `n >= 0`, the number of distinct `3`-inversion
sets in the symmetric group on `n` elements equals the number of permutations avoiding the
length-`2` mesh pattern Nr. 59 and the number avoiding Nr. 60 in Table 12 of Hilmarsson,
Jonsdottir, Sigurdardottir, Vidarsdottir, and Ulfarsson (2015). -/
theorem oeis_a399986 :
    ∀ n : ℕ, a399986 n = meshAvoidCount meshPattern59 n ∧
      a399986 n = meshAvoidCount meshPattern60 n := by
  intro n
  have h59_60 : meshAvoidCount meshPattern59 n = meshAvoidCount meshPattern60 n := by
    rw [meshAvoidCount_eq_gen, meshAvoidCount_eq_gen, genMeshAvoidCount_eq_coeff_zero,
      genMeshAvoidCount_eq_coeff_zero, meshDistPoly_59_eq_60]
  suffices h60 : a399986 n = meshAvoidCount meshPattern60 n from ⟨h60.trans h59_60.symm, h60⟩
  rw [meshAvoidCount_eq_gen, genMeshAvoidCount_eq_coeff_zero, meshDistPoly_60_eq_dual,
    ← genMeshAvoidCount_eq_coeff_zero]
  unfold a399986 genMeshAvoidCount
  refine (Set.ncard_congr (fun u _ => inv3Set u) ?_ ?_ ?_).symm
  · intro u _; exact ⟨u, rfl⟩
  · intro u1 u2 h1 h2 h3
    have ho1 : occSet60Dual u1 = ∅ := by
      ext i; simp only [Set.mem_empty_iff_false, iff_false]
      intro hi; exact h1 ⟨i, by have := hi.1; omega⟩ ⟨i + 1, hi.1⟩
        ((isMesh2Occ_pat60Dual_iff u1 _ _).mpr ⟨rfl, hi⟩)
    have ho2 : occSet60Dual u2 = ∅ := by
      ext i; simp only [Set.mem_empty_iff_false, iff_false]
      intro hi; exact h2 ⟨i, by have := hi.1; omega⟩ ⟨i + 1, hi.1⟩
        ((isMesh2Occ_pat60Dual_iff u2 _ _).mpr ⟨rfl, hi⟩)
    exact perm_eq_of_inv2Set_eq (Set.Subset.antisymm
      (inv2Set_subset_of_occ60_empty ho1 h3) (inv2Set_subset_of_occ60_empty ho2 h3.symm))
  · rintro _ ⟨w, rfl⟩
    rcases exists_reflTransGen_normal w with ⟨u, hu, hrt⟩
    refine ⟨u, fun a b hab => ?_, (reflTransGen_inv3Set hrt).symm⟩
    have := ((isMesh2Occ_pat60Dual_iff u a b).mp hab).2
    simp [hu] at this

end

open Finset Filter

section

private def occSet60Trunc (m s : ℕ) (w : Equiv.Perm (Fin m)) : Set ℕ :=
  {i | i ∈ occSet60Dual w ∧ ∀ b : Fin m, b.1 = i + 1 → (w b).1 < s}

private noncomputable def truncDistPoly (m s : ℕ) : Polynomial ℕ :=
  ∑ w : Equiv.Perm (Fin m), Polynomial.X ^ (occSet60Trunc m s w).ncard

private lemma occSet60Trunc_finite (m s : ℕ) (w : Equiv.Perm (Fin m)) :
    (occSet60Trunc m s w).Finite :=
  (Set.finite_lt_nat m).subset fun _ hi => Nat.lt_of_succ_lt hi.1.1

private lemma occSet60Trunc_min (m s : ℕ) (w : Equiv.Perm (Fin m)) :
    occSet60Trunc m (min s m) w = occSet60Trunc m s w := by
  ext i
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun b hb => (lt_min_iff.mp (h2 b hb)).1⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun b hb => lt_min (h2 b hb) (w b).2⟩⟩

private lemma truncDistPoly_min (m s : ℕ) :
    truncDistPoly m (min s m) = truncDistPoly m s := by
  simp only [truncDistPoly, occSet60Trunc_min]

private lemma occSet60Trunc_diag (n : ℕ) (w : Equiv.Perm (Fin n)) :
    occSet60Trunc n n w = occSet60Dual w := by
  ext i
  exact ⟨fun h => h.1, fun h => ⟨h, fun b _ => (w b).2⟩⟩

private lemma truncDistPoly_zero (s : ℕ) : truncDistPoly 0 s = 1 := by
  unfold truncDistPoly
  have hempty : ∀ w : Equiv.Perm (Fin 0), occSet60Trunc 0 s w = ∅ := by
    intro w; ext i; simp only [occSet60Trunc, occSet60Dual, Set.mem_ofPred, Set.mem_empty_iff_false,
      iff_false]; omega
  simp [hempty]

private lemma truncDistPoly_succ_zero (m : ℕ) :
    truncDistPoly (m + 1) 0 = Polynomial.C (m + 1).factorial := by
  unfold truncDistPoly
  have hempty : ∀ w : Equiv.Perm (Fin (m + 1)), occSet60Trunc (m + 1) 0 w = ∅ := by
    intro w; ext i
    simp only [occSet60Trunc, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact Nat.not_lt_zero _ (h2 ⟨i + 1, h1.1⟩ rfl)
  simp [hempty, Fintype.card_perm, Fintype.card_fin]

private lemma card_inj_fun : ∀ (r : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
    (univ.filter fun f : Fin r → α => Function.Injective f).card =
      (Fintype.card α).choose r * r.factorial
  | 0, α, _, _ => by
    have htriv : ∀ f : Fin 0 → α, Function.Injective f := fun _ x => Fin.elim0 x
    simp [htriv]
  | r + 1, α, _, _ => by
    have hpart : (univ.filter fun f : Fin (r + 1) → α => Function.Injective f).card =
        ∑ a : α, (univ.filter fun f : Fin (r + 1) → α =>
          Function.Injective f ∧ f 0 = a).card := by
      rw [← card_biUnion]
      · congr 1; ext f; simp
      · intro a _ b _ hab
        simp only [disjoint_left, mem_filter, mem_univ, true_and]
        rintro f ⟨_, rfl⟩ ⟨_, hfb⟩; exact hab hfb
    rw [hpart]
    have hfib : ∀ a : α,
        (univ.filter fun f : Fin (r + 1) → α => Function.Injective f ∧ f 0 = a).card =
          (Fintype.card α - 1).choose r * r.factorial := by
      intro a
      let β := {x : α // x ≠ a}
      have hcardβ : Fintype.card β = Fintype.card α - 1 := by
        simp [β, Fintype.card_subtype_compl]
      rw [← hcardβ, ← card_inj_fun r (α := β)]
      refine card_bij
        (fun f hf => fun i : Fin r =>
          ⟨f i.succ, fun h => Fin.succ_ne_zero i ((mem_filter.mp hf).2.1
            (h.trans (mem_filter.mp hf).2.2.symm))⟩)
        (fun f hf => mem_filter.mpr ⟨mem_univ _, fun i j hij =>
          Fin.succ_injective _ ((mem_filter.mp hf).2.1 (congrArg Subtype.val hij))⟩)
        (fun f1 hf1 f2 hf2 heq => by
          funext k
          refine Fin.cases ?_ ?_ k
          · exact (mem_filter.mp hf1).2.2.trans (mem_filter.mp hf2).2.2.symm
          · intro i; exact congrArg Subtype.val (congrFun heq i))
        (fun g hg => by
          let f : Fin (r + 1) → α := Fin.cases a (fun i => (g i).1)
          refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩, funext fun _ => rfl⟩
          intro k1 k2 hk
          induction k1 using Fin.cases with
          | zero =>
            induction k2 using Fin.cases with
            | zero => rfl
            | succ j => exact absurd hk.symm (g j).2
          | succ i =>
            induction k2 using Fin.cases with
            | zero => exact absurd hk (g i).2
            | succ j =>
              exact congrArg Fin.succ ((mem_filter.mp hg).2 (Subtype.ext hk)))
    simp only [hfib, sum_const, card_univ, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
    · simp [h0]
    · obtain ⟨M, hM⟩ : ∃ M, Fintype.card α = M + 1 := ⟨Fintype.card α - 1, by omega⟩
      rw [hM, Nat.add_sub_cancel, ← mul_assoc, Nat.add_one_mul_choose_eq,
        mul_assoc, Nat.factorial_succ]

private lemma card_fin_ge (m c : ℕ) :
    Fintype.card {x : Fin m // c ≤ x.1} = m - c := by
  rw [Fintype.card_subtype]
  refine (card_bij (fun (x : Fin m) _ => x.1)
    (fun x hx => mem_Ico.mpr ⟨(mem_filter.mp hx).2, x.2⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, (mem_Ico.mp hk).2⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hk).1⟩, rfl⟩)).trans ?_
  simp

private lemma strictMono_fin_le {j : ℕ} {f : Fin j → ℕ} (hf : StrictMono f) (y : Fin j) :
    y.1 ≤ f y := by
  obtain ⟨k, hk⟩ : ∃ k, y.1 = k := ⟨y.1, rfl⟩
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    let y' : Fin j := ⟨k, by omega⟩
    have hlt : f y' < f y := hf (show y' < y by rw [Fin.lt_def]; dsimp [y']; omega)
    have hle : k ≤ f y' := ih y' rfl
    omega

private lemma orderIso_compl_lt_iff {m j r : ℕ} (S : Finset (Fin m))
    (hc : (Sᶜ : Finset (Fin m)).card = j) (hrm : r ≤ m) (hS : ∀ x ∈ S, r ≤ x.1)
    (y : Fin j) :
    (((Sᶜ : Finset (Fin m)).orderIsoOfFin hc y : Fin m).1 < r) ↔ y.1 < r := by
  set e := (Sᶜ : Finset (Fin m)).orderIsoOfFin hc
  have hmono : StrictMono (fun z : Fin j => (e z : Fin m).1) :=
    fun a b hab => Fin.lt_def.mp (Subtype.mk_lt_mk.mp (e.strictMono hab))
  constructor
  · intro h; exact lt_of_le_of_lt (strictMono_fin_le hmono y) h
  · intro hyr
    by_contra hge
    have hre : r ≤ (e y : Fin m).1 := Nat.le_of_not_lt hge
    have hmem : ∀ t : Fin r, (⟨t.1, lt_of_lt_of_le t.2 hrm⟩ : Fin m) ∈ Sᶜ :=
      fun t => mem_compl.mpr fun hs => Nat.not_lt.mpr (hS _ hs) t.2
    let g : Fin r → Fin j := fun t => e.symm ⟨⟨t.1, lt_of_lt_of_le t.2 hrm⟩, hmem t⟩
    have hg : StrictMono g := fun t1 t2 ht =>
      e.symm.strictMono (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr ht))
    let tmax : Fin r := ⟨y.1, hyr⟩
    have hle : y.1 ≤ (g tmax).1 := strictMono_fin_le (fun a b h => Fin.lt_def.mp (hg h)) tmax
    have hlt : g tmax < y := by
      rw [← e.symm_apply_apply y]
      exact e.symm.strictMono (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr (lt_of_lt_of_le hyr hre)))
    exact Nat.not_lt.mpr hle (Fin.lt_def.mp hlt)

private lemma compl_img_card {m j : ℕ} (hj : j ≤ m) (g : Fin (m - j) → Fin m)
    (hg : Function.Injective g) :
    ((univ.image g)ᶜ : Finset (Fin m)).card = j := by
  rw [card_compl, Fintype.card_fin, card_image_of_injective _ hg, card_fin]
  omega

private noncomputable def asmFun {m j : ℕ} (hj : j ≤ m)
    (g : Fin (m - j) → Fin m) (hg : Function.Injective g)
    (u : Equiv.Perm (Fin j)) (k : Fin (m + 1)) : Fin (m + 1) :=
  if h1 : k.1 < j then
    Fin.castSucc (((univ.image g)ᶜ.orderIsoOfFin (compl_img_card hj g hg) (u ⟨k.1, h1⟩)).1)
  else if h2 : k.1 = j then
    Fin.last m
  else
    Fin.castSucc (g ⟨k.1 - j - 1, by omega⟩)

private lemma assembleFun_injective {m j : ℕ} (hj : j ≤ m)
    (g : Fin (m - j) → Fin m) (hg : Function.Injective g)
    (u : Equiv.Perm (Fin j)) :
    Function.Injective (asmFun hj g hg u) := by
  set S := univ.image g
  set e := (Sᶜ : Finset (Fin m)).orderIsoOfFin (compl_img_card hj g hg)
  intro k1 k2 heq
  unfold asmFun at heq
  by_cases h1 : k1.1 < j <;> by_cases h2 : k2.1 < j
  · simp only [h1, h2, ↓reduceDIte] at heq
    have h := u.injective (e.injective (Subtype.ext (Fin.castSucc_injective m heq)))
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · by_cases h2' : k2.1 = j
    · simp only [h1, h2', ↓reduceDIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; omega)
    · simp only [h1, h2, h2', ↓reduceDIte] at heq
      have hsub := Fin.castSucc_injective m heq
      have hnc := mem_compl.mp (e (u ⟨k1.1, h1⟩)).2
      exact absurd (hsub ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩) hnc
  · by_cases h1' : k1.1 = j
    · simp only [h1', h2, ↓reduceDIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; omega)
    · simp only [h1, h1', h2, ↓reduceDIte] at heq
      have hsub := Fin.castSucc_injective m heq
      have hnc := mem_compl.mp (e (u ⟨k2.1, h2⟩)).2
      exact absurd (hsub.symm ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩) hnc
  · by_cases h1' : k1.1 = j <;> by_cases h2' : k2.1 = j
    · exact Fin.ext (h1'.trans h2'.symm)
    · simp only [h1', h2, h2', ↓reduceDIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; omega)
    · simp only [h1, h1', h2', ↓reduceDIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; omega)
    · simp only [h1, h1', h2, h2', ↓reduceDIte] at heq
      have := congrArg Fin.val (hg (Fin.castSucc_injective m heq))
      dsimp at this
      exact Fin.ext (by omega)

private noncomputable def asmPerm {m j : ℕ} (hj : j ≤ m)
    (g : Fin (m - j) → Fin m) (hg : Function.Injective g)
    (u : Equiv.Perm (Fin j)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (asmFun hj g hg u)
    ((Finite.injective_iff_bijective).mp (assembleFun_injective hj g hg u))

private lemma asmPerm_app {m j : ℕ} (hj : j ≤ m)
    (g : Fin (m - j) → Fin m) (hg : Function.Injective g)
    (u : Equiv.Perm (Fin j)) (k : Fin (m + 1)) :
    asmPerm hj g hg u k = asmFun hj g hg u k := rfl

private lemma assemblePerm_inj {m j : ℕ} (hj : j ≤ m)
    {g1 g2 : Fin (m - j) → Fin m} (hg1 : Function.Injective g1) (hg2 : Function.Injective g2)
    {u1 u2 : Equiv.Perm (Fin j)}
    (heq : asmPerm hj g1 hg1 u1 = asmPerm hj g2 hg2 u2) :
    g1 = g2 ∧ u1 = u2 := by
  have hg : g1 = g2 := by
    funext p
    let k : Fin (m + 1) := ⟨j + 1 + p.1, by omega⟩
    have hk := congrArg (fun w => w k) heq
    have h1 : ¬k.1 < j := by dsimp [k]; omega
    have h2 : ¬k.1 = j := by dsimp [k]; omega
    simp only [asmPerm_app, asmFun, h1, h2, ↓reduceDIte] at hk
    have hp : (⟨k.1 - j - 1, by omega⟩ : Fin (m - j)) = p := Fin.ext (by dsimp [k]; omega)
    simpa [hp] using Fin.castSucc_injective m hk
  subst hg
  refine ⟨rfl, ?_⟩
  ext x
  let k : Fin (m + 1) := ⟨x.1, by omega⟩
  have hk := congrArg (fun w => w k) heq
  have h1 : k.1 < j := x.2
  simp only [asmPerm_app, asmFun, h1, ↓reduceDIte] at hk
  have := ((univ.image g1)ᶜ.orderIsoOfFin (compl_img_card hj g1 hg1)).injective
    (Subtype.ext (Fin.castSucc_injective m hk))
  exact congrArg Fin.val this

private lemma assemblePerm_surj {m j : ℕ} (hj : j ≤ m)
    (w : Equiv.Perm (Fin (m + 1))) (hwj : w ⟨j, by omega⟩ = Fin.last m) :
    ∃ (g : Fin (m - j) → Fin m) (hg : Function.Injective g) (u : Equiv.Perm (Fin j)),
      asmPerm hj g hg u = w := by
  have hne_last : ∀ k : Fin (m + 1), k.1 ≠ j → (w k).1 < m := by
    intro k hk
    by_contra hge
    have hlast : w k = Fin.last m := Fin.ext (by dsimp [Fin.last]; have := (w k).2; omega)
    exact hk (congrArg Fin.val (w.injective (hlast.trans hwj.symm)))
  let g : Fin (m - j) → Fin m := fun p =>
    ⟨(w ⟨j + 1 + p.1, by omega⟩).1, hne_last ⟨j + 1 + p.1, by omega⟩ (by dsimp; omega)⟩
  have hg : Function.Injective g := fun p1 p2 hp => by
    have : w ⟨j + 1 + p1.1, by omega⟩ = w ⟨j + 1 + p2.1, by omega⟩ :=
      Fin.ext (by simpa [g] using congrArg Fin.val hp)
    have := congrArg Fin.val (w.injective this); dsimp at this
    exact Fin.ext (by omega)
  set e := ((univ.image g)ᶜ : Finset (Fin m)).orderIsoOfFin (compl_img_card hj g hg)
  have hpref_mem : ∀ x : Fin j,
      (⟨(w ⟨x.1, by omega⟩).1, hne_last ⟨x.1, by omega⟩ (by dsimp; omega)⟩ : Fin m) ∈
        (univ.image g)ᶜ := by
    intro x
    refine mem_compl.mpr fun hm => ?_
    rcases mem_image.mp hm with ⟨p, _, hp⟩
    have : w ⟨j + 1 + p.1, by omega⟩ = w ⟨x.1, by omega⟩ :=
      Fin.ext (by simpa [g] using congrArg Fin.val hp)
    have := congrArg Fin.val (w.injective this); dsimp at this; omega
  let ufun : Fin j → Fin j := fun x =>
    e.symm ⟨⟨(w ⟨x.1, by omega⟩).1, hne_last ⟨x.1, by omega⟩ (by dsimp; omega)⟩, hpref_mem x⟩
  have huinj : Function.Injective ufun := fun x1 x2 hx => by
    have := congrArg (fun z => z.1.1) (e.symm.injective hx)
    dsimp at this
    have hw : w ⟨x1.1, by omega⟩ = w ⟨x2.1, by omega⟩ := Fin.ext this
    exact Fin.ext (by simpa using congrArg Fin.val (w.injective hw))
  let u : Equiv.Perm (Fin j) := Equiv.ofBijective ufun (Finite.injective_iff_bijective.mp huinj)
  refine ⟨g, hg, u, ?_⟩
  ext k
  rw [asmPerm_app]
  unfold asmFun
  by_cases h1 : k.1 < j
  · simp only [h1, ↓reduceDIte]
    change ((e (e.symm _)).1 : Fin m).1 = (w k).1
    rw [e.apply_symm_apply]
  · by_cases h2 : k.1 = j
    · rw [dif_neg h1, dif_pos h2]
      have hke : k = ⟨j, by omega⟩ := Fin.ext h2
      exact congrArg Fin.val (hwj.symm.trans (congrArg w hke.symm))
    · simp only [h1, h2, ↓reduceDIte]
      have hk : (⟨j + 1 + (k.1 - j - 1), by omega⟩ : Fin (m + 1)) = k :=
        Fin.ext (by dsimp; omega)
      change (w ⟨j + 1 + (k.1 - j - 1), by omega⟩).1 = (w k).1
      rw [hk]

private lemma occ60T_asm {m j s r : ℕ} (hj : j ≤ m)
    (g : Fin (m - j) → Fin m) (hg : Function.Injective g)
    (u : Equiv.Perm (Fin j))
    (hrm : r ≤ m) (hrs : r ≤ s + 1)
    (hg_ge : ∀ p : Fin (m - j), r ≤ (g p).1)
    (hr_tight : r = s + 1 ∨ (j = m ∧ r = m) ∨ ∃ p : Fin (m - j), (g p).1 = r) :
    let w := asmPerm hj g hg u
    let jHit : Prop := ∃ hjm : j < m,
      (g ⟨0, by omega⟩).1 < s + 1 ∧ ∀ p : Fin (m - j), 0 < p.1 → g ⟨0, by omega⟩ < g p
    (∀ i, i ≠ j → (i ∈ occSet60Trunc (m + 1) (s + 1) w ↔ i ∈ occSet60Trunc j r u)) ∧
    (j ∈ occSet60Trunc (m + 1) (s + 1) w ↔ jHit) := by
  intro w jHit
  set S := univ.image g
  set e := (Sᶜ : Finset (Fin m)).orderIsoOfFin (compl_img_card hj g hg)
  have hS : ∀ x ∈ S, r ≤ x.1 := by
    intro x hx; rcases mem_image.mp hx with ⟨p, _, rfl⟩; exact hg_ge p
  have hpref : ∀ (k : Fin (m + 1)) (hk : k.1 < j),
      w k = Fin.castSucc (e (u ⟨k.1, hk⟩)).1 := fun k hk => by
    simp only [w, asmPerm_app, asmFun, hk, ↓reduceDIte]; rfl
  have hmid : w ⟨j, by omega⟩ = Fin.last m := by
    simp [w, asmPerm_app, asmFun]
  have hsuf : ∀ (k : Fin (m + 1)) (hk : j < k.1),
      w k = Fin.castSucc (g ⟨k.1 - j - 1, by omega⟩) := fun k hk => by
    have h1 : ¬k.1 < j := by omega
    have h2 : ¬k.1 = j := by omega
    simp only [w, asmPerm_app, asmFun, h1, h2, ↓reduceDIte]
  have hmono_e : ∀ y1 y2 : Fin j,
      Fin.castSucc (e y1).1 < Fin.castSucc (e y2).1 ↔ y1 < y2 := fun y1 y2 => by
    rw [Fin.castSucc_lt_castSucc_iff, ← Subtype.mk_lt_mk (p := (· ∈ Sᶜ))]
    exact e.lt_iff_lt
  constructor
  · intro i hij
    by_cases hij_lt : i + 1 < j
    · constructor
      · rintro ⟨⟨_, hocc⟩, htr⟩
        let a : Fin (m + 1) := ⟨i, by omega⟩
        let b : Fin (m + 1) := ⟨i + 1, by omega⟩
        obtain ⟨hba, hl, hr⟩ := hocc a b rfl rfl
        have hba' : u ⟨i + 1, hij_lt⟩ < u ⟨i, by omega⟩ := by
          rw [hpref a (by dsimp [a]; omega), hpref b hij_lt, hmono_e] at hba; exact hba
        have hub_lt : (e (u ⟨i + 1, hij_lt⟩)).1.1 < r := by
          have hbs : (w b).1 < s + 1 := htr b rfl
          rw [hpref b hij_lt] at hbs
          rcases hr_tight with rfl | ⟨rfl, rfl⟩ | ⟨p, hp⟩
          · exact hbs
          · exact (e (u ⟨i + 1, hij_lt⟩)).1.2
          · let kp : Fin (m + 1) := ⟨j + 1 + p.1, by omega⟩
            have hkp := hr kp (by rw [Fin.lt_def]; dsimp [b, kp]; omega)
            rw [hpref b hij_lt, hsuf kp (by dsimp [kp]; omega), Fin.castSucc_lt_castSucc_iff,
              Fin.lt_def] at hkp
            have hkpe : kp.1 = j + 1 + p.1 := rfl
            have hpeq : (⟨kp.1 - j - 1, by omega⟩ : Fin (m - j)) = p :=
              Fin.ext (show kp.1 - j - 1 = p.1 by omega)
            rw [hpeq, hp] at hkp
            exact hkp
        have hub_r : (u ⟨i + 1, hij_lt⟩).1 < r :=
          (orderIso_compl_lt_iff S (compl_img_card hj g hg) hrm hS _).mp hub_lt
        refine ⟨⟨hij_lt, fun a' b' ha' hb' => ?_⟩, fun b' hb' => ?_⟩
        · have hae : a' = ⟨i, by omega⟩ := Fin.ext ha'
          have hbe : b' = ⟨i + 1, hij_lt⟩ := Fin.ext hb'
          refine ⟨by simpa only [← hae, ← hbe] using hba', fun k' hk' => ?_, fun k' hk' => ?_⟩
          · have hk'' : k'.1 < i := ha' ▸ (Fin.lt_def.mp hk')
            have hkl := hl ⟨k'.1, by omega⟩ (Fin.lt_def.mpr hk'')
            rw [hpref ⟨k'.1, by omega⟩ k'.2, hpref a (by dsimp [a]; omega), hmono_e] at hkl
            exact hae.symm ▸ hkl
          · have hk'' : i + 1 < k'.1 := hb' ▸ (Fin.lt_def.mp hk')
            have hkr := hr ⟨k'.1, by omega⟩ (Fin.lt_def.mpr hk'')
            rw [hpref b hij_lt, hpref ⟨k'.1, by omega⟩ k'.2, hmono_e] at hkr
            exact hbe.symm ▸ hkr
        · have hbe : b' = ⟨i + 1, hij_lt⟩ := Fin.ext hb'
          rwa [hbe]
      · rintro ⟨⟨_, hocc⟩, htr⟩
        let a' : Fin j := ⟨i, by omega⟩
        let b' : Fin j := ⟨i + 1, hij_lt⟩
        obtain ⟨hba', hl', hr'⟩ := hocc a' b' rfl rfl
        have hub_lt : (e (u b')).1.1 < r :=
          (orderIso_compl_lt_iff S (compl_img_card hj g hg) hrm hS _).mpr (htr b' rfl)
        refine ⟨⟨by omega, fun a b ha hb => ?_⟩, fun b hb => ?_⟩
        · refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
          · rw [hpref a (by omega), hpref b (by omega), hmono_e]
            have hae : (⟨a.1, by omega⟩ : Fin j) = a' := Fin.ext ha
            have hbe : (⟨b.1, by omega⟩ : Fin j) = b' := Fin.ext hb
            rw [hae, hbe]; exact hba'
          · have hkj : k.1 < j := by have := Fin.lt_def.mp hk; omega
            rw [hpref k hkj, hpref a (by omega), hmono_e]
            have hae : (⟨a.1, by omega⟩ : Fin j) = a' := Fin.ext ha
            rw [hae]; exact hl' ⟨k.1, hkj⟩
              (by rw [Fin.lt_def]; dsimp [a']; rw [Fin.lt_def] at hk; omega)
          · have hbe : (⟨b.1, by omega⟩ : Fin j) = b' := Fin.ext hb
            by_cases hkj : k.1 < j
            · rw [hpref b (by omega), hpref k hkj, hmono_e, hbe]
              exact hr' ⟨k.1, hkj⟩
                (by rw [Fin.lt_def]; dsimp [b']; rw [Fin.lt_def] at hk; omega)
            · by_cases hke : k.1 = j
              · have hwk : w k = Fin.last m := (congrArg w (Fin.ext hke)).trans hmid
                rw [hpref b (by omega), hwk, Fin.lt_def]
                exact (e (u ⟨b.1, by omega⟩)).1.2
              · rw [hpref b (by omega), hsuf k (by omega), Fin.castSucc_lt_castSucc_iff,
                  Fin.lt_def, hbe]
                exact lt_of_lt_of_le hub_lt (hg_ge _)
        · have hbe : (⟨b.1, by omega⟩ : Fin j) = b' := Fin.ext hb
          rw [hpref b (by omega), hbe]
          exact lt_of_lt_of_le hub_lt hrs
    · have hnot_r : i ∉ occSet60Trunc j r u := fun h => hij_lt h.1.1
      simp only [hnot_r, iff_false]
      rintro ⟨⟨him, hocc⟩, _⟩
      obtain ⟨hba, hl, _⟩ := hocc ⟨i, by omega⟩ ⟨i + 1, him⟩ rfl rfl
      by_cases hij1 : i + 1 = j
      · have hbe : (⟨i + 1, him⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext hij1
        rw [hbe, hmid] at hba
        exact Nat.not_lt.mpr (Fin.le_last _) hba
      · have hgt : j < i := by omega
        have := hl ⟨j, by omega⟩ (by rw [Fin.lt_def]; exact hgt)
        rw [hmid] at this
        exact Nat.not_lt.mpr (Fin.le_last _) this
  · constructor
    · rintro ⟨⟨hjm, hocc⟩, htr⟩
      have hjm' : j < m := by omega
      let a : Fin (m + 1) := ⟨j, by omega⟩
      let b : Fin (m + 1) := ⟨j + 1, hjm⟩
      obtain ⟨_, _, hr⟩ := hocc a b rfl rfl
      have hwb : w b = Fin.castSucc (g ⟨0, by omega⟩) := by
        rw [hsuf b (by dsimp [b]; omega)]
        congr 2; exact Fin.ext (by dsimp [b]; omega)
      refine ⟨hjm', ?_, fun p hp => ?_⟩
      · have := htr b rfl; rwa [hwb] at this
      · let kp : Fin (m + 1) := ⟨j + 1 + p.1, by omega⟩
        have hkr := hr kp (by rw [Fin.lt_def]; dsimp [b, kp]; omega)
        rw [hwb, hsuf kp (by dsimp [kp]; omega), Fin.castSucc_lt_castSucc_iff] at hkr
        have hpeq : (⟨kp.1 - j - 1, by omega⟩ : Fin (m - j)) = p :=
          Fin.ext (by dsimp [kp]; omega)
        rwa [hpeq] at hkr
    · rintro ⟨hjm, hg0s, hgmin⟩
      have hjm1 : j + 1 < m + 1 := by omega
      refine ⟨⟨hjm1, fun a b ha hb => ?_⟩, fun b hb => ?_⟩
      · have hae : a = ⟨j, by omega⟩ := Fin.ext ha
        have hwb : w b = Fin.castSucc (g ⟨0, by omega⟩) := by
          rw [hsuf b (by omega)]; congr 2; exact Fin.ext (by dsimp; omega)
        refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
        · rw [hae, hmid, hwb, Fin.lt_def]; exact (g ⟨0, by omega⟩).2
        · rw [hae, hmid, Fin.lt_def]
          have hkj : k.1 < j := by rw [Fin.lt_def] at hk; omega
          rw [hpref k hkj]; exact (e (u ⟨k.1, hkj⟩)).1.2
        · have hbk : j + 1 < k.1 := by rw [Fin.lt_def] at hk; omega
          rw [hwb, hsuf k (by omega), Fin.castSucc_lt_castSucc_iff]
          exact hgmin ⟨k.1 - j - 1, by omega⟩ (by dsimp; omega)
      · rw [hsuf b (by omega)]
        have h0 : (⟨b.1 - j - 1, by omega⟩ : Fin (m - j)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        change (g ⟨b.1 - j - 1, by omega⟩).1 < s + 1
        rwa [h0]

private lemma truncDistPoly_succ_succ (m s : ℕ) :
    truncDistPoly (m + 1) (s + 1) =
      truncDistPoly m (min (s + 1) m) +
      (∑ j ∈ Ico (s + 1) m,
        Polynomial.C ((m - (s + 1)).choose (m - j) * (m - j).factorial) *
          truncDistPoly j (s + 1)) +
      (∑ j ∈ range m,
        ∑ t ∈ Icc 1 (min (s + 1) (j + 1)),
          Polynomial.C ((m - t).choose (m - 1 - j) * (m - 1 - j).factorial) *
            (Polynomial.C (m - 1 - j) + Polynomial.X) *
            truncDistPoly j (t - 1)) := by
  classical
  let term (w : Equiv.Perm (Fin (m + 1))) : Polynomial ℕ :=
    Polynomial.X ^ (occSet60Trunc (m + 1) (s + 1) w).ncard
  let jOf (w : Equiv.Perm (Fin (m + 1))) : ℕ := (w.symm (Fin.last m)).1
  have hjOf_le : ∀ w, jOf w ≤ m := fun w => Nat.lt_succ_iff.mp (w.symm (Fin.last m)).2
  have hw_jOf : ∀ w : Equiv.Perm (Fin (m + 1)),
      w ⟨jOf w, Nat.lt_succ_of_le (hjOf_le w)⟩ = Fin.last m := fun w =>
    w.apply_symm_apply (Fin.last m)
  let setA : Finset (Equiv.Perm (Fin (m + 1))) := univ.filter fun w => jOf w = m
  let setB (j : ℕ) : Finset (Equiv.Perm (Fin (m + 1))) :=
    univ.filter fun w => jOf w = j ∧ ∀ k : Fin (m + 1), j < k.1 → s + 1 ≤ (w k).1
  let setC (j t : ℕ) : Finset (Equiv.Perm (Fin (m + 1))) :=
    univ.filter fun w => jOf w = j ∧
      (∃ k : Fin (m + 1), j < k.1 ∧ (w k).1 = t - 1) ∧
      (∀ k : Fin (m + 1), j < k.1 → t - 1 ≤ (w k).1)
  have hsplit : truncDistPoly (m + 1) (s + 1) =
      (∑ w ∈ setA, term w) +
      (∑ j ∈ Ico (s + 1) m, ∑ w ∈ setB j, term w) +
      (∑ j ∈ range m, ∑ t ∈ Icc 1 (min (s + 1) (j + 1)), ∑ w ∈ setC j t, term w) := by
    have h1 : truncDistPoly (m + 1) (s + 1) =
        (∑ w ∈ setA, term w) + ∑ j ∈ range m, ∑ w ∈ univ.filter (fun w => jOf w = j), term w := by
      unfold truncDistPoly
      have : ∑ j ∈ range (m + 1), ∑ w ∈ univ.filter (fun w => jOf w = j), term w =
          ∑ w : Equiv.Perm (Fin (m + 1)), term w := by
        rw [← sum_biUnion]
        · refine sum_congr ?_ fun _ _ => rfl
          ext w; simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨jOf w, (w.symm (Fin.last m)).2, rfl⟩⟩
        · intro j1 _ j2 _ hne
          simp only [disjoint_left, mem_filter, mem_univ, true_and]
          rintro w rfl h2; exact hne h2
      rw [← this, sum_range_succ, add_comm]
    rw [h1]
    have h2 : ∀ j ∈ range m,
        ∑ w ∈ univ.filter (fun w => jOf w = j), term w =
          (∑ w ∈ setB j, term w) +
          ∑ t ∈ Icc 1 (min (s + 1) (j + 1)), ∑ w ∈ setC j t, term w := by
      intro j hj
      have hjm : j < m := mem_range.mp hj
      let setCtot := univ.filter fun w : Equiv.Perm (Fin (m + 1)) =>
        jOf w = j ∧ ∃ k : Fin (m + 1), j < k.1 ∧ (w k).1 < s + 1
      have hBC : ∑ w ∈ univ.filter (fun w => jOf w = j), term w =
          (∑ w ∈ setB j, term w) + ∑ w ∈ setCtot, term w := by
        rw [← sum_union]
        · refine sum_congr ?_ fun _ _ => rfl
          ext w; simp only [setB, setCtot, mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro hw
            by_cases h : ∀ k : Fin (m + 1), j < k.1 → s + 1 ≤ (w k).1
            · exact Or.inl ⟨hw, h⟩
            · push Not at h; exact Or.inr ⟨hw, h⟩
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        · simp only [setB, setCtot, disjoint_left, mem_filter, mem_univ, true_and]
          rintro w ⟨_, hge⟩ ⟨_, k, hk, hlt⟩; exact Nat.not_lt.mpr (hge k hk) hlt
      rw [hBC]; congr 1
      rw [← sum_biUnion]
      · refine sum_congr ?_ fun _ _ => rfl
        ext w
        simp only [setCtot, setC, mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hwj, k0, hk0, hlt0⟩
          let vals := (univ.filter fun k : Fin (m + 1) => j < k.1).image (fun k => (w k).1)
          have hne : vals.Nonempty :=
            ⟨(w k0).1, mem_image.mpr ⟨k0, mem_filter.mpr ⟨mem_univ _, hk0⟩, rfl⟩⟩
          let μ := vals.min' hne
          have hμ_mem : μ ∈ vals := min'_mem vals hne
          rcases mem_image.mp hμ_mem with ⟨km, hkm, hkm_eq⟩
          have hμ_le : ∀ k : Fin (m + 1), j < k.1 → μ ≤ (w k).1 := fun k hk =>
            min'_le vals _ (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩)
          have hμ_lt : μ < s + 1 := lt_of_le_of_lt (hμ_le k0 hk0) hlt0
          have hμ_j : μ ≤ j := by
            let rest :=
              (univ.filter fun k : Fin (m + 1) => j < k.1 ∧ k ≠ km).image (fun k => (w k).1)
            have hrc : rest.card = m - 1 - j := by
              rw [card_image_of_injective _ fun a b h => w.injective (Fin.ext h)]
              have : (univ.filter fun k : Fin (m + 1) => j < k.1 ∧ k ≠ km) =
                  (univ.filter fun k : Fin (m + 1) => j < k.1).erase km := by
                ext k; simp [and_comm]
              rw [this, card_erase_of_mem hkm]
              have hc1 : (univ.filter fun k : Fin (m + 1) => j < k.1).card = m - j := by
                refine (card_bij (fun (k : Fin (m + 1)) _ => k.1)
                  (fun k hk => mem_Ico.mpr ⟨(mem_filter.mp hk).2, k.2⟩)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun x hx => ⟨⟨x, (mem_Ico.mp hx).2⟩,
                    mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hx).1⟩, rfl⟩)).trans ?_
                simp
              rw [hc1]; omega
            have hrsub : rest ⊆ Ico (μ + 1) m := by
              intro v hv
              rcases mem_image.mp hv with ⟨k, hk, rfl⟩
              obtain ⟨hkj, hkne⟩ := (mem_filter.mp hk).2
              have hle := hμ_le k hkj
              have hne_μ : (w k).1 ≠ μ := fun he =>
                hkne (w.injective (Fin.ext (he.trans hkm_eq.symm)))
              have hne_m : (w k).1 ≠ m := fun he => by
                have hwlast : w ⟨j, by omega⟩ = Fin.last m :=
                  (congrArg w (Fin.ext hwj.symm)).trans (hw_jOf w)
                have : w k = w ⟨j, by omega⟩ :=
                  Fin.ext (he.trans (congrArg Fin.val hwlast).symm)
                have hki := congrArg Fin.val (w.injective this); dsimp at hki; omega
              have := (w k).2
              exact mem_Ico.mpr ⟨by omega, by omega⟩
            have hle_c := card_le_card hrsub
            rw [hrc, Nat.card_Ico] at hle_c
            have hkm_lt : μ < m := by
              have h1 := (w km).2
              have h2 : (w km).1 ≠ m := fun he => by
                have hwlast : w ⟨j, by omega⟩ = Fin.last m :=
                  (congrArg w (Fin.ext hwj.symm)).trans (hw_jOf w)
                have : w km = w ⟨j, by omega⟩ :=
                  Fin.ext (he.trans (congrArg Fin.val hwlast).symm)
                have hki := congrArg Fin.val (w.injective this)
                have := (mem_filter.mp hkm).2; dsimp at hki; omega
              omega
            have hdle : m - 1 - j ≤ m - (μ + 1) := hle_c
            omega
          refine ⟨μ + 1, ⟨by omega, le_min (by omega) (by omega)⟩, hwj,
            ⟨km, (mem_filter.mp hkm).2, hkm_eq⟩, hμ_le⟩
        · rintro ⟨t, ⟨ht1, htm⟩, hwj, ⟨km, hkm, hkme⟩, _⟩
          refine ⟨hwj, km, hkm, ?_⟩
          have : t ≤ s + 1 := (le_min_iff.mp htm).1
          omega
      · intro t1 ht1 t2 ht2 hne
        simp only [setC, disjoint_left, mem_filter, mem_univ, true_and]
        rintro w ⟨_, ⟨k1, hk1, he1⟩, hge1⟩ ⟨_, ⟨k2, hk2, he2⟩, hge2⟩
        have h12 := hge1 k2 hk2
        have h21 := hge2 k1 hk1
        have := (mem_Icc.mp ht1).1
        have := (mem_Icc.mp ht2).1
        omega
    have hB_vanish : ∀ j ∈ range m, j < s + 1 → setB j = ∅ := by
      intro j hj hjs
      have hjm : j < m := mem_range.mp hj
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwj, hge⟩ := (mem_filter.mp hw).2
      have hwl : w ⟨j, by omega⟩ = Fin.last m :=
        (congrArg w (Fin.ext hwj.symm)).trans (hw_jOf w)
      rcases assemblePerm_surj (Nat.le_of_lt hjm) w hwl with ⟨g, hg, u, rfl⟩
      let g' : Fin (m - j) → {x : Fin m // s + 1 ≤ x.1} := fun p =>
        ⟨g p, by
          let kp : Fin (m + 1) := ⟨j + 1 + p.1, by omega⟩
          have h1 : ¬kp.1 < j := by dsimp [kp]; omega
          have h2 : ¬kp.1 = j := by dsimp [kp]; omega
          have hkp := hge kp (by dsimp [kp]; omega)
          simp only [asmPerm_app, asmFun, h1, h2, ↓reduceDIte] at hkp
          have hpe : (⟨kp.1 - j - 1, by omega⟩ : Fin (m - j)) = p :=
            Fin.ext (by dsimp [kp]; omega)
          simpa [hpe] using hkp⟩
      have hg' : Function.Injective g' := fun a b h => hg (congrArg Subtype.val h)
      have hle := Fintype.card_le_of_injective g' hg'
      rw [Fintype.card_fin, card_fin_ge] at hle
      omega
    have hsumB : ∑ j ∈ range m, (∑ w ∈ setB j, term w) =
        ∑ j ∈ Ico (s + 1) m, (∑ w ∈ setB j, term w) := by
      symm
      refine sum_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun j hj hnot => ?_
      have hjs : j < s + 1 := by
        have := mem_range.mp hj
        rw [mem_Ico] at hnot; omega
      rw [hB_vanish j hj hjs, sum_empty]
    rw [sum_congr rfl h2, sum_add_distrib, hsumB, add_assoc]
  rw [hsplit]
  have hA : ∑ w ∈ setA, term w = truncDistPoly m (min (s + 1) m) := by
    let g0 : Fin (m - m) → Fin m := fun p => Fin.elim0 (Nat.sub_self m ▸ p)
    have hg0 : Function.Injective g0 := fun p => Fin.elim0 (Nat.sub_self m ▸ p)
    unfold truncDistPoly
    symm
    refine sum_bij (fun (u : Equiv.Perm (Fin m)) _ => asmPerm (le_refl m) g0 hg0 u)
      (fun u _ => by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hm : asmPerm (le_refl m) g0 hg0 u (Fin.last m) = Fin.last m := by
          rw [asmPerm_app]; unfold asmFun
          have hfl : (Fin.last m).1 = m := rfl
          rw [dif_neg (by rw [hfl]; exact lt_irrefl m), dif_pos hfl]
        have := congrArg (fun x => (asmPerm (le_refl m) g0 hg0 u).symm x) hm
        rw [Equiv.symm_apply_apply] at this
        exact congrArg Fin.val this.symm)
      (fun u1 _ u2 _ h => (assemblePerm_inj (le_refl m) hg0 hg0 h).2)
      (fun w hw => by
        have hwj : jOf w = m := (mem_filter.mp hw).2
        have hwl : w ⟨m, by omega⟩ = Fin.last m :=
          (congrArg w (Fin.ext hwj.symm)).trans (hw_jOf w)
        rcases assemblePerm_surj (le_refl m) w hwl with ⟨g, hg, u, rfl⟩
        have hge : g = g0 := funext fun p => Fin.elim0 (Nat.sub_self m ▸ p)
        subst hge
        exact ⟨u, mem_univ u, rfl⟩)
      (fun u _ => by
        dsimp only [term]; congr 2
        have hocc := occ60T_asm (s := s) (r := min (s + 1) m) (le_refl m) g0 hg0 u
          (min_le_right _ _) (min_le_left _ _)
          (fun p => Fin.elim0 (Nat.sub_self m ▸ p))
          (by
            by_cases h : s + 1 ≤ m
            · exact Or.inl (min_eq_left h)
            · exact Or.inr (Or.inl ⟨rfl, min_eq_right (by omega)⟩))
        symm; ext i
        by_cases him : i = m
        · rw [him]
          have hnm : m ∉ occSet60Trunc m (min (s + 1) m) u := fun h => by
            have := h.1.1; omega
          have hnm' : m ∉ occSet60Trunc (m + 1) (s + 1)
              (asmPerm (le_refl m) g0 hg0 u) := by
            rw [hocc.2]; rintro ⟨h, _⟩; exact lt_irrefl m h
          exact ⟨fun h => absurd h hnm', fun h => absurd h hnm⟩
        · exact hocc.1 i him)
  have hB : ∀ j ∈ Ico (s + 1) m,
      ∑ w ∈ setB j, term w =
        Polynomial.C ((m - (s + 1)).choose (m - j) * (m - j).factorial) *
          truncDistPoly j (s + 1) := by
    intro j hj
    obtain ⟨hsj, hjm⟩ := mem_Ico.mp hj
    let β := {x : Fin m // s + 1 ≤ x.1}
    let G := univ.filter fun f : Fin (m - j) → β => Function.Injective f
    have hcardG : G.card = (m - (s + 1)).choose (m - j) * (m - j).factorial := by
      rw [card_inj_fun, card_fin_ge]
    have hbij : ∑ w ∈ setB j, term w =
        ∑ p ∈ G ×ˢ (univ : Finset (Equiv.Perm (Fin j))),
          Polynomial.X ^ (occSet60Trunc j (s + 1) p.2).ncard := by
      symm
      refine sum_bij
        (fun p hp => asmPerm (Nat.le_of_lt hjm) (fun q => (p.1 q).1)
          (fun a b h => (mem_filter.mp (mem_product.mp hp).1).2 (Subtype.ext h)) p.2)
        (fun p hp => by
          have hg_inj : Function.Injective (fun q => (p.1 q).1) :=
            fun a b h => (mem_filter.mp (mem_product.mp hp).1).2 (Subtype.ext h)
          change asmPerm (Nat.le_of_lt hjm) (fun q => (p.1 q).1) hg_inj p.2 ∈ setB j
          refine mem_filter.mpr ⟨mem_univ _, ?_, fun k hk => ?_⟩
          · set w := asmPerm (Nat.le_of_lt hjm) (fun q => (p.1 q).1) hg_inj p.2
            have hm : w ⟨j, by omega⟩ = Fin.last m := by
              change asmFun (Nat.le_of_lt hjm) (fun q => (p.1 q).1) hg_inj p.2 ⟨j, by omega⟩ =
                Fin.last m
              unfold asmFun
              rw [dif_neg (show ¬(⟨j, by omega⟩ : Fin (m + 1)).1 < j from lt_irrefl j),
                dif_pos (rfl : (⟨j, by omega⟩ : Fin (m + 1)).1 = j)]
            exact congrArg Fin.val ((congrArg w.symm hm).symm.trans (w.symm_apply_apply _))
          · have h1 : ¬k.1 < j := by omega
            have h2 : ¬k.1 = j := by omega
            change s + 1 ≤ (asmFun (Nat.le_of_lt hjm) (fun q => (p.1 q).1) hg_inj p.2 k).1
            unfold asmFun
            rw [dif_neg h1, dif_neg h2]
            exact (p.1 ⟨k.1 - j - 1, by omega⟩).2)
        (fun p1 hp1 p2 hp2 h => by
          obtain ⟨hg, hu⟩ := assemblePerm_inj (Nat.le_of_lt hjm) _ _ h
          exact Prod.ext (funext fun q => Subtype.ext (congrFun hg q)) hu)
        (fun w hw => by
          obtain ⟨hwj, hge⟩ := (mem_filter.mp hw).2
          have hwl : w ⟨j, by omega⟩ = Fin.last m :=
            (congrArg w (Fin.ext hwj.symm)).trans (hw_jOf w)
          rcases assemblePerm_surj (Nat.le_of_lt hjm) w hwl with ⟨g, hg, u, rfl⟩
          let f : Fin (m - j) → β := fun q =>
            ⟨g q, by
              let kq : Fin (m + 1) := ⟨j + 1 + q.1, by omega⟩
              have h1 : ¬kq.1 < j := by dsimp [kq]; omega
              have h2 : ¬kq.1 = j := by dsimp [kq]; omega
              have hkq := hge kq (by dsimp [kq]; omega)
              simp only [asmPerm_app, asmFun, h1, h2, ↓reduceDIte] at hkq
              have hqe : (⟨kq.1 - j - 1, by omega⟩ : Fin (m - j)) = q :=
                Fin.ext (by dsimp [kq]; omega)
              simpa [hqe] using hkq⟩
          have hf : Function.Injective f := fun a b h => hg (congrArg Subtype.val h)
          exact ⟨(f, u), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, mem_univ _⟩, rfl⟩)
        (fun p hp => by
          dsimp only [term]; congr 2
          have hocc := occ60T_asm (s := s) (r := s + 1) (Nat.le_of_lt hjm)
            (fun q => (p.1 q).1)
            (fun a b h => (mem_filter.mp (mem_product.mp hp).1).2 (Subtype.ext h)) p.2
            (by omega) (le_refl _) (fun q => (p.1 q).2) (Or.inl rfl)
          symm; ext i
          by_cases hij : i = j
          · rw [hij]
            have hnj : j ∉ occSet60Trunc j (s + 1) p.2 := fun h => by have := h.1.1; omega
            have hnj' : ¬∃ _ : j < m, (p.1 ⟨0, by omega⟩).1.1 < s + 1 ∧
                ∀ q : Fin (m - j), 0 < q.1 → (p.1 ⟨0, by omega⟩).1 < (p.1 q).1 :=
              fun ⟨_, hlt, _⟩ => Nat.not_lt.mpr (p.1 ⟨0, by omega⟩).2 hlt
            exact ⟨fun h => absurd (hocc.2.mp h) hnj', fun h => absurd h hnj⟩
          · exact hocc.1 i hij)
    rw [hbij, sum_product]; simp only [sum_const, hcardG, nsmul_eq_mul]
    simp [truncDistPoly]
  have hC : ∀ j ∈ range m, ∀ t ∈ Icc 1 (min (s + 1) (j + 1)),
      ∑ w ∈ setC j t, term w =
        Polynomial.C ((m - t).choose (m - 1 - j) * (m - 1 - j).factorial) *
          (Polynomial.C (m - 1 - j) + Polynomial.X) *
          truncDistPoly j (t - 1) := by
    intro j hj t ht
    have hjm : j < m := mem_range.mp hj
    obtain ⟨ht1, htm⟩ := mem_Icc.mp ht
    have hts : t ≤ s + 1 := (le_min_iff.mp htm).1
    have htj : t ≤ j + 1 := (le_min_iff.mp htm).2
    let γ := {x : Fin m // t ≤ x.1}
    let H := univ.filter fun f : Fin (m - 1 - j) → γ => Function.Injective f
    have hcardH : H.card = (m - t).choose (m - 1 - j) * (m - 1 - j).factorial := by
      rw [card_inj_fun, card_fin_ge]
    let μfin : Fin m := ⟨t - 1, by omega⟩
    let insG (f : Fin (m - 1 - j) → γ) (pos : Fin (m - j)) (q : Fin (m - j)) : Fin m :=
      if hq : q.1 < pos.1 then (f ⟨q.1, by omega⟩).1
      else if hqe : q.1 = pos.1 then μfin
      else (f ⟨q.1 - 1, by omega⟩).1
    have hinsG_inj : ∀ f, Function.Injective f → ∀ pos, Function.Injective (insG f pos) := by
      intro f hf pos q1 q2 heq
      dsimp only [insG] at heq
      have hne_μ : ∀ z, (f z).1 ≠ μfin := fun z h => by
        have := (f z).2; have := congrArg Fin.val h; dsimp [μfin] at this; omega
      by_cases h1 : q1.1 < pos.1 <;> by_cases h2 : q2.1 < pos.1
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hf (Subtype.ext heq)))
      · by_cases h2' : q2.1 = pos.1
        · rw [dif_pos h1, dif_neg h2, dif_pos h2'] at heq; exact absurd heq (hne_μ _)
        · simp only [h1, h2, h2', ↓reduceDIte] at heq
          have := congrArg Fin.val (hf (Subtype.ext heq)); dsimp at this; omega
      · by_cases h1' : q1.1 = pos.1
        · rw [dif_neg h1, dif_pos h1', dif_pos h2] at heq; exact absurd heq.symm (hne_μ _)
        · simp only [h1, h1', h2, ↓reduceDIte] at heq
          have := congrArg Fin.val (hf (Subtype.ext heq)); dsimp at this; omega
      · by_cases h1' : q1.1 = pos.1 <;> by_cases h2' : q2.1 = pos.1
        · exact Fin.ext (h1'.trans h2'.symm)
        · rw [dif_neg h1, dif_pos h1', dif_neg h2, dif_neg h2'] at heq
          exact absurd heq.symm (hne_μ _)
        · rw [dif_neg h1, dif_neg h1', dif_neg h2, dif_pos h2'] at heq
          exact absurd heq (hne_μ _)
        · simp only [h1, h1', h2, h2', ↓reduceDIte] at heq
          have := congrArg Fin.val (hf (Subtype.ext heq)); dsimp at this
          exact Fin.ext (by omega)
    let wt (pos : Fin (m - j)) : Polynomial ℕ := if pos.1 = 0 then Polynomial.X else 1
    have hsum_wt : ∑ pos : Fin (m - j), wt pos = Polynomial.C (m - 1 - j) + Polynomial.X := by
      let p0 : Fin (m - j) := ⟨0, by omega⟩
      rw [← add_sum_erase _ _ (mem_univ p0)]
      have h0 : wt p0 = Polynomial.X := if_pos rfl
      have hrest : ∀ pos ∈ (univ : Finset (Fin (m - j))).erase p0, wt pos = 1 := fun pos hp =>
        if_neg fun h => (mem_erase.mp hp).1 (Fin.ext h)
      have hsub' : m - j - 1 = m - 1 - j := by omega
      rw [h0, sum_congr rfl hrest, sum_const, card_erase_of_mem (mem_univ p0), card_fin,
        hsub', nsmul_eq_mul, mul_one, add_comm]; rfl
    let dom := H ×ˢ ((univ : Finset (Fin (m - j))) ×ˢ (univ : Finset (Equiv.Perm (Fin j))))
    have hbij : ∑ w ∈ setC j t, term w =
        ∑ x ∈ dom, wt x.2.1 * Polynomial.X ^ (occSet60Trunc j (t - 1) x.2.2).ncard := by
      symm
      refine sum_bij
        (fun x hx => asmPerm (Nat.le_of_lt hjm) (insG x.1 x.2.1)
          (hinsG_inj x.1 (mem_filter.mp (mem_product.mp hx).1).2 x.2.1) x.2.2)
        (fun x hx => by
          set f := x.1; set pos := x.2.1; set u := x.2.2
          have hf := (mem_filter.mp (mem_product.mp hx).1).2
          set w := asmPerm (Nat.le_of_lt hjm) (insG f pos) (hinsG_inj f hf pos) u
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, fun k hk => ?_⟩
          · have hm : w ⟨j, by omega⟩ = Fin.last m := by
              dsimp only [w]; rw [asmPerm_app]; unfold asmFun
              rw [dif_neg (show ¬(⟨j, by omega⟩ : Fin (m + 1)).1 < j from lt_irrefl j),
                dif_pos (rfl : (⟨j, by omega⟩ : Fin (m + 1)).1 = j)]
            exact congrArg Fin.val ((congrArg w.symm hm).symm.trans (w.symm_apply_apply _))
          · let kp : Fin (m + 1) := ⟨j + 1 + pos.1, by omega⟩
            refine ⟨kp, by dsimp [kp]; omega, ?_⟩
            have h1 : ¬kp.1 < j := by dsimp [kp]; omega
            have h2 : ¬kp.1 = j := by dsimp [kp]; omega
            simp only [w, asmPerm_app, asmFun, h1, h2, ↓reduceDIte]
            have hpe : (⟨kp.1 - j - 1, by omega⟩ : Fin (m - j)) = pos :=
              Fin.ext (by dsimp [kp]; omega)
            rw [hpe]; simp [insG, μfin]
          · have h1 : ¬k.1 < j := by omega
            have h2 : ¬k.1 = j := by omega
            simp only [w, asmPerm_app, asmFun, h1, h2, ↓reduceDIte, insG]
            split_ifs with ha hb
            · exact le_trans (Nat.sub_le t 1) (f _).2
            · rfl
            · exact le_trans (Nat.sub_le t 1) (f _).2)
        (fun x1 hx1 x2 hx2 h => by
          obtain ⟨hg, hu⟩ := assemblePerm_inj (Nat.le_of_lt hjm) _ _ h
          have hpos : x1.2.1 = x2.2.1 := by
            have h1 : insG x1.1 x1.2.1 x1.2.1 = μfin := by simp [insG]
            rw [hg] at h1
            dsimp only [insG] at h1
            split_ifs at h1 with ha hb
            · have hlt' : x1.2.1.1 < m - 1 - j := by
                have := x2.2.1.2; omega
              have h2 := (x2.1 ⟨x1.2.1.1, hlt'⟩).2
              have h1v : (x2.1 ⟨x1.2.1.1, hlt'⟩).1.1 = μfin.1 := congrArg Fin.val h1
              dsimp only [μfin] at h1v; omega
            · exact Fin.ext hb
            · have h2 := (x2.1 ⟨x1.2.1.1 - 1, by omega⟩).2
              have h1v : (x2.1 ⟨x1.2.1.1 - 1, by omega⟩).1.1 = μfin.1 := congrArg Fin.val h1
              dsimp only [μfin] at h1v; omega
          have hf : x1.1 = x2.1 := by
            funext z
            by_cases hz : z.1 < x1.2.1.1
            · let q : Fin (m - j) := ⟨z.1, by omega⟩
              have hq := congrFun hg q
              have hz1 : q.1 < x1.2.1.1 := hz
              have hz2 : q.1 < x2.2.1.1 := hpos ▸ hz1
              simp only [insG, hz1, hz2, ↓reduceDIte] at hq
              exact Subtype.ext hq
            · let q : Fin (m - j) := ⟨z.1 + 1, by omega⟩
              have hq := congrFun hg q
              have hna1 : ¬q.1 < x1.2.1.1 := by dsimp [q]; omega
              have hnb1 : ¬q.1 = x1.2.1.1 := by dsimp [q]; omega
              have hna2 : ¬q.1 < x2.2.1.1 := hpos ▸ hna1
              have hnb2 : ¬q.1 = x2.2.1.1 := hpos ▸ hnb1
              simp only [insG, hna1, hnb1, hna2, hnb2, ↓reduceDIte] at hq
              exact Subtype.ext hq
          exact Prod.ext hf (Prod.ext hpos hu))
        (fun w hw => by
          obtain ⟨hwj, ⟨km, hkm, hkme⟩, hge⟩ := (mem_filter.mp hw).2
          have hwl : w ⟨j, by omega⟩ = Fin.last m :=
            (congrArg w (Fin.ext hwj.symm)).trans (hw_jOf w)
          rcases assemblePerm_surj (Nat.le_of_lt hjm) w hwl with ⟨g, hg, u, rfl⟩
          let pos : Fin (m - j) := ⟨km.1 - j - 1, by omega⟩
          have hgpos : g pos = μfin := by
            have h1 : ¬km.1 < j := by omega
            have h2 : ¬km.1 = j := by omega
            simp only [asmPerm_app, asmFun, h1, h2, ↓reduceDIte] at hkme
            exact Fin.ext hkme
          have hgt : ∀ q : Fin (m - j), q ≠ pos → t ≤ (g q).1 := fun q hq => by
            let kq : Fin (m + 1) := ⟨j + 1 + q.1, by omega⟩
            have h1 : ¬kq.1 < j := by dsimp [kq]; omega
            have h2 : ¬kq.1 = j := by dsimp [kq]; omega
            have hkq := hge kq (by dsimp [kq]; omega)
            simp only [asmPerm_app, asmFun, h1, h2, ↓reduceDIte] at hkq
            have hqe : (⟨kq.1 - j - 1, by omega⟩ : Fin (m - j)) = q :=
              Fin.ext (by dsimp [kq]; omega)
            rw [hqe] at hkq
            have hne : (g q).1 ≠ t - 1 := fun he =>
              hq (hg ((Fin.ext he : g q = μfin).trans hgpos.symm))
            have hlt' : t - 1 < (g q).1 := lt_of_le_of_ne hkq hne.symm
            omega
          let f : Fin (m - 1 - j) → γ := fun z =>
            if hz : z.1 < pos.1 then
              ⟨g ⟨z.1, by omega⟩, hgt ⟨z.1, by omega⟩ (fun h => by
                have := congrArg Fin.val h; dsimp at this; omega)⟩
            else
              ⟨g ⟨z.1 + 1, by omega⟩, hgt ⟨z.1 + 1, by omega⟩ (fun h => by
                have := congrArg Fin.val h; dsimp at this; omega)⟩
          have hf : Function.Injective f := fun z1 z2 hz => by
            have hv := congrArg Subtype.val hz
            dsimp only [f] at hv
            by_cases h1 : z1.1 < pos.1 <;> by_cases h2 : z2.1 < pos.1 <;>
              simp only [h1, h2, ↓reduceDIte] at hv
            · exact Fin.ext (by simpa using congrArg Fin.val (hg hv))
            · have := congrArg Fin.val (hg hv); dsimp at this; omega
            · have := congrArg Fin.val (hg hv); dsimp at this; omega
            · have := congrArg Fin.val (hg hv); dsimp at this; exact Fin.ext (by omega)
          have hins : insG f pos = g := by
            funext q
            dsimp only [insG, f]
            by_cases h1 : q.1 < pos.1
            · simp [h1]
            · by_cases h2 : q.1 = pos.1
              · rw [dif_neg h1, dif_pos h2]
                exact hgpos.symm.trans (congrArg g (Fin.ext h2).symm)
              · have hn : ¬q.1 - 1 < pos.1 := by omega
                simp only [h1, h2, hn, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
          refine ⟨(f, (pos, u)),
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf⟩,
              mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩, ?_⟩
          ext k; simp only [asmPerm_app, asmFun, hins])
        (fun x hx => by
          set f := x.1; set pos := x.2.1; set u := x.2.2
          have hf := (mem_filter.mp (mem_product.mp hx).1).2
          have hge_ins : ∀ q : Fin (m - j), t - 1 ≤ (insG f pos q).1 := fun q => by
            dsimp only [insG, μfin]
            split_ifs with ha hb
            · exact le_trans (Nat.sub_le t 1) (f ⟨q.1, by have := pos.2; omega⟩).2
            · rfl
            · exact le_trans (Nat.sub_le t 1) (f ⟨q.1 - 1, by have := q.2; omega⟩).2
          have hocc := occ60T_asm (s := s) (r := t - 1) (Nat.le_of_lt hjm)
            (insG f pos) (hinsG_inj f hf pos) u (by omega) (by omega) hge_ins
            (Or.inr (Or.inr ⟨pos, by simp [insG, μfin]⟩))
          have hnj_u : j ∉ occSet60Trunc j (t - 1) u := fun h => by have := h.1.1; omega
          dsimp only [term, wt]
          by_cases hp0 : pos.1 = 0
          · have hj_in : j ∈ occSet60Trunc (m + 1) (s + 1)
                (asmPerm (Nat.le_of_lt hjm) (insG f pos) (hinsG_inj f hf pos) u) := by
              rw [hocc.2]
              have hg0 : insG f pos ⟨0, by omega⟩ = μfin := by
                dsimp only [insG]
                rw [dif_neg (show ¬(0 : ℕ) < pos.1 by omega), dif_pos hp0.symm]
              refine ⟨hjm, by rw [hg0]; dsimp [μfin]; omega, fun q hq => ?_⟩
              rw [hg0, Fin.lt_def]
              have hna : ¬q.1 < pos.1 := by omega
              have hnb : ¬q.1 = pos.1 := by omega
              simp only [insG, hna, hnb, ↓reduceDIte, μfin]
              have := (f ⟨q.1 - 1, by omega⟩).2; omega
            have hset : occSet60Trunc (m + 1) (s + 1)
                  (asmPerm (Nat.le_of_lt hjm) (insG f pos) (hinsG_inj f hf pos) u) =
                insert j (occSet60Trunc j (t - 1) u) := by
              ext i
              by_cases hij : i = j
              · subst hij; simp [hj_in]
              · simp [hij, hocc.1 i hij]
            rw [if_pos hp0, hset, Set.ncard_insert_of_notMem hnj_u (occSet60Trunc_finite _ _ _),
              pow_succ']
          · have hj_out : j ∉ occSet60Trunc (m + 1) (s + 1)
                (asmPerm (Nat.le_of_lt hjm) (insG f pos) (hinsG_inj f hf pos) u) := by
              rw [hocc.2]; rintro ⟨_, _, hmin⟩
              have hlt := hmin pos (by omega)
              have h0lt : (0 : ℕ) < pos.1 := by omega
              have hg0 : t ≤ (insG f pos ⟨0, by omega⟩).1 := by
                simp only [insG, h0lt, ↓reduceDIte]; exact (f ⟨0, by omega⟩).2
              have hgp : (insG f pos pos).1 = t - 1 := by simp [insG, μfin]
              rw [Fin.lt_def, hgp] at hlt; omega
            have hset : occSet60Trunc (m + 1) (s + 1)
                  (asmPerm (Nat.le_of_lt hjm) (insG f pos) (hinsG_inj f hf pos) u) =
                occSet60Trunc j (t - 1) u := by
              ext i
              by_cases hij : i = j
              · subst hij; simp [hj_out, hnj_u]
              · exact hocc.1 i hij
            rw [if_neg hp0, one_mul, hset])
    rw [hbij, sum_product]; simp only [sum_const, hcardH, nsmul_eq_mul, sum_product]
    have hfact : ∑ pos : Fin (m - j), ∑ u : Equiv.Perm (Fin j),
          wt pos * Polynomial.X ^ (occSet60Trunc j (t - 1) u).ncard =
        (Polynomial.C (m - 1 - j) + Polynomial.X) * truncDistPoly j (t - 1) := by
      simp only [← mul_sum, ← sum_mul, hsum_wt]; rfl
    rw [hfact]; simp [mul_assoc]
  rw [hA, sum_congr rfl hB, sum_congr rfl fun j hj => sum_congr rfl (hC j hj)]

private lemma bivarDistTable_eq_trunc :
    ∀ (bound m s : ℕ), m ≤ bound → bivarDistTable bound m s = truncDistPoly m s
  | 0, m, s, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; rw [bivarDistTable, truncDistPoly_zero]
  | bound + 1, 0, s, _ => by rw [bivarDistTable, truncDistPoly_zero]
  | bound + 1, m + 1, 0, _ => by rw [bivarDistTable, truncDistPoly_succ_zero]
  | bound + 1, m + 1, s + 1, hm => by
    rw [bivarDistTable, truncDistPoly_succ_succ,
      bivarDistTable_eq_trunc bound m _ (by omega)]
    congr 1
    · congr 1
      refine sum_congr rfl fun j hj => ?_
      have hjm : j < m := (mem_Ico.mp hj).2
      rw [bivarDistTable_eq_trunc bound j _ (by omega)]
    · refine sum_congr rfl fun j hj => sum_congr rfl fun t _ => ?_
      have hjm : j < m := mem_range.mp hj
      rw [bivarDistTable_eq_trunc bound j _ (by omega)]

private lemma bivarDistTable_coeff_zero :
    ∀ (bound m s : ℕ), (bivarDistTable bound m s).coeff 0 = bivarAvoidTable bound m s
  | 0, m, s => by simp [bivarDistTable, bivarAvoidTable]
  | bound + 1, 0, s => by simp [bivarDistTable, bivarAvoidTable]
  | bound + 1, m + 1, 0 => by simp [bivarDistTable, bivarAvoidTable]
  | bound + 1, m + 1, s + 1 => by
    rw [bivarDistTable, bivarAvoidTable]
    simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      bivarDistTable_coeff_zero bound m (min (s + 1) m)]
    congr 1
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_C_mul, bivarDistTable_coeff_zero]
    · have hterm : ∀ j t : ℕ,
          (Polynomial.C ((m - t).choose (m - 1 - j) * (m - 1 - j).factorial) *
            (Polynomial.C (m - 1 - j) + Polynomial.X) *
            bivarDistTable bound j (t - 1)).coeff 0 =
          (m - 1 - j) * (m - 1 - j).factorial *
            ((m - t).choose (m - 1 - j) * bivarAvoidTable bound j (t - 1)) := by
        intro j t
        rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, add_zero,
          bivarDistTable_coeff_zero]
        ring
      simp only [hterm, ← mul_sum]
      symm
      refine sum_subset (range_mono (Nat.sub_le m 1)) fun j hj hnot => ?_
      have : m - 1 - j = 0 := by
        rw [mem_range] at hj hnot; omega
      simp [this]

private lemma bivarAvoidTable_indep :
    ∀ (b1 b2 m s : ℕ), m ≤ b1 → m ≤ b2 →
      bivarAvoidTable b1 m s = bivarAvoidTable b2 m s := by
  intro b1 b2 m s h1 h2
  rw [← bivarDistTable_coeff_zero, ← bivarDistTable_coeff_zero,
    bivarDistTable_eq_trunc b1 m s h1, bivarDistTable_eq_trunc b2 m s h2]

private lemma bivarAvoidCount_zero (s : ℕ) : bivarAvoidCount 0 s = 1 := rfl

private lemma bivarAvoidCount_succ_zero (m : ℕ) :
    bivarAvoidCount (m + 1) 0 = (m + 1).factorial := rfl

private lemma bivarAvoidCount_step (m s : ℕ) :
    bivarAvoidCount (m + 1) (s + 1) =
      bivarAvoidCount m (min (s + 1) m) +
      (∑ j ∈ Ico (s + 1) m,
        (m - (s + 1)).choose (m - j) * (m - j).factorial * bivarAvoidCount j (s + 1)) +
      (∑ j ∈ range (m - 1),
        (m - 1 - j) * (m - 1 - j).factorial *
          ∑ t ∈ Icc 1 (min (s + 1) (j + 1)),
            (m - t).choose (m - 1 - j) * bivarAvoidCount j (t - 1)) := by
  unfold bivarAvoidCount
  conv_lhs => rw [bivarAvoidTable]
  congr 1
  · congr 1
    refine sum_congr rfl fun j hj => ?_
    have hjm : j < m := (mem_Ico.mp hj).2
    rw [bivarAvoidTable_indep m j j _ (by omega) (le_refl _)]
  · refine sum_congr rfl fun j hj => ?_
    have hjm : j < m - 1 := mem_range.mp hj
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [bivarAvoidTable_indep m j j _ (by omega) (le_refl _)]

private lemma bivarAvoidCount_min (m s : ℕ) :
    bivarAvoidCount m (min s m) = bivarAvoidCount m s := by
  unfold bivarAvoidCount
  rw [← bivarDistTable_coeff_zero, ← bivarDistTable_coeff_zero,
    bivarDistTable_eq_trunc m m _ (le_refl _), bivarDistTable_eq_trunc m m _ (le_refl _),
    truncDistPoly_min]

private lemma bivarAvoidCount_step_eq (m s : ℕ) :
    bivarAvoidCount (m + 1) (s + 1) =
      bivarAvoidCount m (min (s + 1) m) +
      (∑ k ∈ range (m - (s + 1)),
        (m - (s + 1)).choose (m - (s + 1 + k)) * (m - (s + 1 + k)).factorial *
          bivarAvoidCount (s + 1 + k) (s + 1)) +
      (∑ j ∈ range (m - 1),
        (m - 1 - j) * (m - 1 - j).factorial *
          ∑ u ∈ range (min (s + 1) (j + 1)),
            (m - (u + 1)).choose (m - 1 - j) * bivarAvoidCount j u) := by
  rw [bivarAvoidCount_step]
  congr 1
  · congr 1
    rw [Finset.sum_Ico_eq_sum_range]
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    have hicc : Icc 1 (min (s + 1) (j + 1)) =
        (range (min (s + 1) (j + 1))).image (· + 1) := by
      ext x; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨_, _⟩ => ⟨x - 1, by omega, by omega⟩,
        fun ⟨_, _, he⟩ => ⟨by omega, by omega⟩⟩
    rw [hicc, sum_image fun _ _ _ _ h => Nat.succ.inj h]
    exact sum_congr rfl fun _ _ => rfl

private def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private lemma sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, sum_range_succ]

private def bivarNextRow (prev : ℕ → ℕ → ℕ) (m s : ℕ) : ℕ :=
  match s with
  | 0 => (m + 1).factorial
  | s' + 1 =>
    prev m (min (s' + 1) m) +
      sumRange (m - (s' + 1)) (fun d =>
        let j := s' + 1 + d
        (m - (s' + 1)).choose (m - j) * (m - j).factorial * prev j (s' + 1)) +
      sumRange (m - 1) (fun j =>
        (m - 1 - j) * (m - 1 - j).factorial *
          sumRange (min (s' + 1) (j + 1)) (fun u =>
            (m - (u + 1)).choose (m - 1 - j) * prev j u))

private def bivarFast : ℕ → List (List ℕ)
  | 0 => [[1]]
  | m + 1 =>
    let tbl := bivarFast m
    let look (i k : ℕ) : ℕ := (tbl.getD i []).getD k 0
    tbl ++ [(List.range (m + 2)).map (bivarNextRow look m)]

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma bivarFast_spec (M : ℕ) :
    (bivarFast M).length = M + 1 ∧
      ∀ m ≤ M, ∀ s ≤ m, ((bivarFast M).getD m []).getD s 0 = bivarAvoidCount m s := by
  induction M with
  | zero =>
    refine ⟨rfl, fun m hm s hs => ?_⟩
    obtain rfl : m = 0 := by omega
    obtain rfl : s = 0 := by omega
    rfl
  | succ m ih =>
    obtain ⟨hlen, hval⟩ := ih
    refine ⟨by simp [bivarFast, hlen], fun i hi k hk => ?_⟩
    rcases lt_or_eq_of_le hi with hilt | rfl
    · have hal : i < (bivarFast m).length := by omega
      simp only [bivarFast]
      rw [getD_eq_getElem _ _ i (by simp [hlen]; omega), List.getElem_append_left hal,
        ← getD_eq_getElem (bivarFast m) [] i hal]
      exact hval i (by omega) k hk
    · simp only [bivarFast]
      rw [getD_eq_getElem _ _ (m + 1) (by simp [hlen]), List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_singleton]
      rw [getD_eq_getElem _ _ k (by simp; omega), List.getElem_map, List.getElem_range]
      cases k with
      | zero => rfl
      | succ s' =>
        rw [bivarAvoidCount_step_eq]
        dsimp only [bivarNextRow]
        have h1 : ((bivarFast m).getD m []).getD (min (s' + 1) m) 0 =
            bivarAvoidCount m (min (s' + 1) m) := hval m le_rfl _ (min_le_right _ _)
        have h2 : sumRange (m - (s' + 1)) (fun d =>
            (m - (s' + 1)).choose (m - (s' + 1 + d)) * (m - (s' + 1 + d)).factorial *
              ((bivarFast m).getD (s' + 1 + d) []).getD (s' + 1) 0) =
            ∑ k ∈ range (m - (s' + 1)),
              (m - (s' + 1)).choose (m - (s' + 1 + k)) * (m - (s' + 1 + k)).factorial *
                bivarAvoidCount (s' + 1 + k) (s' + 1) := by
          rw [sumRange_eq]; refine sum_congr rfl fun k hk => ?_
          have := mem_range.mp hk
          rw [hval (s' + 1 + k) (by omega) (s' + 1) (by omega)]
        have h3 : sumRange (m - 1) (fun j => (m - 1 - j) * (m - 1 - j).factorial *
            sumRange (min (s' + 1) (j + 1)) (fun u =>
              (m - (u + 1)).choose (m - 1 - j) * ((bivarFast m).getD j []).getD u 0)) =
            ∑ j ∈ range (m - 1), (m - 1 - j) * (m - 1 - j).factorial *
              ∑ u ∈ range (min (s' + 1) (j + 1)),
                (m - (u + 1)).choose (m - 1 - j) * bivarAvoidCount j u := by
          rw [sumRange_eq]; refine sum_congr rfl fun j hj => congrArg _ ?_
          have := mem_range.mp hj
          rw [sumRange_eq]; refine sum_congr rfl fun u hu => ?_
          have := mem_range.mp hu
          rw [hval j (by omega) u (by omega)]
        rw [h1, h2, h3]

private lemma bivarAvoidCount_diag_values :
    bivarAvoidCount 0 0 = 1 ∧ bivarAvoidCount 1 1 = 1 ∧ bivarAvoidCount 2 2 = 1 ∧
    bivarAvoidCount 3 3 = 2 ∧ bivarAvoidCount 4 4 = 9 ∧ bivarAvoidCount 5 5 = 52 ∧
    bivarAvoidCount 6 6 = 341 ∧ bivarAvoidCount 7 7 = 2540 ∧ bivarAvoidCount 8 8 = 21360 ∧
    bivarAvoidCount 9 9 = 200536 ∧ bivarAvoidCount 10 10 = 2079837 ∧
    bivarAvoidCount 11 11 = 23618672 ∧ bivarAvoidCount 12 12 = 291497964 ∧
    bivarAvoidCount 13 13 = 3885288592 := by
  have h := (bivarFast_spec 13).2
  let t := bivarFast 13
  have e : (t.getD 0 []).getD 0 0 = 1 ∧ (t.getD 1 []).getD 1 0 = 1 ∧
      (t.getD 2 []).getD 2 0 = 1 ∧ (t.getD 3 []).getD 3 0 = 2 ∧
      (t.getD 4 []).getD 4 0 = 9 ∧ (t.getD 5 []).getD 5 0 = 52 ∧
      (t.getD 6 []).getD 6 0 = 341 ∧ (t.getD 7 []).getD 7 0 = 2540 ∧
      (t.getD 8 []).getD 8 0 = 21360 ∧ (t.getD 9 []).getD 9 0 = 200536 ∧
      (t.getD 10 []).getD 10 0 = 2079837 ∧ (t.getD 11 []).getD 11 0 = 23618672 ∧
      (t.getD 12 []).getD 12 0 = 291497964 ∧ (t.getD 13 []).getD 13 0 = 3885288592 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [t, h 0 (by omega) 0 le_rfl, h 1 (by omega) 1 le_rfl, h 2 (by omega) 2 le_rfl,
    h 3 (by omega) 3 le_rfl, h 4 (by omega) 4 le_rfl, h 5 (by omega) 5 le_rfl,
    h 6 (by omega) 6 le_rfl, h 7 (by omega) 7 le_rfl, h 8 (by omega) 8 le_rfl,
    h 9 (by omega) 9 le_rfl, h 10 (by omega) 10 le_rfl, h 11 (by omega) 11 le_rfl,
    h 12 (by omega) 12 le_rfl, h 13 le_rfl 13 le_rfl] at e
  exact e

end

/-- Exact polynomial-time bivariate recurrence for the common occurrence-distribution
polynomial of Nr. 59 and Nr. 60 and for `a399986 n`, together with certified values
`a399986 0` through `a399986 13`. -/
theorem a399986_bivariate_recurrence :
    (∀ n : ℕ, meshDistPoly true meshPattern59 n = bivarDistPoly n n ∧
      meshDistPoly true meshPattern60 n = bivarDistPoly n n) ∧
    (∀ m s : ℕ, (bivarDistPoly m s).coeff 0 = bivarAvoidCount m s) ∧
    (∀ n : ℕ, a399986 n = bivarAvoidCount n n) ∧
    a399986 0 = 1 ∧ a399986 1 = 1 ∧ a399986 2 = 1 ∧ a399986 3 = 2 ∧
    a399986 4 = 9 ∧ a399986 5 = 52 ∧ a399986 6 = 341 ∧ a399986 7 = 2540 ∧
    a399986 8 = 21360 ∧ a399986 9 = 200536 ∧ a399986 10 = 2079837 ∧
    a399986 11 = 23618672 ∧ a399986 12 = 291497964 ∧ a399986 13 = 3885288592 := by
  have hdist60 : ∀ n : ℕ, meshDistPoly true meshPattern60 n = bivarDistPoly n n := fun n => by
    rw [bivarDistPoly, bivarDistTable_eq_trunc n n n (le_refl n), meshDistPoly_60_eq_dual]
    unfold meshDistPoly truncDistPoly
    exact sum_congr rfl fun w _ => by rw [ncard_occ_pat60Dual, occSet60Trunc_diag]
  have hdist : ∀ n : ℕ, meshDistPoly true meshPattern59 n = bivarDistPoly n n ∧
      meshDistPoly true meshPattern60 n = bivarDistPoly n n := fun n =>
    ⟨(marked_occurrence_bijection_and_support.2.1 n).trans (hdist60 n), hdist60 n⟩
  have hcoeff : ∀ m s : ℕ, (bivarDistPoly m s).coeff 0 = bivarAvoidCount m s :=
    fun m s => bivarDistTable_coeff_zero m m s
  have havoid : ∀ n : ℕ, a399986 n = bivarAvoidCount n n := fun n => by
    rw [← hcoeff n n, ← (hdist n).2, (oeis_a399986 n).2, meshAvoidCount_eq_gen,
      genMeshAvoidCount_eq_coeff_zero]
  have hv := bivarAvoidCount_diag_values
  simp only [← havoid] at hv
  exact ⟨hdist, hcoeff, havoid, hv⟩

noncomputable section

private def rot180Reg (R : Set (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3) :=
  {p | (flip3 p.1, flip3 p.2) ∈ R}

private lemma genMeshAvoidCount_rev (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    genMeshAvoidCount (!asc) (revRegion R) n = genMeshAvoidCount asc R n := by
  rw [genMeshAvoidCount_eq_coeff_zero, genMeshAvoidCount_eq_coeff_zero, meshDistPoly_rev]

private lemma genMeshAvoidCount_rot180 (asc : Bool) (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    genMeshAvoidCount asc (rot180Reg R) n = genMeshAvoidCount asc R n := by
  have heq : revRegion (compRegion R) = rot180Reg R := rfl
  rw [← heq, genMeshAvoidCount_eq_coeff_zero, genMeshAvoidCount_eq_coeff_zero]
  cases asc
  · exact congrArg (fun p => p.coeff 0)
      ((meshDistPoly_rev true (compRegion R) n).trans (meshDistPoly_comp false R n))
  · exact congrArg (fun p => p.coeff 0)
      ((meshDistPoly_rev false (compRegion R) n).trans (meshDistPoly_comp true R n))

private lemma genMeshAvoidCount_invAsc (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    genMeshAvoidCount true (invRegion R) n = genMeshAvoidCount true R n := by
  rw [genMeshAvoidCount_eq_coeff_zero, genMeshAvoidCount_eq_coeff_zero, meshDistPoly_inv]

private lemma reg_eq_of_fin3 {R1 R2 : Set (Fin 3 × Fin 3)}
    (h : ∀ x y : Fin 3, (x, y) ∈ R1 ↔ (x, y) ∈ R2) : R1 = R2 := by
  ext ⟨x, y⟩; exact h x y

private lemma reg_ne_at {R1 R2 : Set (Fin 3 × Fin 3)} (p : Fin 3 × Fin 3)
    (h1 : p ∈ R1) (h2 : p ∉ R2) : R1 ≠ R2 := fun e => h2 (e ▸ h1)

private lemma meshClasses_card_disjoint :
    meshClass59.ncard = 8 ∧ meshClass60.ncard = 4 ∧
      Disjoint meshClass59 meshClass60 ∧ (meshClass59 ∪ meshClass60).ncard = 12 := by
  have hc59 : meshClass59.ncard = 8 := by
    unfold meshClass59
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and,
        Bool.true_eq_false, false_and, or_false, not_or]
      exact ⟨reg_ne_at (0, 1) (by simp) (by simp), reg_ne_at (0, 0) (by simp) (by simp),
        reg_ne_at (0, 0) (by simp) (by simp)⟩
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and,
        Bool.true_eq_false, false_and, or_false, not_or]
      exact ⟨reg_ne_at (0, 0) (by simp) (by simp), reg_ne_at (0, 0) (by simp) (by simp)⟩
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and,
        Bool.true_eq_false, false_and, or_false]
      exact reg_ne_at (1, 2) (by simp) (by simp)
    rw [Set.ncard_insert_of_notMem]; swap; · simp
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, not_or]
      exact ⟨reg_ne_at (0, 2) (by simp) (by simp), reg_ne_at (0, 2) (by simp) (by simp),
        reg_ne_at (0, 1) (by simp) (by simp)⟩
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and, not_or]
      exact ⟨reg_ne_at (1, 0) (by simp) (by simp), reg_ne_at (0, 1) (by simp) (by simp)⟩
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
      exact reg_ne_at (0, 1) (by simp) (by simp)
    rw [Set.ncard_singleton]
  have hc60 : meshClass60.ncard = 4 := by
    unfold meshClass60
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and,
        Bool.true_eq_false, false_and, or_false]
      exact reg_ne_at (0, 1) (by simp) (by simp)
    rw [Set.ncard_insert_of_notMem]; swap; · simp
    rw [Set.ncard_insert_of_notMem]; swap
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
      exact reg_ne_at (0, 1) (by simp) (by simp)
    rw [Set.ncard_singleton]
  have hdisj : Disjoint meshClass59 meshClass60 := Set.disjoint_left.mpr fun ⟨asc, R⟩ h59 h60 => by
    have hsep : ((1, 0) ∈ R ∨ (1, 2) ∈ R) ∧ ((0, 1) ∈ R ∨ (2, 1) ∈ R) := by
      simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h59
      rcases h59 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    simp only [meshClass60, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h60
    rcases h60 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hsep
  refine ⟨hc59, hc60, hdisj, ?_⟩
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hc59, hc60]

private lemma asc_avoid_eq_gen (R : Set (Fin 3 × Fin 3)) (n : ℕ) :
    genMeshAvoidCount true R n = meshAvoidCount R n := by
  unfold genMeshAvoidCount meshAvoidCount; congr 1; ext w
  simp only [Set.mem_ofPred, AvoidsMesh2, IsMesh2Occ, ↓reduceIte, AvoidsAscMesh2,
    not_and, not_forall, Classical.not_not]
  exact ⟨fun h i j a b => let ⟨k, c, d, e⟩ := h i j a b; ⟨k, c, d, e⟩,
    fun h i j a b => let ⟨k, c, d, e⟩ := h i j a b; ⟨k, c, d, e⟩⟩

private lemma class_avoids_eq_a399986 {asc : Bool} {R : Set (Fin 3 × Fin 3)}
    (h : (asc, R) ∈ meshClass59 ∪ meshClass60) (n : ℕ) :
    genMeshAvoidCount asc R n = a399986 n := by
  have h59 : genMeshAvoidCount true meshPattern59 n = a399986 n :=
    (asc_avoid_eq_gen meshPattern59 n).trans (oeis_a399986 n).1.symm
  have h60 : genMeshAvoidCount true meshPattern60 n = a399986 n :=
    (asc_avoid_eq_gen meshPattern60 n).trans (oeis_a399986 n).2.symm
  have eqR : ∀ {S T : Set (Fin 3 × Fin 3)}, (∀ x y : Fin 3, (x, y) ∈ S ↔ (x, y) ∈ T) → S = T :=
    fun h => reg_eq_of_fin3 h
  have h59i : genMeshAvoidCount true (invRegion meshPattern59) n = a399986 n :=
    (genMeshAvoidCount_invAsc meshPattern59 n).trans h59
  have h60i : genMeshAvoidCount true (invRegion meshPattern60) n = a399986 n :=
    (genMeshAvoidCount_invAsc meshPattern60 n).trans h60
  have h59_all : ∀ {S}, (true, S) ∈ meshClass59 → genMeshAvoidCount true S n = a399986 n := by
    intro S hS
    simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      true_and, Bool.true_eq_false, false_and, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact h59
    · rw [← h59i]; congr 1; exact eqR fun x y => by
        fin_cases x <;> fin_cases y <;> simp [invRegion, meshPattern59]
    · rw [← h59i, ← genMeshAvoidCount_rot180 true (invRegion meshPattern59) n]; congr 1
      exact eqR fun x y => by
        fin_cases x <;> fin_cases y <;> simp [rot180Reg, invRegion, flip3, meshPattern59]
    · rw [← h59, ← genMeshAvoidCount_rot180 true meshPattern59 n]; congr 1
      exact eqR fun x y => by
        fin_cases x <;> fin_cases y <;> simp [rot180Reg, flip3, meshPattern59]
  have h60_all : ∀ {S}, (true, S) ∈ meshClass60 → genMeshAvoidCount true S n = a399986 n := by
    intro S hS
    simp only [meshClass60, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      true_and, Bool.true_eq_false, false_and, or_false] at hS
    rcases hS with rfl | rfl
    · exact h60
    · rw [← h60i]; congr 1; exact eqR fun x y => by
        fin_cases x <;> fin_cases y <;> simp [invRegion, meshPattern60]
  rcases h with h | h
  · cases asc
    · rw [← genMeshAvoidCount_rev false R n]; refine h59_all ?_
      simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl
      · right; right; right
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
      · right; left
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
      · left; ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
      · right; right; left
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
    · exact h59_all h
  · cases asc
    · rw [← genMeshAvoidCount_rev false R n]; refine h60_all ?_
      simp only [meshClass60, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or, or_false] at h ⊢
      rcases h with rfl | rfl
      · left; ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
      · right; ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
    · exact h60_all h

private def boxB (a b c : ℕ) : Fin 3 :=
  if Nat.blt c a then 0 else if Nat.blt c b then 1 else 2

private lemma boxB_eq {n : ℕ} (a b c : Fin n) : boxB a.1 b.1 c.1 = meshBox a b c := by
  unfold boxB meshBox
  by_cases h1 : c < a
  · rw [if_pos h1, if_pos (Nat.blt_eq.mpr h1)]
  · rw [if_neg h1, if_neg (mt Nat.blt_eq.mp h1)]
    by_cases h2 : c < b
    · rw [if_pos h2, if_pos (Nat.blt_eq.mpr h2)]
    · rw [if_neg h2, if_neg (mt Nat.blt_eq.mp h2)]

private def maskGet (l : List Bool) (x y : Fin 3) : Bool :=
  l.getD (3 * x.1 + y.1) false

private def avDescFn (n : ℕ) (l : List Bool) (v : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    !(Nat.blt i.1 j.1 && Nat.blt (v j).1 (v i).1) ||
      (List.finRange n).any fun k =>
        !(Nat.beq k.1 i.1) && !(Nat.beq k.1 j.1) &&
          maskGet l (boxB i.1 j.1 k.1) (boxB (v j).1 (v i).1 (v k).1)

private lemma avDescFn_iff {n : ℕ} (l : List Bool) (R : Set (Fin 3 × Fin 3))
    (hl : ∀ x y : Fin 3, maskGet l x y = true ↔ (x, y) ∈ R) (w : Equiv.Perm (Fin n)) :
    avDescFn n l w = true ↔ AvoidsMesh2 false R w := by
  simp only [avDescFn, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, List.any_eq_true, Bool.and_eq_true,
    AvoidsMesh2, IsMesh2Occ, Bool.false_eq_true, ↓reduceIte, true_and]
  refine forall_congr' fun i => forall_congr' fun j => ⟨fun h ⟨hij, hw, hall⟩ => ?_, fun h => ?_⟩
  · rcases h with (h1 | h1) | ⟨k, ⟨⟨hki, hkj⟩, hm⟩⟩
    · exact Bool.false_ne_true (h1.symm.trans (Nat.blt_eq.mpr hij))
    · exact Bool.false_ne_true (h1.symm.trans (Nat.blt_eq.mpr hw))
    · rw [boxB_eq, boxB_eq, hl] at hm
      exact hall k (fun e => by simp [e] at hki) (fun e => by simp [e] at hkj) hm
  · by_cases hij : i < j
    · by_cases hw : w j < w i
      · right
        have ⟨k, hki, hkj, hm⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧
            (meshBox i j k, meshBox (w j) (w i) (w k)) ∈ R := by
          by_contra hn; push Not at hn; exact h ⟨hij, hw, hn⟩
        refine ⟨k, ⟨⟨?_, ?_⟩, ?_⟩⟩
        · exact Bool.eq_false_iff.mpr fun e => hki (Fin.ext (Nat.beq_eq.mp e))
        · exact Bool.eq_false_iff.mpr fun e => hkj (Fin.ext (Nat.beq_eq.mp e))
        · rwa [boxB_eq, boxB_eq, hl]
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp hw)))
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp hij)))

private def listPerms : (n : ℕ) → List (List (Fin n))
  | 0 => [[]]
  | n + 1 => (List.finRange (n + 1)).flatMap fun a =>
      (listPerms n).map fun p => a :: p.map (Fin.succAbove a)

private lemma listPerms_spec : ∀ (n : ℕ), (listPerms n).Nodup ∧
    ∀ p : List (Fin n), p ∈ listPerms n ↔ p.length = n ∧ p.Nodup
  | 0 => ⟨List.nodup_singleton [], fun p => by cases p <;> simp [listPerms]⟩
  | n + 1 => by
    obtain ⟨hnd, hmem⟩ := listPerms_spec n
    refine ⟨List.nodup_flatMap.mpr ⟨fun a _ => hnd.map fun p1 p2 h =>
        (List.map_injective_iff.mpr Fin.succAbove_right_injective) (List.cons.inj h).2,
        (List.nodup_finRange (n + 1)).imp fun hne => List.disjoint_left.mpr fun _ h1 h2 => by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, he⟩
          exact hne (List.cons.inj he).1.symm⟩, fun p => ?_⟩
    cases p with
    | nil => simp [listPerms]
    | cons a t =>
      simp only [listPerms, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.nodup_cons]
      constructor
      · rintro ⟨a, ⟨q, hq, rfl, rfl⟩⟩
        obtain ⟨hql, hqn⟩ := (hmem q).mp hq
        exact ⟨by simp [hql], fun hm => by
          rcases List.mem_map.mp hm with ⟨x, _, hx⟩
          exact Fin.succAbove_ne a x hx, hqn.map Fin.succAbove_right_injective⟩
      · rintro ⟨htl, hat, htn⟩
        have hex : ∀ y ∈ t, ∃ x : Fin n, a.succAbove x = y := fun y hy => by
          have hne : y ≠ a := fun e => hat (e ▸ hy)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨⟨y.1, by omega⟩, ?_⟩
            rw [Fin.succAbove, if_pos (by rw [Fin.lt_def]; exact hlt)]; rfl
          · refine ⟨⟨y.1 - 1, by omega⟩, ?_⟩
            rw [Fin.succAbove, if_neg (by rw [Fin.lt_def]; dsimp; omega)]
            exact Fin.ext (by dsimp; omega)
        have ⟨q, hqeq⟩ : ∃ q : List (Fin n), q.map a.succAbove = t := by
          clear htl htn hat
          induction t with
          | nil => exact ⟨[], rfl⟩
          | cons y ys ih =>
            obtain ⟨x, hx⟩ := hex y List.mem_cons_self
            obtain ⟨qs, hqs⟩ := ih fun z hz => hex z (List.mem_cons_of_mem y hz)
            exact ⟨x :: qs, by simp [hx, hqs]⟩
        refine ⟨a, q, (hmem q).mpr ⟨by simpa [← hqeq] using htl,
          List.Nodup.of_map a.succAbove (hqeq.symm ▸ htn)⟩, rfl, hqeq⟩

private def countAv (n : ℕ) (l : List Bool) : ℕ :=
  ((listPerms n).filter fun p => avDescFn n l fun i => p.getD i.1 i).length

private lemma countAv_eq (n : ℕ) (l : List Bool) (R : Set (Fin 3 × Fin 3))
    (hl : ∀ x y : Fin 3, maskGet l x y = true ↔ (x, y) ∈ R) :
    countAv n l = genMeshAvoidCount false R n := by
  classical
  obtain ⟨hnd, hmem⟩ := listPerms_spec n
  set L := (listPerms n).filter fun p => avDescFn n l fun i => p.getD i.1 i
  have hcL : L.length = L.toFinset.card := (List.toFinset_card_of_nodup (hnd.filter _)).symm
  have hgc : genMeshAvoidCount false R n =
      (univ.filter fun w : Equiv.Perm (Fin n) => AvoidsMesh2 false R w).card := by
    unfold genMeshAvoidCount; rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  rw [countAv, hcL, hgc]
  symm
  refine card_bij (fun (w : Equiv.Perm (Fin n)) _ => (List.finRange n).map w)
    (fun w hw => List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(hmem _).mpr ⟨by simp, (List.nodup_finRange n).map w.injective⟩, by
        have hfn : (fun i : Fin n => ((List.finRange n).map w).getD i.1 i) = ⇑w := by
          ext i; simp [List.getD]
        rw [hfn]; exact (avDescFn_iff l R hl w).mpr (mem_filter.mp hw).2⟩))
    (fun u _ v _ h => Equiv.ext fun i => by
      have := congrArg (fun p : List (Fin n) => p.getD i.1 i) h; simpa [List.getD] using this)
    (fun p hp => by
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      obtain ⟨hpl, hpn⟩ := (hmem p).mp hp1
      let f (i : Fin n) : Fin n := p.getD i.1 i
      have hfeq : ∀ i : Fin n, f i = p[i.1]'(by omega) := fun i => by simp [f, List.getD, hpl]
      have hfinj : Function.Injective f := fun i j hij => Fin.ext (by
        have he : (⟨i.1, by omega⟩ : Fin p.length) = ⟨j.1, by omega⟩ :=
          (List.nodup_iff_injective_get.mp hpn) (by simpa [List.get_eq_getElem, ← hfeq] using hij)
        exact Fin.mk.inj he)
      let w : Equiv.Perm (Fin n) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
      refine ⟨w, mem_filter.mpr ⟨mem_univ _, (avDescFn_iff l R hl w).mp hp2⟩,
        List.ext_getElem (by simp [hpl]) fun i h1 h2 => by
          simpa [w] using hfeq ⟨i, by simpa using h1⟩⟩)

private def enumBits : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (enumBits k).map (false :: ·) ++ (enumBits k).map (true :: ·)

private lemma mem_enumBits : ∀ (k : ℕ) (l : List Bool), l.length = k → l ∈ enumBits k
  | 0, [], _ => List.mem_singleton_self []
  | k + 1, b :: bs, h => by
    have hm := mem_enumBits k bs (Nat.succ.inj h)
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem hm)
    · exact List.mem_append_right _ (List.mem_map_of_mem hm)

private def okMask (l : List Bool) : Bool :=
  Nat.beq (countAv 3 l) 2 && Nat.beq (countAv 4 l) 9 && Nat.beq (countAv 5 l) 52

private def sliceMasks (pre : List Bool) : List (List Bool) :=
  ((enumBits 5).map (pre ++ ·)).filter okMask

private lemma sliceMasks_check :
    sliceMasks [false, false, false, false] = [] ∧
    sliceMasks [false, false, false, true] = [] ∧
    sliceMasks [false, false, true, false] = [] ∧
    sliceMasks [false, false, true, true] =
      [[false, false, true, true, true, true, false, true, false],
       [false, false, true, true, true, true, true, false, false]] ∧
    sliceMasks [false, true, false, false] =
      [[false, true, false, false, true, true, true, true, false]] ∧
    sliceMasks [false, true, false, true] =
      [[false, true, false, true, true, true, true, false, false]] ∧
    sliceMasks [false, true, true, false] =
      [[false, true, true, false, true, false, true, true, false]] ∧
    sliceMasks [false, true, true, true] =
      [[false, true, true, true, true, false, false, true, false]] ∧
    sliceMasks [true, false, false, false] = [] ∧
    sliceMasks [true, false, false, true] = [] ∧
    sliceMasks [true, false, true, false] = [] ∧
    sliceMasks [true, false, true, true] = [] ∧
    sliceMasks [true, true, false, false] = [] ∧
    sliceMasks [true, true, false, true] = [] ∧
    sliceMasks [true, true, true, false] = [] ∧
    sliceMasks [true, true, true, true] = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma desc_classify_52 (R : Set (Fin 3 × Fin 3))
    (h3 : genMeshAvoidCount false R 3 = 2) (h4 : genMeshAvoidCount false R 4 = 9)
    (h5 : genMeshAvoidCount false R 5 = 52) :
    (false, R) ∈ meshClass59 ∪ meshClass60 := by
  classical
  let b (x y : Fin 3) : Bool := if (x, y) ∈ R then true else false
  let l : List Bool := [b 0 0, b 0 1, b 0 2, b 1 0, b 1 1, b 1 2, b 2 0, b 2 1, b 2 2]
  have hl : ∀ x y : Fin 3, maskGet l x y = true ↔ (x, y) ∈ R := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD, l, b]
  have hok : okMask l = true := by
    simp [okMask, countAv_eq 3 l R hl, countAv_eq 4 l R hl, countAv_eq 5 l R hl, h3, h4, h5]
  have hs : l ∈ sliceMasks [b 0 0, b 0 1, b 0 2, b 1 0] :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (mem_enumBits 5
      [b 1 1, b 1 2, b 2 0, b 2 1, b 2 2] rfl), hok⟩
  have hmem : l ∈
      [[false, false, true, true, true, true, false, true, false],
       [false, false, true, true, true, true, true, false, false],
       [false, true, false, false, true, true, true, true, false],
       [false, true, false, true, true, true, true, false, false],
       [false, true, true, false, true, false, true, true, false],
       [false, true, true, true, true, false, false, true, false]] := by
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ :=
      sliceMasks_check
    cases h0 : b 0 0 <;> cases h1 : b 0 1 <;> cases h2 : b 0 2 <;> cases h3 : b 1 0 <;>
      simp only [h0, h1, h2, h3, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
        c14, c15, List.mem_cons, List.not_mem_nil, or_false] at hs
    · rcases hs with hs | hs <;> simp [hs]
    all_goals simp [hs]
  have hmk : ∀ l0 : List Bool, l = l0 → R = {p | maskGet l0 p.1 p.2 = true} := fun l0 he => by
    ext ⟨x, y⟩; rw [Set.mem_ofPred, ← hl x y, he]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with e | e | e | e | e | e <;> rw [hmk _ e]
  · left; simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    right; right; right
    exact reg_eq_of_fin3 fun x y => by
      fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD]
  · right; simp only [meshClass60, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    right
    exact reg_eq_of_fin3 fun x y => by
      fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD]
  · left; simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    right; right; left
    exact reg_eq_of_fin3 fun x y => by
      fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD]
  · left; simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    right; left
    exact reg_eq_of_fin3 fun x y => by
      fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD]
  · right; simp only [meshClass60, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    left
    exact reg_eq_of_fin3 fun x y => by
      fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD]
  · left; simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    left
    exact reg_eq_of_fin3 fun x y => by
      fin_cases x <;> fin_cases y <;> simp [maskGet, List.getD]
end

/-- Complete length-`2` mesh-pattern Wilf classification for `a399986` over all `1024` length-`2`
mesh patterns `(asc, R) in Bool x Set (Fin 3 x Fin 3)`:
`meshClass59` has cardinality `8`, `meshClass60` has cardinality `4`, the two symmetry classes are
disjoint (giving `12` patterns in total), and a length-`2` mesh pattern has avoidance sequence
`a399986` for all `n` if and only if its values at `n = 3, 4, 5` agree with `a399986` (`2, 9, 52`),
if and only if `(asc, R) in meshClass59 union meshClass60`. -/
theorem length2_mesh_wilf_classification :
    meshClass59.ncard = 8 ∧
    meshClass60.ncard = 4 ∧
    Disjoint meshClass59 meshClass60 ∧
    (meshClass59 ∪ meshClass60).ncard = 12 ∧
    (∀ (asc : Bool) (R : Set (Fin 3 × Fin 3)),
      ((∀ n : ℕ, genMeshAvoidCount asc R n = a399986 n) ↔
        (asc, R) ∈ meshClass59 ∪ meshClass60) ∧
      ((genMeshAvoidCount asc R 3 = 2 ∧ genMeshAvoidCount asc R 4 = 9 ∧
        genMeshAvoidCount asc R 5 = 52) ↔
        (asc, R) ∈ meshClass59 ∪ meshClass60)) := by
  have hv := a399986_bivariate_recurrence.2.2.2
  have ha : a399986 3 = 2 ∧ a399986 4 = 9 ∧ a399986 5 = 52 :=
    ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
  obtain ⟨hc59, hc60, hdisj, hc12⟩ := meshClasses_card_disjoint
  have h5_iff : ∀ (asc : Bool) (R : Set (Fin 3 × Fin 3)),
      (genMeshAvoidCount asc R 3 = 2 ∧ genMeshAvoidCount asc R 4 = 9 ∧
        genMeshAvoidCount asc R 5 = 52) ↔
        (asc, R) ∈ meshClass59 ∪ meshClass60 := by
    intro asc R
    refine ⟨fun ⟨h3, h4, h5⟩ => ?_, fun hmem => by
      rw [class_avoids_eq_a399986 hmem 3, class_avoids_eq_a399986 hmem 4,
        class_avoids_eq_a399986 hmem 5]; exact ha⟩
    cases asc
    · exact desc_classify_52 R h3 h4 h5
    · have hrev := desc_classify_52 (revRegion R) ((genMeshAvoidCount_rev true R 3).trans h3)
        ((genMeshAvoidCount_rev true R 4).trans h4) ((genMeshAvoidCount_rev true R 5).trans h5)
      have hrr : revRegion (revRegion R) = R := by ext ⟨x, y⟩; simp [revRegion, flip3_flip3]
      rcases hrev with h | h
      · left
        simp only [meshClass59, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or, or_false] at h ⊢
        rcases h with h | h | h | h <;> rw [← hrr, h]
        · right; right; right
          ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
        · right; left
          ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
        · left
          ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
        · right; right; left
          ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
      · right
        simp only [meshClass60, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or, or_false] at h ⊢
        rcases h with h | h <;> rw [← hrr, h]
        · left
          ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
        · right
          ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [revRegion, flip3]
  refine ⟨hc59, hc60, hdisj, hc12, fun asc R => ⟨⟨fun hall => (h5_iff asc R).mp ?_,
    fun hmem n => class_avoids_eq_a399986 hmem n⟩, h5_iff asc R⟩⟩
  rw [hall 3, hall 4, hall 5]; exact ha

open Finset Filter

section

private lemma fin_mono_ge {r : ℕ} {f : Fin r → ℕ} (hf : StrictMono f) (t : Fin r) :
    t.1 ≤ f t := by
  obtain ⟨m, hm⟩ : ∃ m, t.1 = m := ⟨t.1, rfl⟩
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    let t' : Fin r := ⟨m, by omega⟩
    have h1 : m ≤ f t' := ih t' rfl
    have h2 : f t' < f t := hf (show t' < t by rw [Fin.lt_def]; dsimp [t']; omega)
    omega

private lemma fin_mono_val {r : ℕ} {f : Fin r → ℕ} (hf : StrictMono f) {c : ℕ}
    (hlo : ∀ t, c ≤ f t) (hhi : ∀ t, f t < c + r) (t : Fin r) :
    f t = c + t.1 := by
  have h1 : t.1 ≤ f t - c := fin_mono_ge (f := fun s => f s - c)
    (fun a b hab => Nat.sub_lt_sub_right (hlo a) (hf hab)) t
  let g : Fin r → ℕ := fun s => c + r - 1 - f ⟨r - 1 - s.1, by omega⟩
  have hg : StrictMono g := fun a b hab => by
    have hlt : a.1 < b.1 := hab
    have hf' : f ⟨r - 1 - b.1, by omega⟩ < f ⟨r - 1 - a.1, by omega⟩ :=
      hf (by rw [Fin.lt_def]; dsimp; omega)
    have := hhi ⟨r - 1 - a.1, by omega⟩
    dsimp [g]; omega
  have h2 : r - 1 - t.1 ≤ g ⟨r - 1 - t.1, by omega⟩ := fin_mono_ge hg ⟨r - 1 - t.1, by omega⟩
  have hte : (⟨r - 1 - (r - 1 - t.1), by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
  dsimp [g] at h2; rw [hte] at h2
  have := hlo t; have := hhi t; omega

private lemma inv2Set_inj_local {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : inv2Set u = inv2Set v) : u = v := by
  have h1 := (inv3_fiber_minimum_and_semilattice n).2.2.2.1 u v
  have hle : ∀ w1 w2 : Equiv.Perm (Fin n), inv2Set w1 = inv2Set w2 → w1 = w2 := by
    intro w1 w2 heq
    have hcard : ∀ (w : Equiv.Perm (Fin n)) (x : Fin n),
        (univ.filter fun y : Fin n => w.symm y < w.symm x).card = (w.symm x).1 := by
      intro w x
      refine (card_bij (fun (y : Fin n) _ => (w.symm y).1)
        (fun y hy => mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hy).2))
        (fun _ _ _ _ hy => w.symm.injective (Fin.ext hy))
        (fun i hi => ⟨w ⟨i, lt_trans (mem_range.mp hi) (w.symm x).2⟩,
          mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, mem_range.mp hi]⟩,
          by simp⟩)).trans (card_range _)
    have hsymm : ∀ x : Fin n, w1.symm x = w2.symm x := by
      intro x; refine Fin.ext ?_
      rw [← hcard w1 x, ← hcard w2 x]; congr 1; ext y
      simp only [mem_filter, mem_univ, true_and]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have hiff := Set.ext_iff.mp heq (x, y)
        simpa [inv2Set, hxy] using hiff
      · simp
      · have hiff := Set.ext_iff.mp heq (y, x)
        have hiff' : w1.symm x < w1.symm y ↔ w2.symm x < w2.symm y := by
          simpa [inv2Set, hyx] using hiff
        have hne1 : w1.symm y ≠ w1.symm x := fun e => ne_of_lt hyx (w1.symm.injective e)
        have hne2 : w2.symm y ≠ w2.symm x := fun e => ne_of_lt hyx (w2.symm.injective e)
        constructor <;> intro hl
        · exact lt_of_le_of_ne (le_of_not_gt (mt hiff'.mpr (not_lt_of_gt hl))) hne2
        · exact lt_of_le_of_ne (le_of_not_gt (mt hiff'.mp (not_lt_of_gt hl))) hne1
    refine Equiv.ext fun k => ?_
    have hk := (w1.symm_apply_apply k).symm.trans (hsymm (w1 k))
    exact ((congrArg w2 hk).trans (w2.apply_symm_apply (w1 k))).symm
  let _ := h1
  exact hle u v h

private def IsPrefixDecGt {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) (r : ℕ) : Prop :=
  ∃ f : Fin r → Fin n,
    StrictMono f ∧ (∀ t, f t < a) ∧ (∀ t, w a < w (f t)) ∧ StrictAnti (fun t => w (f t))

private def IsSuffixDecLt {n : ℕ} (w : Equiv.Perm (Fin n)) (b : Fin n) (r : ℕ) : Prop :=
  ∃ f : Fin r → Fin n,
    StrictMono f ∧ (∀ t, b < f t) ∧ (∀ t, w (f t) < w b) ∧ StrictAnti (fun t => w (f t))

private lemma isPrefixDecGt_le {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) {r : ℕ}
    (h : IsPrefixDecGt w a r) : r ≤ a.1 := by
  rcases h with ⟨f, hfm, hfa, _, _⟩
  let g : Fin r → Fin a.1 := fun t => ⟨(f t).1, Fin.lt_def.mp (hfa t)⟩
  have hgi : Function.Injective g := fun x y hxy =>
    hfm.injective (Fin.ext (show (g x).1 = (g y).1 from congrArg Fin.val hxy))
  simpa using Fintype.card_le_of_injective g hgi

private lemma isSuffixDecLt_le {n : ℕ} (w : Equiv.Perm (Fin n)) (b : Fin n) {r : ℕ}
    (h : IsSuffixDecLt w b r) : r ≤ n - 1 - b.1 := by
  rcases h with ⟨f, hfm, hfb, _, _⟩
  let g : Fin r → Fin (n - 1 - b.1) := fun t =>
    ⟨(f t).1 - (b.1 + 1), by have := Fin.lt_def.mp (hfb t); have := (f t).2; omega⟩
  have hgi : Function.Injective g := fun x y hxy => by
    have := congrArg Fin.val hxy; dsimp [g] at this
    have hx := Fin.lt_def.mp (hfb x); have hy := Fin.lt_def.mp (hfb y)
    exact hfm.injective (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective g hgi

private lemma isPrefixDecGt_iff_le {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n) (r : ℕ) :
    IsPrefixDecGt w a r ↔ r ≤ prefixDecGtLen w a := by
  have h0 : (0 : ℕ) ∈ {m | IsPrefixDecGt w a m} :=
    ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  have hbdd : BddAbove {m | IsPrefixDecGt w a m} := ⟨a.1, fun _ hm => isPrefixDecGt_le w a hm⟩
  constructor
  · intro hr; exact le_csSup hbdd hr
  · intro hr
    have hmem : prefixDecGtLen w a ∈ {m | IsPrefixDecGt w a m} :=
      Nat.sSup_mem ⟨0, h0⟩ hbdd
    rcases hmem with ⟨f, hfm, hfa, hfw, hanti⟩
    exact ⟨fun t => f ⟨t.1, lt_of_lt_of_le t.2 hr⟩,
      fun x y h => hfm (Fin.lt_def.mpr (Fin.lt_def.mp h)),
      fun t => hfa _, fun t => hfw _,
      fun x y h => hanti (Fin.lt_def.mpr (Fin.lt_def.mp h))⟩

private lemma isSuffixDecLt_iff_le {n : ℕ} (w : Equiv.Perm (Fin n)) (b : Fin n) (r : ℕ) :
    IsSuffixDecLt w b r ↔ r ≤ suffixDecLtLen w b := by
  have h0 : (0 : ℕ) ∈ {m | IsSuffixDecLt w b m} :=
    ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  have hbdd : BddAbove {m | IsSuffixDecLt w b m} :=
    ⟨n - 1 - b.1, fun _ hm => isSuffixDecLt_le w b hm⟩
  constructor
  · intro hr; exact le_csSup hbdd hr
  · intro hr
    have hmem : suffixDecLtLen w b ∈ {m | IsSuffixDecLt w b m} :=
      Nat.sSup_mem ⟨0, h0⟩ hbdd
    rcases hmem with ⟨f, hfm, hfb, hfw, hanti⟩
    exact ⟨fun t => f ⟨t.1, lt_of_lt_of_le t.2 hr⟩,
      fun x y h => hfm (Fin.lt_def.mpr (Fin.lt_def.mp h)),
      fun t => hfb _, fun t => hfw _,
      fun x y h => hanti (Fin.lt_def.mpr (Fin.lt_def.mp h))⟩

private lemma invKSet_adj_swap_iff {n k : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : b.1 = a.1 + 1) (hw : w b < w a) :
    invKSet k ((Equiv.swap a b).trans w) = invKSet k w ↔
      prefixDecGtLen w a + suffixDecLtLen w b + 3 ≤ k := by
  set w' := (Equiv.swap a b).trans w
  have hsymm : ∀ x, w'.symm x = Equiv.swap a b (w.symm x) := fun x => by
    simp [w', Equiv.trans_apply, Equiv.symm_swap]
  have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hord_single : ∀ (u v : Fin n), u ∉ ({a, b} : Set (Fin n)) →
      (u < a ↔ u < b) ∧ (a < u ↔ b < u) := by
    intro u _ hu
    have hua : u.1 ≠ a.1 := fun e => hu (Or.inl (Fin.ext e))
    have hub : u.1 ≠ b.1 := fun e => hu (Or.inr (Fin.ext e))
    simp only [Fin.lt_def]; omega
  have hnot_both : ∀ f : Fin k → Fin n,
      ¬((∃ t, f t = w b) ∧ (∃ t, f t = w a)) →
      (f ∈ invKSet k w' ↔ f ∈ invKSet k w) := by
    intro f hnb
    simp only [invKSet, Set.mem_ofPred, and_congr_right_iff]
    intro hfm
    have hpair : ∀ t1 t2 : Fin k, t1 < t2 →
        (w'.symm (f t2) < w'.symm (f t1) ↔ w.symm (f t2) < w.symm (f t1)) := by
      intro t1 t2 ht
      rw [hsymm, hsymm]
      have hne_val : f t1 ≠ f t2 := ne_of_lt (hfm ht)
      by_cases h1b : f t1 = w b
      · have h2a : f t2 ≠ w a := fun h => hnb ⟨⟨t1, h1b⟩, ⟨t2, h⟩⟩
        have h2b : f t2 ≠ w b := fun h => hne_val (h1b.trans h.symm)
        have h2out : w.symm (f t2) ∉ ({a, b} : Set (Fin n)) := by
          rintro (h | h)
          · exact h2a (by rw [← h, w.apply_symm_apply])
          · exact h2b (by rw [← h, w.apply_symm_apply])
        have h1eq : w.symm (f t1) = b := by rw [h1b, w.symm_apply_apply]
        rw [h1eq, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (fun h => h2out (Or.inl h)) (fun h => h2out (Or.inr h))]
        exact (hord_single (w.symm (f t2)) a h2out).1
      · by_cases h1a : f t1 = w a
        · have h2b : f t2 ≠ w b := fun h => hnb ⟨⟨t2, h⟩, ⟨t1, h1a⟩⟩
          have h2a : f t2 ≠ w a := fun h => hne_val (h1a.trans h.symm)
          have h2out : w.symm (f t2) ∉ ({a, b} : Set (Fin n)) := by
            rintro (h | h)
            · exact h2a (by rw [← h, w.apply_symm_apply])
            · exact h2b (by rw [← h, w.apply_symm_apply])
          have h1eq : w.symm (f t1) = a := by rw [h1a, w.symm_apply_apply]
          rw [h1eq, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (fun h => h2out (Or.inl h)) (fun h => h2out (Or.inr h))]
          exact (hord_single (w.symm (f t2)) a h2out).1.symm
        · have h1out : w.symm (f t1) ∉ ({a, b} : Set (Fin n)) := by
            rintro (h | h)
            · exact h1a (by rw [← h, w.apply_symm_apply])
            · exact h1b (by rw [← h, w.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h => h1out (Or.inl h)) (fun h => h1out (Or.inr h))]
          by_cases h2b : f t2 = w b
          · have h2eq : w.symm (f t2) = b := by rw [h2b, w.symm_apply_apply]
            rw [h2eq, Equiv.swap_apply_right]
            exact (hord_single (w.symm (f t1)) a h1out).2
          · by_cases h2a : f t2 = w a
            · have h2eq : w.symm (f t2) = a := by rw [h2a, w.symm_apply_apply]
              rw [h2eq, Equiv.swap_apply_left]
              exact (hord_single (w.symm (f t1)) a h1out).2.symm
            · rw [Equiv.swap_apply_of_ne_of_ne
                (fun h => h2a (by rw [← h, w.apply_symm_apply]))
                (fun h => h2b (by rw [← h, w.apply_symm_apply]))]
    exact ⟨fun h t1 t2 ht => (hpair t1 t2 ht).mp (h ht),
      fun h t1 t2 ht => (hpair t1 t2 ht).mpr (h ht)⟩
  have hboth_not_w' : ∀ f : Fin k → Fin n,
      (∃ t, f t = w b) → (∃ t, f t = w a) → f ∉ invKSet k w' := by
    rintro f ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨hfm, hanti⟩
    have ht : t1 < t2 := by
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
      · exact ne_of_lt hw (h1.symm.trans h2)
      · exact not_lt_of_gt hw (h1 ▸ h2 ▸ hfm hgt)
    have hlt := hanti ht
    dsimp only at hlt
    rw [hsymm, hsymm, h1, h2, w.symm_apply_apply, w.symm_apply_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_left, Fin.lt_def] at hlt
    omega
  have heq_iff : invKSet k w' = invKSet k w ↔
      ¬∃ f ∈ invKSet k w, (∃ t, f t = w b) ∧ (∃ t, f t = w a) := by
    constructor
    · rintro heq ⟨f, hfw, hb', ha'⟩
      exact hboth_not_w' f hb' ha' (heq ▸ hfw)
    · intro hno; ext f
      by_cases hboth : (∃ t, f t = w b) ∧ (∃ t, f t = w a)
      · exact ⟨fun h => absurd h (hboth_not_w' f hboth.1 hboth.2),
          fun h => absurd ⟨f, h, hboth⟩ hno⟩
      · exact hnot_both f hboth
  rw [heq_iff]
  set P := prefixDecGtLen w a
  set Q := suffixDecLtLen w b
  suffices hex : (∃ f ∈ invKSet k w, (∃ t, f t = w b) ∧ (∃ t, f t = w a)) ↔ k ≤ P + Q + 2 by
    rw [hex]; omega
  constructor
  · rintro ⟨f, ⟨hfm, hanti⟩, ⟨t1, h1⟩, ⟨t2, h2⟩⟩
    have ht12 : t1 < t2 := by
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
      · exact ne_of_lt hw (h1.symm.trans h2)
      · exact not_lt_of_gt hw (h1 ▸ h2 ▸ hfm hgt)
    have hconsec : t2.1 = t1.1 + 1 := by
      by_contra hnc
      let tm : Fin k := ⟨t1.1 + 1, by have := Fin.lt_def.mp ht12; have := t2.2; omega⟩
      have h1m : w.symm (f tm) < b := by
        simpa [h1] using hanti (show t1 < tm by rw [Fin.lt_def]; dsimp [tm]; omega)
      have hm2 : a < w.symm (f tm) := by
        simpa [h2] using hanti (show tm < t2 by
          rw [Fin.lt_def]; dsimp [tm]; have := Fin.lt_def.mp ht12; omega)
      rw [Fin.lt_def] at h1m hm2; omega
    let s := t1.1
    let r := k - 1 - t2.1
    have hsr : r + s + 2 = k := by have := t2.2; omega
    have hQ : s ≤ Q := by
      rw [← isSuffixDecLt_iff_le]
      let gs : Fin s → Fin n := fun u => w.symm (f ⟨s - 1 - u.1, by have := t1.2; omega⟩)
      refine ⟨gs,
        fun u1 u2 hu => hanti (by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp hu; omega),
        fun u => by
          have hl := hanti (show (⟨s - 1 - u.1, by have := t1.2; omega⟩ : Fin k) < t1 by
            rw [Fin.lt_def]; dsimp [s]; omega)
          dsimp only [gs] at hl ⊢; rwa [h1, w.symm_apply_apply] at hl,
        fun u => by
          dsimp [gs]; rw [w.apply_symm_apply, ← h1]
          exact hfm (by rw [Fin.lt_def]; dsimp [s]; omega),
        fun u1 u2 hu => by
          dsimp [gs]; rw [w.apply_symm_apply, w.apply_symm_apply]
          exact hfm (by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp hu; omega)⟩
    have hP : r ≤ P := by
      rw [← isPrefixDecGt_iff_le]
      let gp : Fin r → Fin n := fun u => w.symm (f ⟨k - 1 - u.1, by omega⟩)
      refine ⟨gp,
        fun u1 u2 hu => hanti (by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp hu; omega),
        fun u => by
          have hl := hanti (show t2 < (⟨k - 1 - u.1, by omega⟩ : Fin k) by
            rw [Fin.lt_def]; dsimp; omega)
          dsimp only [gp] at hl ⊢; rwa [h2, w.symm_apply_apply] at hl,
        fun u => by
          dsimp [gp]; rw [w.apply_symm_apply, ← h2]
          exact hfm (by rw [Fin.lt_def]; dsimp; omega),
        fun u1 u2 hu => by
          dsimp [gp]; rw [w.apply_symm_apply, w.apply_symm_apply]
          exact hfm (by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp hu; omega)⟩
    omega
  · intro hkle
    let s := min Q (k - 2)
    let r := k - 2 - s
    have hsQ : s ≤ Q := min_le_left _ _
    have hrP : r ≤ P := by omega
    have hsr : r + s + 2 = k := by omega
    rcases (isPrefixDecGt_iff_le w a r).mpr hrP with ⟨gp, hgpm, hgpa, hgpw, hgpa'⟩
    rcases (isSuffixDecLt_iff_le w b s).mpr hsQ with ⟨gs, hgsm, hgsb, hgsw, hgsa'⟩
    let f : Fin k → Fin n := fun t =>
      if h1 : t.1 < s then w (gs ⟨s - 1 - t.1, by omega⟩)
      else if h2 : t.1 = s then w b
      else if h3 : t.1 = s + 1 then w a
      else w (gp ⟨k - 1 - t.1, by omega⟩)
    have hf_symm : ∀ t : Fin k, w.symm (f t) =
        if h1 : t.1 < s then gs ⟨s - 1 - t.1, by omega⟩
        else if h2 : t.1 = s then b
        else if h3 : t.1 = s + 1 then a
        else gp ⟨k - 1 - t.1, by omega⟩ := by
      intro t; dsimp only [f]; split_ifs <;> simp
    have hfm : StrictMono f := by
      intro t1 t2 ht
      have hlt : t1.1 < t2.1 := ht
      dsimp only [f]
      by_cases h1a : t1.1 < s
      · rw [dif_pos h1a]
        by_cases h2a : t2.1 < s
        · rw [dif_pos h2a]; exact hgsa' (by rw [Fin.lt_def]; dsimp; omega)
        · rw [dif_neg h2a]
          by_cases h2b : t2.1 = s
          · rw [dif_pos h2b]; exact hgsw _
          · rw [dif_neg h2b]
            by_cases h2c : t2.1 = s + 1
            · rw [dif_pos h2c]; exact lt_trans (hgsw _) hw
            · rw [dif_neg h2c]; exact lt_trans (lt_trans (hgsw _) hw) (hgpw _)
      · rw [dif_neg h1a]
        by_cases h1b : t1.1 = s
        · rw [dif_pos h1b, dif_neg (show ¬t2.1 < s by omega), dif_neg (show ¬t2.1 = s by omega)]
          by_cases h2c : t2.1 = s + 1
          · rw [dif_pos h2c]; exact hw
          · rw [dif_neg h2c]; exact lt_trans hw (hgpw _)
        · rw [dif_neg h1b, dif_neg (show ¬t2.1 < s by omega), dif_neg (show ¬t2.1 = s by omega),
            dif_neg (show ¬t2.1 = s + 1 by omega)]
          by_cases h1c : t1.1 = s + 1
          · rw [dif_pos h1c]; exact hgpw _
          · rw [dif_neg h1c]; exact hgpa' (by rw [Fin.lt_def]; dsimp; omega)
    have hanti : StrictAnti (fun t => w.symm (f t)) := by
      intro t1 t2 ht
      have hlt : t1.1 < t2.1 := ht
      have hab_lt : a < b := by rw [Fin.lt_def]; omega
      dsimp only; rw [hf_symm, hf_symm]
      by_cases h1a : t1.1 < s
      · rw [dif_pos h1a]
        by_cases h2a : t2.1 < s
        · rw [dif_pos h2a]; exact hgsm (by rw [Fin.lt_def]; dsimp; omega)
        · rw [dif_neg h2a]
          by_cases h2b : t2.1 = s
          · rw [dif_pos h2b]; exact hgsb _
          · rw [dif_neg h2b]
            by_cases h2c : t2.1 = s + 1
            · rw [dif_pos h2c]; exact lt_trans hab_lt (hgsb _)
            · rw [dif_neg h2c]; exact lt_trans (lt_trans (hgpa _) hab_lt) (hgsb _)
      · rw [dif_neg h1a]
        by_cases h1b : t1.1 = s
        · rw [dif_pos h1b, dif_neg (show ¬t2.1 < s by omega), dif_neg (show ¬t2.1 = s by omega)]
          by_cases h2c : t2.1 = s + 1
          · rw [dif_pos h2c]; exact hab_lt
          · rw [dif_neg h2c]; exact lt_trans (hgpa _) hab_lt
        · rw [dif_neg h1b, dif_neg (show ¬t2.1 < s by omega), dif_neg (show ¬t2.1 = s by omega),
            dif_neg (show ¬t2.1 = s + 1 by omega)]
          by_cases h1c : t1.1 = s + 1
          · rw [dif_pos h1c]; exact hgpa _
          · rw [dif_neg h1c]; exact hgpm (by rw [Fin.lt_def]; dsimp; omega)
    refine ⟨f, ⟨hfm, hanti⟩, ⟨⟨s, by omega⟩, by simp [f]⟩,
      ⟨⟨s + 1, by omega⟩, by
        have hns : ¬s + 1 < s := by omega
        have hne' : ¬s + 1 = s := by omega
        simp [f, hns]⟩⟩

private lemma a399980_boundary :
    (∀ n : ℕ, 1 ≤ n → a399980 n 1 = 1) ∧
    (∀ n : ℕ, a399980 n 2 = n.factorial) ∧
    (∀ n : ℕ, a399980 n 3 = a399986 n) ∧
    (∀ n : ℕ, 2 ≤ n → a399980 n n = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    unfold a399980
    have hall : ∀ w : Equiv.Perm (Fin n), invKSet 1 w = Set.univ := by
      intro w; ext f
      simp only [invKSet, Set.mem_ofPred, Set.mem_univ, iff_true]
      exact ⟨fun a b h => absurd h (by have := a.2; have := b.2; rw [Fin.lt_def]; omega),
        fun a b h => absurd h (by have := a.2; have := b.2; rw [Fin.lt_def]; omega)⟩
    have hrng : Set.range (fun w : Equiv.Perm (Fin n) => invKSet 1 w) = {Set.univ} := by
      ext S; simp only [Set.mem_range, hall, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨1, h.symm⟩⟩
    rw [hrng, Set.ncard_singleton]
  · intro n
    unfold a399980
    have hinj : Function.Injective (fun w : Equiv.Perm (Fin n) => invKSet 2 w) := by
      intro u v huv
      refine inv2Set_inj_local ?_
      ext ⟨x, y⟩
      simp only [inv2Set, Set.mem_ofPred]
      by_cases hxy : x < y
      · simp only [hxy, true_and]
        let f : Fin 2 → Fin n := fun t => if t.1 = 0 then x else y
        have hfm : StrictMono f := fun t1 t2 ht => by
          have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
          have h1 : t1.1 = 0 := by omega
          have h2 : ¬t2.1 = 0 := by omega
          dsimp only [f]; rwa [if_pos h1, if_neg h2]
        have hiff := Set.ext_iff.mp huv f
        simp only [invKSet, Set.mem_ofPred, hfm, true_and] at hiff
        have hanti_iff : StrictAnti (fun t => u.symm (f t)) ↔ u.symm y < u.symm x :=
          ⟨fun h => by simpa [f] using h (show (0 : Fin 2) < 1 by rw [Fin.lt_def]; norm_num),
           fun h t1 t2 ht => by
             have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
             have h1 : t1.1 = 0 := by omega
             have h2 : ¬t2.1 = 0 := by omega
             dsimp only [f]; rwa [if_pos h1, if_neg h2]⟩
        have hanti_iff' : StrictAnti (fun t => v.symm (f t)) ↔ v.symm y < v.symm x :=
          ⟨fun h => by simpa [f] using h (show (0 : Fin 2) < 1 by rw [Fin.lt_def]; norm_num),
           fun h t1 t2 ht => by
             have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
             have h1 : t1.1 = 0 := by omega
             have h2 : ¬t2.1 = 0 := by omega
             dsimp only [f]; rwa [if_pos h1, if_neg h2]⟩
        rwa [hanti_iff, hanti_iff'] at hiff
      · simp [hxy]
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  · intro n
    unfold a399980 a399986
    let toTuple : Set (Fin 3 → Fin n) → Set (Fin n × Fin n × Fin n) := fun S =>
      {tr | (fun t : Fin 3 => if t.1 = 0 then tr.1 else if t.1 = 1 then tr.2.1 else tr.2.2) ∈ S}
    have hmap : ∀ w : Equiv.Perm (Fin n), toTuple (invKSet 3 w) = inv3Set w := by
      intro w; ext ⟨x, y, z⟩
      simp only [toTuple, invKSet, inv3Set, Set.mem_ofPred]
      constructor
      · rintro ⟨hfm, hanti⟩
        refine ⟨hfm (show (0 : Fin 3) < 1 by rw [Fin.lt_def]; norm_num),
          hfm (show (1 : Fin 3) < 2 by rw [Fin.lt_def]; norm_num),
          hanti (show (1 : Fin 3) < 2 by rw [Fin.lt_def]; norm_num),
          hanti (show (0 : Fin 3) < 1 by rw [Fin.lt_def]; norm_num)⟩
      · rintro ⟨hxy, hyz, hzy, hyx⟩
        refine ⟨fun t1 t2 ht => ?_, fun t1 t2 ht => ?_⟩
        · have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
          rcases (show (t1.1 = 0 ∧ t2.1 = 1) ∨ (t1.1 = 0 ∧ t2.1 = 2) ∨ (t1.1 = 1 ∧ t2.1 = 2)
            by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2, hxy]
          · simp [h1, h2, lt_trans hxy hyz]
          · simp [h1, h2, hyz]
        · have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
          rcases (show (t1.1 = 0 ∧ t2.1 = 1) ∨ (t1.1 = 0 ∧ t2.1 = 2) ∨ (t1.1 = 1 ∧ t2.1 = 2)
            by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2, hyx]
          · simp [h1, h2, lt_trans hzy hyx]
          · simp [h1, h2, hzy]
    have hinj : Set.InjOn toTuple (Set.range fun w : Equiv.Perm (Fin n) => invKSet 3 w) := by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ heq
      ext f
      have hf_eq : f = fun t : Fin 3 =>
          if t.1 = 0 then f 0 else if t.1 = 1 then f 1 else f 2 := by
        funext t; have := t.2
        rcases (show t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 by omega) with h | h | h
        · have : t = 0 := Fin.ext h; simp [this]
        · have : t = 1 := Fin.ext h; simp [this]
        · have : t = 2 := Fin.ext h; simp [this]
      have hiff := Set.ext_iff.mp heq (f 0, f 1, f 2)
      rw [hf_eq]; exact hiff
    have himg : toTuple '' Set.range (fun w : Equiv.Perm (Fin n) => invKSet 3 w) =
        Set.range (@inv3Set n) := by
      ext T; simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨w, rfl⟩, h⟩ => ⟨w, (hmap w).symm.trans h⟩,
        fun ⟨w, hw⟩ => ⟨invKSet 3 w, ⟨w, rfl⟩, (hmap w).trans hw⟩⟩
    rw [← hinj.ncard_image, himg]
  · intro n hn
    unfold a399980
    have hid_only : ∀ f : Fin n → Fin n, StrictMono f ↔ f = id := by
      intro f
      refine ⟨fun hf => funext fun t => Fin.ext ?_, fun h => h ▸ strictMono_id⟩
      simpa using fin_mono_val (fun a b h => Fin.lt_def.mp (hf h))
        (fun _ => Nat.zero_le _) (fun s => by simp [(f s).2]) t
    let rev : Equiv.Perm (Fin n) :=
      { toFun := fun i => ⟨n - 1 - i.1, by omega⟩
        invFun := fun i => ⟨n - 1 - i.1, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun i => Fin.ext (by dsimp; omega) }
    have h1 : invKSet n (1 : Equiv.Perm (Fin n)) = ∅ := by
      ext f; simp only [invKSet, Set.mem_ofPred, hid_only, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hanti⟩
      have := hanti (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by rw [Fin.lt_def]; norm_num)
      change (1 : Equiv.Perm (Fin n)).symm ⟨1, _⟩ < (1 : Equiv.Perm (Fin n)).symm ⟨0, _⟩ at this
      change (1 : Nat) < 0 at this; omega
    have hrev : invKSet n rev = {id} := by
      ext f; simp only [invKSet, Set.mem_ofPred, hid_only, Set.mem_singleton_iff]
      refine ⟨fun h => h.1, fun h => ⟨h, h ▸ fun a b hab => ?_⟩⟩
      change n - 1 - b.1 < n - 1 - a.1; rw [Fin.lt_def] at hab; omega
    have hrng : Set.range (fun w : Equiv.Perm (Fin n) => invKSet n w) = {∅, {id}} := by
      ext S; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl⟩
        by_cases hid : id ∈ invKSet n w
        · right; ext f; exact ⟨fun hf => (hid_only f).mp hf.1, fun hf => hf.symm ▸ hid⟩
        · left; ext f; simp only [Set.mem_empty_iff_false, iff_false]
          intro hf; exact hid ((hid_only f).mp hf.1 ▸ hf)
      · rintro (rfl | rfl)
        · exact ⟨1, h1⟩
        · exact ⟨rev, hrev⟩
    have hne : (∅ : Set (Fin n → Fin n)) ≠ {id} := fun h =>
      Set.notMem_empty id (h.symm ▸ Set.mem_singleton id)
    rw [hrng, Set.ncard_pair hne]

private lemma inv3Set_eq_iff_invKSet3 {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    invKSet 3 u = invKSet 3 v ↔ inv3Set u = inv3Set v := by
  constructor
  · intro h; ext ⟨x, y, z⟩
    let f : Fin 3 → Fin n := fun t => if t.1 = 0 then x else if t.1 = 1 then y else z
    have hiff := Set.ext_iff.mp h f
    have hmem : ∀ w : Equiv.Perm (Fin n), f ∈ invKSet 3 w ↔ (x, y, z) ∈ inv3Set w := by
      intro w; simp only [invKSet, inv3Set, Set.mem_ofPred]
      refine ⟨fun ⟨hm, ha⟩ =>
        ⟨hm (show (0 : Fin 3) < 1 by rw [Fin.lt_def]; norm_num),
         hm (show (1 : Fin 3) < 2 by rw [Fin.lt_def]; norm_num),
         ha (show (1 : Fin 3) < 2 by rw [Fin.lt_def]; norm_num),
         ha (show (0 : Fin 3) < 1 by rw [Fin.lt_def]; norm_num)⟩,
        fun ⟨hxy, hyz, hzy, hyx⟩ => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
      · have := a.2; have := b.2; have : a.1 < b.1 := hab
        rcases (show (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2)
          by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [f]; simp [h1, h2, hxy]
        · dsimp only [f]; simp [h1, h2, lt_trans hxy hyz]
        · dsimp only [f]; simp [h1, h2, hyz]
      · have := a.2; have := b.2; have : a.1 < b.1 := hab
        rcases (show (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2)
          by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only [f]; simp [h1, h2, hyx]
        · dsimp only [f]; simp [h1, h2, lt_trans hzy hyx]
        · dsimp only [f]; simp [h1, h2, hzy]
    rwa [hmem, hmem] at hiff
  · intro h; ext f
    have hiff := Set.ext_iff.mp h (f 0, f 1, f 2)
    have hmem : ∀ w : Equiv.Perm (Fin n), f ∈ invKSet 3 w ↔ (f 0, f 1, f 2) ∈ inv3Set w := by
      intro w; simp only [invKSet, inv3Set, Set.mem_ofPred]
      refine ⟨fun ⟨hm, ha⟩ =>
        ⟨hm (show (0 : Fin 3) < 1 by rw [Fin.lt_def]; norm_num),
         hm (show (1 : Fin 3) < 2 by rw [Fin.lt_def]; norm_num),
         ha (show (1 : Fin 3) < 2 by rw [Fin.lt_def]; norm_num),
         ha (show (0 : Fin 3) < 1 by rw [Fin.lt_def]; norm_num)⟩,
        fun ⟨hxy, hyz, hzy, hyx⟩ => ⟨fun a b hab => ?_, fun a b hab => ?_⟩⟩
      · have := a.2; have := b.2; have : a.1 < b.1 := hab
        rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by
          simp only [Fin.ext_iff]; omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · exact lt_trans hxy hyz
        · exact hyz
      · have := a.2; have := b.2; have : a.1 < b.1 := hab
        rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by
          simp only [Fin.ext_iff]; omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hyx
        · exact lt_trans hzy hyx
        · exact hzy
    rwa [hmem, hmem]

private lemma low_k_unique_irreducible :
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      ∃! u : Equiv.Perm (Fin n), invKSet 2 u = invKSet 2 w ∧ InvKSwapIrreducible 2 u) ∧
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      ∃! u : Equiv.Perm (Fin n), invKSet 3 u = invKSet 3 w ∧ InvKSwapIrreducible 3 u) ∧
    (∀ {n k : ℕ}, 2 ≤ k → n ≤ k → ∀ w : Equiv.Perm (Fin n),
      ∃! u : Equiv.Perm (Fin n), invKSet k u = invKSet k w ∧ InvKSwapIrreducible k u) := by
  have hex_adj_desc : ∀ {n : ℕ} (u : Equiv.Perm (Fin n)), u ≠ 1 →
      ∃ a b : Fin n, b.1 = a.1 + 1 ∧ u b < u a := by
    intro n u hne
    by_contra hno; push Not at hno
    have hmono : StrictMono u := by
      intro x y hxy
      have hlt : x.1 < y.1 := hxy
      have hstep : ∀ d : ℕ, ∀ z : Fin n, z.1 = x.1 + d + 1 → u x < u z := by
        intro d; induction d with
        | zero =>
          intro z hz
          exact lt_of_le_of_ne (hno x z (by omega)) fun e => by
            have := congrArg Fin.val (u.injective e); omega
        | succ d ih =>
          intro z hz
          let z' : Fin n := ⟨x.1 + d + 1, by omega⟩
          exact lt_of_lt_of_le (ih z' rfl) (hno z' z (by change z.1 = x.1 + d + 1 + 1; omega))
      exact hstep (y.1 - x.1 - 1) y (by omega)
    refine hne (Equiv.ext fun x => Fin.ext ?_)
    simpa using fin_mono_val (fun a b h => Fin.lt_def.mp (hmono h))
      (fun _ => Nat.zero_le _) (fun s => by simp [(u s).2]) x
  refine ⟨?_, ?_, ?_⟩
  · intro n w
    have hirr : ∀ u : Equiv.Perm (Fin n), InvKSwapIrreducible 2 u := by
      intro u a b hab hu heq
      have := (invKSet_adj_swap_iff (by norm_num) u a b hab hu).mp heq
      omega
    refine ⟨w, ⟨rfl, hirr w⟩, fun u ⟨hu, _⟩ => inv2Set_inj_local ?_⟩
    ext ⟨x, y⟩; simp only [inv2Set, Set.mem_ofPred]
    by_cases hxy : x < y
    · simp only [hxy, true_and]
      let f : Fin 2 → Fin n := fun t => if t.1 = 0 then x else y
      have hfm : StrictMono f := fun t1 t2 ht => by
        have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
        have h1 : t1.1 = 0 := by omega
        have h2 : ¬t2.1 = 0 := by omega
        dsimp only [f]; rwa [if_pos h1, if_neg h2]
      have hiff := Set.ext_iff.mp hu f
      simp only [invKSet, Set.mem_ofPred, hfm, true_and] at hiff
      have h1' : StrictAnti (fun t => u.symm (f t)) ↔ u.symm y < u.symm x :=
        ⟨fun h => by simpa [f] using h (show (0 : Fin 2) < 1 by rw [Fin.lt_def]; norm_num),
         fun h t1 t2 ht => by
           have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
           have h1 : t1.1 = 0 := by omega
           have h2 : ¬t2.1 = 0 := by omega
           dsimp only [f]; rwa [if_pos h1, if_neg h2]⟩
      have h2' : StrictAnti (fun t => w.symm (f t)) ↔ w.symm y < w.symm x :=
        ⟨fun h => by simpa [f] using h (show (0 : Fin 2) < 1 by rw [Fin.lt_def]; norm_num),
         fun h t1 t2 ht => by
           have := t1.2; have := t2.2; have : t1.1 < t2.1 := ht
           have h1 : t1.1 = 0 := by omega
           have h2 : ¬t2.1 = 0 := by omega
           dsimp only [f]; rwa [if_pos h1, if_neg h2]⟩
      rwa [h1', h2'] at hiff
    · simp [hxy]
  · intro n w
    have hirr3 : ∀ u : Equiv.Perm (Fin n), InvKSwapIrreducible 3 u ↔ occSet60Dual u = ∅ := by
      intro u
      rw [Set.eq_empty_iff_forall_notMem]
      constructor
      · intro hirr i ⟨hin, hocc⟩
        let a : Fin n := ⟨i, by omega⟩
        let b : Fin n := ⟨i + 1, hin⟩
        obtain ⟨hba, _, _⟩ := hocc a b rfl rfl
        have heq := ((inv3_fiber_minimum_and_semilattice n).1 u a b rfl hba).mpr ⟨hin, hocc⟩
        exact hirr a b rfl hba ((inv3Set_eq_iff_invKSet3 _ _).mpr heq)
      · intro hno a b hab hba heq
        have heq3 := (inv3Set_eq_iff_invKSet3 _ _).mp heq
        exact hno a.1 (((inv3_fiber_minimum_and_semilattice n).1 u a b hab hba).mp heq3)
    simp only [inv3Set_eq_iff_invKSet3, hirr3]
    obtain ⟨w0, hw0, huni⟩ := (inv3_fiber_minimum_and_semilattice n).2.2.1 w
    exact ⟨w0, ⟨hw0.2, hw0.1⟩, fun u hu => huni u ⟨hu.2, hu.1⟩⟩
  · intro n k hk hnk w
    have hid_irr : InvKSwapIrreducible k (1 : Equiv.Perm (Fin n)) := fun a b hab h =>
      absurd h (not_lt_of_gt (show (1 : Equiv.Perm (Fin n)) a < (1 : Equiv.Perm (Fin n)) b by
        change a < b; rw [Fin.lt_def]; omega))
    rcases lt_or_eq_of_le hnk with hlt | rfl
    · have hempty : ∀ u : Equiv.Perm (Fin n), invKSet k u = ∅ := by
        intro u; ext f; simp only [invKSet, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hfm, _⟩
        have := Fintype.card_le_of_injective f hfm.injective
        simp only [Fintype.card_fin] at this; omega
      refine ⟨1, ⟨(hempty 1).trans (hempty w).symm, hid_irr⟩, fun u ⟨_, hirr⟩ => ?_⟩
      by_contra hne
      rcases hex_adj_desc u hne with ⟨a, b, hab, hba⟩
      have hP : prefixDecGtLen u a ≤ a.1 :=
        isPrefixDecGt_le u a ((isPrefixDecGt_iff_le u a _).mpr (le_refl _))
      have hQ : suffixDecLtLen u b ≤ n - 1 - b.1 :=
        isSuffixDecLt_le u b ((isSuffixDecLt_iff_le u b _).mpr (le_refl _))
      have hb2 := b.2
      exact hirr a b hab hba ((invKSet_adj_swap_iff hk u a b hab hba).mpr (by omega))
    · have hirr_class : ∀ u : Equiv.Perm (Fin n),
          InvKSwapIrreducible n u → u = 1 ∨ StrictAnti u := by
        intro u hirr
        by_cases h1 : u = 1
        · exact Or.inl h1
        · right
          rcases hex_adj_desc u h1 with ⟨a, b, hab, hba⟩
          have hnot : ¬(prefixDecGtLen u a + suffixDecLtLen u b + 3 ≤ n) :=
            mt (invKSet_adj_swap_iff hk u a b hab hba).mpr (hirr a b hab hba)
          have hP : prefixDecGtLen u a ≤ a.1 :=
            isPrefixDecGt_le u a ((isPrefixDecGt_iff_le u a _).mpr (le_refl _))
          have hQ : suffixDecLtLen u b ≤ n - 1 - b.1 :=
            isSuffixDecLt_le u b ((isSuffixDecLt_iff_le u b _).mpr (le_refl _))
          have hb2 := b.2
          have hPeq : prefixDecGtLen u a = a.1 := by omega
          have hQeq : suffixDecLtLen u b = n - 1 - b.1 := by omega
          rcases (isPrefixDecGt_iff_le u a a.1).mpr (le_of_eq hPeq.symm) with
            ⟨fp, hfpm, hfpa, hfpu, hfpa'⟩
          rcases (isSuffixDecLt_iff_le u b (n - 1 - b.1)).mpr (le_of_eq hQeq.symm) with
            ⟨fs, hfsm, hfsb, hfsu, hfsa'⟩
          have hfp_id : ∀ t : Fin a.1, (fp t).1 = t.1 := fun t => by
            simpa using fin_mono_val (fun x y h => Fin.lt_def.mp (hfpm h))
              (fun _ => Nat.zero_le _) (fun s => by simpa using Fin.lt_def.mp (hfpa s)) t
          have hfs_id : ∀ t : Fin (n - 1 - b.1), (fs t).1 = b.1 + 1 + t.1 := fun t =>
            fin_mono_val (fun x y h => Fin.lt_def.mp (hfsm h))
              (fun s => Fin.lt_def.mp (hfsb s))
              (fun s => by have := (fs s).2; omega) t
          intro x y hxy
          have hlt' : x.1 < y.1 := hxy
          have hfp_x : ∀ (z : Fin n) (hz : z.1 < a.1), z = fp ⟨z.1, hz⟩ :=
            fun z hz => Fin.ext (hfp_id ⟨z.1, hz⟩).symm
          have hfs_x : ∀ (z : Fin n) (hz : b.1 < z.1),
              z = fs ⟨z.1 - (b.1 + 1), by omega⟩ :=
            fun z hz => Fin.ext (by rw [hfs_id]; dsimp; omega)
          by_cases hxa : x.1 < a.1
          · rw [hfp_x x hxa]
            by_cases hya : y.1 < a.1
            · rw [hfp_x y hya]; exact hfpa' (Fin.lt_def.mpr hlt')
            · by_cases hye : y.1 = a.1
              · have : y = a := Fin.ext hye; rw [this]; exact hfpu _
              · by_cases hyb : y.1 = b.1
                · have : y = b := Fin.ext hyb; rw [this]; exact lt_trans hba (hfpu _)
                · rw [hfs_x y (by omega)]
                  exact lt_trans (lt_trans (hfsu _) hba) (hfpu _)
          · by_cases hxe : x.1 = a.1
            · have : x = a := Fin.ext hxe; rw [this]
              by_cases hyb : y.1 = b.1
              · have : y = b := Fin.ext hyb; rw [this]; exact hba
              · rw [hfs_x y (by omega)]; exact lt_trans (hfsu _) hba
            · have hxb : x.1 = b.1 ∨ b.1 < x.1 := by omega
              rcases hxb with hxb | hxb
              · have : x = b := Fin.ext hxb; rw [this, hfs_x y (by omega)]; exact hfsu _
              · rw [hfs_x x hxb, hfs_x y (by omega)]
                exact hfsa' (by rw [Fin.lt_def]; dsimp; omega)
      have hanti_unique : ∀ u1 u2 : Equiv.Perm (Fin n),
          StrictAnti u1 → StrictAnti u2 → u1 = u2 := by
        intro u1 u2 h1 h2
        have hval : ∀ (u : Equiv.Perm (Fin n)), StrictAnti u → ∀ x : Fin n,
            (u x).1 = n - 1 - x.1 := by
          intro u hu x
          have hm := fin_mono_val (f := fun s : Fin n => n - 1 - (u s).1)
            (fun a b h => by
              dsimp only; have := Fin.lt_def.mp (hu h); have := (u a).2; omega)
            (fun _ => Nat.zero_le _) (fun s => by omega) x
          have := (u x).2; omega
        ext x; rw [hval u1 h1, hval u2 h2]
      have h1_empty : invKSet n (1 : Equiv.Perm (Fin n)) = ∅ := by
        ext f; simp only [invKSet, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hfm, hanti⟩
        have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by rw [Fin.lt_def]; norm_num
        exact not_lt_of_gt (hfm h01) (hanti h01)
      by_cases hw_ne : (invKSet n w).Nonempty
      · rcases hw_ne with ⟨f, hfm, hanti⟩
        have hwa : StrictAnti w := by
          have hsymm_a : StrictAnti w.symm := by
            have hfid : ∀ t : Fin n, f t = t := by
              intro t; refine Fin.ext ?_
              simpa using fin_mono_val (fun a b h => Fin.lt_def.mp (hfm h))
                (fun _ => Nat.zero_le _) (fun s => by simp [(f s).2]) t
            intro x y hxy
            simpa [hfid] using hanti hxy
          intro x y hxy
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with he | hlt
          · exact ne_of_lt hxy (w.injective he)
          · have := hsymm_a hlt
            simp only [w.symm_apply_apply] at this
            exact not_lt_of_gt hxy this
        have hw_irr : InvKSwapIrreducible n w := by
          intro a b hab hba heq
          have hne_id : id ∈ invKSet n w := ⟨strictMono_id, fun x y hxy => by
            by_contra hge
            rcases eq_or_lt_of_le (le_of_not_gt hge) with he | hlt
            · exact ne_of_lt hxy (w.symm.injective he)
            · have := hwa hlt; simp only [w.apply_symm_apply] at this
              exact not_lt_of_gt hxy this⟩
          have hid' : id ∈ invKSet n ((Equiv.swap a b).trans w) := heq.symm ▸ hne_id
          have hlt := hid'.2 hba
          have hsw : ∀ z, ((Equiv.swap a b).trans w).symm z = Equiv.swap a b (w.symm z) :=
            fun z => by simp [Equiv.trans_apply, Equiv.symm_swap]
          dsimp only [id] at hlt
          rw [hsw, hsw, w.symm_apply_apply, w.symm_apply_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def] at hlt
          omega
        refine ⟨w, ⟨rfl, hw_irr⟩, fun u ⟨hu, hu_irr⟩ => ?_⟩
        rcases hirr_class u hu_irr with rfl | hua
        · rw [h1_empty] at hu
          exact absurd (hu ▸ ⟨hfm, hanti⟩ : f ∈ (∅ : Set _)) (Set.notMem_empty f)
        · exact hanti_unique u w hua hwa
      · rw [Set.not_nonempty_iff_eq_empty] at hw_ne
        refine ⟨1, ⟨h1_empty.trans hw_ne.symm, hid_irr⟩, fun u ⟨hu, hu_irr⟩ => ?_⟩
        rcases hirr_class u hu_irr with rfl | hua
        · rfl
        · exfalso
          have hid_in : id ∈ invKSet n u := ⟨strictMono_id, fun x y hxy => by
            by_contra hge
            rcases eq_or_lt_of_le (le_of_not_gt hge) with he | hlt
            · exact ne_of_lt hxy (u.symm.injective he)
            · have := hua hlt; simp only [u.apply_symm_apply] at this
              exact not_lt_of_gt hxy this⟩
          rw [hu, hw_ne] at hid_in
          exact Set.notMem_empty id hid_in

private noncomputable def acPermFun {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Fin (n - k))) (i : Fin n) : Fin n :=
  let d := n - k
  have hdn : d = n - k := rfl
  let s := S.card
  have hsc : s = S.card := rfl
  have hcC : (Sᶜ : Finset (Fin d)).card = d - s := by rw [card_compl, Fintype.card_fin]
  let eS := S.orderIsoOfFin rfl
  let eC := (Sᶜ : Finset (Fin d)).orderIsoOfFin hcC
  if h1 : i.1 < s then
    ⟨2 + (eS ⟨i.1, h1⟩).1.1, by have := (eS ⟨i.1, h1⟩).1.2; omega⟩
  else if h2 : i.1 < s + (k - 2) then
    ⟨n - 1 - (i.1 - s), by omega⟩
  else if h3 : i.1 = s + (k - 2) then
    ⟨1, by omega⟩
  else if h4 : i.1 = s + (k - 1) then
    ⟨0, by omega⟩
  else
    have hsle : s ≤ d := by simpa [s, d] using S.card_le_univ
    have hi2 := i.2
    ⟨2 + (eC ⟨i.1 - (s + k), by dsimp [d] at hsle ⊢; omega⟩).1.1,
      by have := (eC ⟨i.1 - (s + k), by dsimp [d] at hsle ⊢; omega⟩).1.2; omega⟩

private lemma antichainPermFun_injective {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Fin (n - k))) :
    Function.Injective (acPermFun hk hn S) := by
  have hsle : S.card ≤ n - k := by simpa using S.card_le_univ
  let d := n - k
  have hdn : d = n - k := rfl
  let s := S.card
  have hsc : s = S.card := rfl
  have hcC : (Sᶜ : Finset (Fin d)).card = d - s := by rw [card_compl, Fintype.card_fin]
  let eS := S.orderIsoOfFin rfl
  let eC := (Sᶜ : Finset (Fin d)).orderIsoOfFin hcC
  have hregion : ∀ i : Fin n,
      let v := (acPermFun hk hn S i).1
      (i.1 < s → 2 ≤ v ∧ v ≤ d + 1 ∧ ∃ hv : v - 2 < d, (⟨v - 2, hv⟩ : Fin d) ∈ S) ∧
      (s ≤ i.1 ∧ i.1 < s + (k - 2) → d + 2 ≤ v) ∧
      (i.1 = s + (k - 2) → v = 1) ∧
      (i.1 = s + (k - 1) → v = 0) ∧
      (s + k ≤ i.1 → 2 ≤ v ∧ v ≤ d + 1 ∧ ∃ hv : v - 2 < d, (⟨v - 2, hv⟩ : Fin d) ∈ Sᶜ) := by
    intro i
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' : i.1 < S.card := h
      unfold acPermFun; rw [dif_pos h']
      have hlt := (eS ⟨i.1, h'⟩).1.2
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by
        have hm := (eS ⟨i.1, h'⟩).2; convert hm using 1; apply Fin.ext
        exact Nat.add_sub_cancel_left 2 _⟩
    · unfold acPermFun
      rw [dif_neg (show ¬i.1 < S.card by dsimp [s] at h1; omega),
        dif_pos (show i.1 < S.card + (k - 2) from h2)]; dsimp; omega
    · unfold acPermFun
      rw [dif_neg (show ¬i.1 < S.card by dsimp [s] at h; omega),
        dif_neg (show ¬i.1 < S.card + (k - 2) by dsimp [s] at h; omega),
        dif_pos (show i.1 = S.card + (k - 2) from h)]
    · unfold acPermFun
      rw [dif_neg (show ¬i.1 < S.card by dsimp [s] at h; omega),
        dif_neg (show ¬i.1 < S.card + (k - 2) by dsimp [s] at h; omega),
        dif_neg (show ¬i.1 = S.card + (k - 2) by dsimp [s] at h; omega),
        dif_pos (show i.1 = S.card + (k - 1) from h)]
    · have hn1 : ¬i.1 < S.card := by dsimp [s] at h; omega
      have hn2 : ¬i.1 < S.card + (k - 2) := by dsimp [s] at h; omega
      have hn3 : ¬i.1 = S.card + (k - 2) := by dsimp [s] at h; omega
      have hn4 : ¬i.1 = S.card + (k - 1) := by dsimp [s] at h; omega
      unfold acPermFun; rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_neg hn4]
      have hlt := (eC ⟨i.1 - (S.card + k), by dsimp [s] at h; omega⟩).1.2
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega,
        by
        have hm := (eC ⟨i.1 - (S.card + k), by dsimp [s] at h; omega⟩).2;
        convert hm using 1; apply Fin.ext
        exact Nat.add_sub_cancel_left 2 _⟩
  intro i1 i2 heq
  have hv : (acPermFun hk hn S i1).1 = (acPermFun hk hn S i2).1 :=
    congrArg Fin.val heq
  obtain ⟨r1a, r1b, r1c, r1d, r1e⟩ := hregion i1
  obtain ⟨r2a, r2b, r2c, r2d, r2e⟩ := hregion i2
  have hcases : ∀ x : Fin n,
      x.1 < s ∨ (s ≤ x.1 ∧ x.1 < s + (k - 2)) ∨ x.1 = s + (k - 2) ∨
        x.1 = s + (k - 1) ∨ s + k ≤ x.1 := fun x => by omega
  rcases hcases i1 with c1 | c1 | c1 | c1 | c1 <;>
    rcases hcases i2 with c2 | c2 | c2 | c2 | c2
  · have c1' : i1.1 < S.card := c1
    have c2' : i2.1 < S.card := c2
    unfold acPermFun at hv; rw [dif_pos c1', dif_pos c2'] at hv; dsimp at hv
    have he : (eS ⟨i1.1, c1'⟩).1 = (eS ⟨i2.1, c2'⟩).1 :=
      Fin.ext (by rw [Nat.add_right_inj] at hv; exact hv)
    have hi := eS.injective (Subtype.ext he)
    exact Fin.ext (show (⟨i1.1, c1'⟩ : Fin S.card).1 = (⟨i2.1, c2'⟩ : Fin S.card).1 from
      congrArg Fin.val hi)
  · have := r1a c1; have := r2b c2; omega
  · have := r1a c1; have := r2c c2; omega
  · have := r1a c1; have := r2d c2; omega
  · obtain ⟨_, _, hv1, hm1⟩ := r1a c1
    obtain ⟨_, _, hv2, hm2⟩ := r2e c2
    have : (⟨(acPermFun hk hn S i1).1 - 2, hv1⟩ : Fin d) =
        ⟨(acPermFun hk hn S i2).1 - 2, hv2⟩ := Fin.ext (by dsimp; omega)
    exact absurd (this ▸ hm1) (mem_compl.mp hm2)
  · have := r1b c1; have := r2a c2; omega
  · unfold acPermFun at hv
    rw [dif_neg (show ¬i1.1 < S.card by dsimp [s] at c1; omega),
      dif_pos (show i1.1 < S.card + (k - 2) from c1.2),
      dif_neg (show ¬i2.1 < S.card by dsimp [s] at c2; omega),
      dif_pos (show i2.1 < S.card + (k - 2) from c2.2)] at hv
    dsimp at hv; exact Fin.ext (by dsimp [s] at c1 c2; omega)
  · have := r1b c1; have := r2c c2; omega
  · have := r1b c1; have := r2d c2; omega
  · have := r1b c1; have := r2e c2; omega
  · have := r1c c1; have := r2a c2; omega
  · have := r1c c1; have := r2b c2; omega
  · exact Fin.ext (c1.trans c2.symm)
  · have := r1c c1; have := r2d c2; omega
  · have := r1c c1; have := r2e c2; omega
  · have := r1d c1; have := r2a c2; omega
  · have := r1d c1; have := r2b c2; omega
  · have := r1d c1; have := r2c c2; omega
  · exact Fin.ext (c1.trans c2.symm)
  · have := r1d c1; have := r2e c2; omega
  · obtain ⟨_, _, hv1, hm1⟩ := r1e c1
    obtain ⟨_, _, hv2, hm2⟩ := r2a c2
    have : (⟨(acPermFun hk hn S i2).1 - 2, hv2⟩ : Fin d) =
        ⟨(acPermFun hk hn S i1).1 - 2, hv1⟩ := Fin.ext (by dsimp; omega)
    exact absurd (this ▸ hm2) (mem_compl.mp hm1)
  · have := r1e c1; have := r2b c2; omega
  · have := r1e c1; have := r2c c2; omega
  · have := r1e c1; have := r2d c2; omega
  · unfold acPermFun at hv
    dsimp [s] at c1 c2
    rw [dif_neg (show ¬i1.1 < S.card by omega), dif_neg (show ¬i1.1 < S.card + (k - 2) by omega),
      dif_neg (show ¬i1.1 = S.card + (k - 2) by omega),
      dif_neg (show ¬i1.1 = S.card + (k - 1) by omega),
      dif_neg (show ¬i2.1 < S.card by omega), dif_neg (show ¬i2.1 < S.card + (k - 2) by omega),
      dif_neg (show ¬i2.1 = S.card + (k - 2) by omega),
      dif_neg (show ¬i2.1 = S.card + (k - 1) by omega)] at hv
    dsimp at hv
    have he : (eC ⟨i1.1 - (S.card + k), by omega⟩).1 = (eC ⟨i2.1 - (S.card + k), by omega⟩).1 :=
      Fin.ext (by rw [Nat.add_right_inj] at hv; exact hv)
    have hi := eC.injective (Subtype.ext he)
    have : i1.1 - (S.card + k) = i2.1 - (S.card + k) := congrArg Fin.val hi
    exact Fin.ext (by omega)

private noncomputable def antichainPerm {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n)
    (S : Finset (Fin (n - k))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (acPermFun hk hn S)
    (Finite.injective_iff_bijective.mp (antichainPermFun_injective hk hn S))

private lemma high_k_exponential_minima {n k : ℕ} (hk : 4 ≤ k) (hn : k + 1 ≤ n) :
    ∃ (I : Set (Fin k → Fin n)) (A : Set (Equiv.Perm (Fin n))),
      I.ncard = 1 ∧
      A.ncard = 2 ^ (n - k) ∧
      (∀ u ∈ A, invKSet k u = I ∧ InvKSwapIrreducible k u) ∧
      (∀ u ∈ A, ∀ v : Equiv.Perm (Fin n), invKSet k v = I → inv2Set v ⊆ inv2Set u → v = u) := by
  let d := n - k
  have hdn : d = n - k := rfl
  let f0 : Fin k → Fin n := fun t =>
    if t.1 = 0 then ⟨0, by omega⟩
    else if t.1 = 1 then ⟨1, by omega⟩
    else ⟨d + t.1, by omega⟩
  have hf0_mono : StrictMono f0 := by
    intro t1 t2 ht
    have hlt : t1.1 < t2.1 := ht
    dsimp only [f0]; split_ifs <;> simp only [Fin.lt_def] <;> omega
  let I : Set (Fin k → Fin n) := {f0}
  let A : Set (Equiv.Perm (Fin n)) := Set.range (antichainPerm hk hn)
  have hsymm_props : ∀ (S : Finset (Fin d)),
      let w := antichainPerm hk hn S
      let s := S.card
      (w.symm ⟨0, by omega⟩ = ⟨s + (k - 1),
        by have hsd : s ≤ d := le_trans (card_le_univ S) (by simp); omega⟩) ∧
      (w.symm ⟨1, by omega⟩ = ⟨s + (k - 2),
        by have hsd : s ≤ d := le_trans (card_le_univ S) (by simp); omega⟩) ∧
      (∀ (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t < k),
        w.symm ⟨d + t, by omega⟩ =
          ⟨s + (k - 1 - t), by have hsd : s ≤ d := le_trans (card_le_univ S) (by simp); omega⟩) ∧
      (∀ r : Fin d, r ∈ S → (w.symm ⟨2 + r.1, by omega⟩).1 < s) ∧
      (∀ r : Fin d, r ∉ S → s + k ≤ (w.symm ⟨2 + r.1, by omega⟩).1) := by
    intro S w s
    have hsle : s ≤ d := by simpa [s, d] using S.card_le_univ
    have happ : ∀ (i : Fin n) (x : Fin n), acPermFun hk hn S i = x → w.symm x = i :=
      fun i x h => by rw [← h]; exact w.symm_apply_apply i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine happ ⟨s + (k - 1), by omega⟩ _ (Fin.ext ?_)
      unfold acPermFun; dsimp only; split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
    · refine happ ⟨s + (k - 2), by omega⟩ _ (Fin.ext ?_)
      unfold acPermFun; dsimp only; split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
    · intro t ht1 ht2
      refine happ ⟨s + (k - 1 - t), by omega⟩ _ (Fin.ext ?_)
      unfold acPermFun; dsimp only; split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
    · intro r hr
      let eS := S.orderIsoOfFin (rfl : S.card = s)
      let i : Fin n := ⟨(eS.symm ⟨r, hr⟩).1, by have := (eS.symm ⟨r, hr⟩).2; omega⟩
      have hi : w.symm ⟨2 + r.1, by omega⟩ = i := by
        refine happ i _ (Fin.ext ?_)
        have hlt : i.1 < s := (eS.symm ⟨r, hr⟩).2
        dsimp only [s, d] at *; simp only [acPermFun, hlt, ↓reduceDIte]
        have he : (⟨i.1, hlt⟩ : Fin s) = eS.symm ⟨r, hr⟩ := Fin.ext rfl
        rw [he, eS.apply_symm_apply]
      rw [hi]; exact (eS.symm ⟨r, hr⟩).2
    · intro r hr
      have hcC : (Sᶜ : Finset (Fin d)).card = d - s := by rw [card_compl, Fintype.card_fin]
      let eC := (Sᶜ : Finset (Fin d)).orderIsoOfFin hcC
      let idx := eC.symm ⟨r, mem_compl.mpr hr⟩
      let i : Fin n := ⟨s + k + idx.1, by have := idx.2; omega⟩
      have hi : w.symm ⟨2 + r.1, by omega⟩ = i := by
        refine happ i _ (Fin.ext ?_)
        have h1 : ¬i.1 < s := by dsimp [i]; omega
        have h2 : ¬i.1 < s + (k - 2) := by dsimp [i]; omega
        have h3 : ¬i.1 = s + (k - 2) := by dsimp [i]; omega
        have h4 : ¬i.1 = s + (k - 1) := by dsimp [i]; omega
        dsimp only [s, d] at *; simp only [acPermFun, h1, h2, h3, h4, ↓reduceDIte]
        have he : (⟨i.1 - (s + k), by omega⟩ : Fin (d - s)) = idx :=
          Fin.ext (by dsimp [i]; omega)
        rw [he, eC.apply_symm_apply]
      rw [hi]; dsimp [i]; omega
  have hinvK : ∀ S : Finset (Fin d), invKSet k (antichainPerm hk hn S) = I := by
    intro S
    obtain ⟨h0, h1, htop, hS_in, hS_out⟩ := hsymm_props S
    set w := antichainPerm hk hn S
    set s := S.card
    have hsle : s ≤ d := by simpa [s, d] using S.card_le_univ
    have hS_in' : ∀ r : Fin d, r ∈ S → (w.symm ⟨2 + r.1, by omega⟩).1 < S.card := hS_in
    have hS_out' : ∀ r : Fin d, r ∉ S → S.card + k ≤ (w.symm ⟨2 + r.1, by omega⟩).1 := hS_out
    have hf0_symm : ∀ t : Fin k, (w.symm (f0 t)).1 = s + (k - 1 - t.1) := by
      intro t; dsimp only [f0]
      by_cases ht0 : t.1 = 0
      · rw [if_pos ht0, h0]; dsimp; omega
      · by_cases ht1 : t.1 = 1
        · rw [if_neg ht0, if_pos ht1, h1]; dsimp; omega
        · rw [if_neg ht0, if_neg ht1, htop t.1 (by omega) t.2]
    have hf0_in : f0 ∈ invKSet k w :=
      ⟨hf0_mono, fun t1 t2 ht => by
        rw [Fin.lt_def, hf0_symm, hf0_symm]
        have : t1.1 < t2.1 := ht; have := t2.2; omega⟩
    have hL_mono : ∀ i1 i2 : Fin n, i1.1 < i2.1 → i2.1 < s → w i1 < w i2 := by
      intro i1 i2 h12 h2s
      have h1s : i1.1 < s := lt_trans h12 h2s
      change acPermFun hk hn S i1 < acPermFun hk hn S i2
      dsimp only [s, d] at *; simp only [acPermFun, h1s, h2s, ↓reduceDIte, Fin.lt_def]
      have hlt : ((S.orderIsoOfFin rfl) ⟨i1.1, h1s⟩).1.1 <
          ((S.orderIsoOfFin rfl) ⟨i2.1, h2s⟩).1.1 :=
        Fin.lt_def.mp (Subtype.mk_lt_mk.mp
          ((S.orderIsoOfFin rfl).strictMono (Fin.lt_def.mpr h12)))
      omega
    have hR_mono : ∀ i1 i2 : Fin n, s + k ≤ i1.1 → i1.1 < i2.1 → w i1 < w i2 := by
      intro i1 i2 h1r h12
      have hcC : (Sᶜ : Finset (Fin d)).card = d - s := by rw [card_compl, Fintype.card_fin]
      change acPermFun hk hn S i1 < acPermFun hk hn S i2
      have h1a : ¬i1.1 < s := by omega
      have h1b : ¬i1.1 < s + (k - 2) := by omega
      have h1c : ¬i1.1 = s + (k - 2) := by omega
      have h1d : ¬i1.1 = s + (k - 1) := by omega
      have h2a : ¬i2.1 < s := by omega
      have h2b : ¬i2.1 < s + (k - 2) := by omega
      have h2c : ¬i2.1 = s + (k - 2) := by omega
      have h2d : ¬i2.1 = s + (k - 1) := by omega
      dsimp only [s, d] at *; simp only [acPermFun, h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d,
        ↓reduceDIte, Fin.lt_def]
      have hlt : (((Sᶜ : Finset (Fin d)).orderIsoOfFin hcC) ⟨i1.1 - (s + k), by omega⟩).1.1 <
          (((Sᶜ : Finset (Fin d)).orderIsoOfFin hcC) ⟨i2.1 - (s + k), by omega⟩).1.1 :=
        Fin.lt_def.mp (Subtype.mk_lt_mk.mp
          (((Sᶜ : Finset (Fin d)).orderIsoOfFin hcC).strictMono
            (Fin.lt_def.mpr (by change i1.1 - (S.card + k) < i2.1 - (S.card + k); omega))))
      exact Nat.add_lt_add_left hlt 2
    ext f; simp only [I, Set.mem_singleton_iff]
    refine ⟨fun ⟨hfm, hanti⟩ => ?_, fun h => h ▸ hf0_in⟩
    let p : Fin k → Fin n := fun t => w.symm (f t)
    have hanti_p : StrictAnti p := hanti
    have hwp : ∀ t, w (p t) = f t := fun t => w.apply_symm_apply _
    have hno_L : ∀ t : Fin k, s ≤ (p t).1 := by
      intro tL; by_contra hltL
      have hL_uniq : ∀ t : Fin k, (p t).1 < s → t = tL := by
        intro t ht
        rcases lt_trichotomy t tL with h | h | h
        · have hp : (p tL).1 < (p t).1 := hanti_p h
          have hw' := hL_mono (p tL) (p t) hp ht
          rw [hwp, hwp] at hw'; exact absurd hw' (not_lt_of_gt (hfm h))
        · exact h
        · have hp : (p t).1 < (p tL).1 := hanti_p h
          have hw' := hL_mono (p t) (p tL) hp (by omega)
          rw [hwp, hwp] at hw'; exact absurd hw' (not_lt_of_gt (hfm h))
      have hvalL : (f tL).1 ≤ d + 1 := by
        rw [← hwp tL]; change (acPermFun hk hn S (p tL)).1 ≤ d + 1
        have hl : (p tL).1 < s := by omega
        dsimp only [s, d] at *; simp only [acPermFun, hl, ↓reduceDIte]
        have := ((S.orderIsoOfFin rfl) ⟨(p tL).1, hl⟩).1.2; omega
      have hno_top : ∀ t : Fin k, ¬(s ≤ (p t).1 ∧ (p t).1 < s + (k - 2)) := by
        rintro t ⟨h1', h2'⟩
        have hvalT : d + 2 ≤ (f t).1 := by
          rw [← hwp t]; change d + 2 ≤ (acPermFun hk hn S (p t)).1
          have hn1 : ¬(p t).1 < s := by omega
          dsimp only [s, d] at *; simp only [acPermFun, hn1, h2', ↓reduceDIte]; omega
        have htlt : t < tL := by
          by_contra hge
          have := Fin.lt_def.mp (hanti_p (lt_of_le_of_ne (le_of_not_gt hge)
            fun e => by subst e; omega))
          omega
        exact absurd (Fin.lt_def.mp (hfm htlt)) (by omega)
      have hR_le : (univ.filter fun t : Fin k => s + (k - 2) ≤ (p t).1).card ≤ 2 := by
        by_cases hexR : ∃ tR : Fin k, s + k ≤ (p tR).1
        · rcases hexR with ⟨tR, htR⟩
          have hsub : (univ.filter fun t : Fin k => s + (k - 2) ≤ (p t).1) ⊆ {tR} := by
            intro t ht
            rw [mem_singleton]
            have hge := (mem_filter.mp ht).2
            by_cases htk : s + k ≤ (p t).1
            · rcases lt_trichotomy t tR with h | h | h
              · have := hR_mono (p tR) (p t) htR (hanti_p h)
                rw [hwp, hwp] at this; exact absurd this (not_lt_of_gt (hfm h))
              · exact h
              · have := hR_mono (p t) (p tR) htk (hanti_p h)
                rw [hwp, hwp] at this; exact absurd this (not_lt_of_gt (hfm h))
            · exfalso
              have hvalB : (f t).1 ≤ 1 := by
                rw [← hwp t]; change (acPermFun hk hn S (p t)).1 ≤ 1
                unfold acPermFun; dsimp only
                split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
              have hvalR : 2 ≤ (f tR).1 := by
                rw [← hwp tR]; change 2 ≤ (acPermFun hk hn S (p tR)).1
                unfold acPermFun; dsimp only
                split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
              have htr_lt : tR < t := by
                by_contra hge
                have := Fin.lt_def.mp (hanti_p (lt_of_le_of_ne (le_of_not_gt hge)
                  fun e => by subst e; omega))
                omega
              exact absurd (Fin.lt_def.mp (hfm htr_lt)) (by omega)
          exact le_trans (card_le_card hsub) (by simp)
        · push Not at hexR
          let g : {t : Fin k // s + (k - 2) ≤ (p t).1} → Fin 2 := fun x =>
            ⟨(p x.1).1 - (s + (k - 2)), by have := x.2; have := hexR x.1; omega⟩
          have hgi : Function.Injective g := fun x y hxy => by
            have := congrArg Fin.val hxy; dsimp [g] at this
            have hx := x.2; have hy := y.2
            exact Subtype.ext (hanti_p.injective (Fin.ext (by omega)))
          have := Fintype.card_le_of_injective g hgi
          rwa [Fintype.card_subtype, Fintype.card_fin] at this
      have huniv : (univ : Finset (Fin k)) ⊆
          insert tL (univ.filter fun t : Fin k => s + (k - 2) ≤ (p t).1) := by
        intro t _
        by_cases hts : (p t).1 < s
        · exact mem_insert.mpr (Or.inl (hL_uniq t hts))
        · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩))
          have := hno_top t; omega
      have hkc := le_trans (card_le_card huniv) (card_insert_le _ _)
      rw [card_fin] at hkc; omega
    have hno_R : ∀ t : Fin k, (p t).1 < s + k := by
      intro tR; by_contra hgeR
      have hR_uniq : ∀ t : Fin k, s + k ≤ (p t).1 → t = tR := by
        intro t ht
        rcases lt_trichotomy t tR with h | h | h
        · have := hR_mono (p tR) (p t) (by omega) (hanti_p h)
          rw [hwp, hwp] at this; exact absurd this (not_lt_of_gt (hfm h))
        · exact h
        · have := hR_mono (p t) (p tR) ht (hanti_p h)
          rw [hwp, hwp] at this; exact absurd this (not_lt_of_gt (hfm h))
      have hvalR : 2 ≤ (f tR).1 := by
        rw [← hwp tR]; change 2 ≤ (acPermFun hk hn S (p tR)).1
        unfold acPermFun; dsimp only; split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
      have hno_bot : ∀ t : Fin k, ¬(s + (k - 2) ≤ (p t).1 ∧ (p t).1 < s + k) := by
        rintro t ⟨h1', h2'⟩
        have hvalB : (f t).1 ≤ 1 := by
          rw [← hwp t]; change (acPermFun hk hn S (p t)).1 ≤ 1
          unfold acPermFun; dsimp only; split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
        have htr_lt : tR < t := by
          by_contra hge
          have := Fin.lt_def.mp (hanti_p (lt_of_le_of_ne (le_of_not_gt hge)
            fun e => by subst e; omega))
          omega
        exact absurd (Fin.lt_def.mp (hfm htr_lt)) (by omega)
      let topS := univ.filter fun t : Fin k => s ≤ (p t).1 ∧ (p t).1 < s + (k - 2)
      have htop_le : topS.card ≤ k - 2 := by
        let g : {t : Fin k // t ∈ topS} → Fin (k - 2) := fun x =>
          ⟨(p x.1).1 - s, by have := (mem_filter.mp x.2).2; omega⟩
        have hgi : Function.Injective g := fun x y hxy => by
          have := congrArg Fin.val hxy; dsimp [g] at this
          have := (mem_filter.mp x.2).2; have := (mem_filter.mp y.2).2
          exact Subtype.ext (hanti_p.injective (Fin.ext (by omega)))
        have := Fintype.card_le_of_injective g hgi
        simpa [Fintype.card_subtype, topS] using this
      have huniv : (univ : Finset (Fin k)) ⊆ insert tR topS := by
        intro t _
        by_cases htk : s + k ≤ (p t).1
        · exact mem_insert.mpr (Or.inl (hR_uniq t htk))
        · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, hno_L t, ?_⟩))
          have := hno_bot t; omega
      have hkc := le_trans (card_le_card huniv) (card_insert_le _ _)
      rw [card_fin] at hkc; omega
    have hp_val : ∀ t : Fin k, (p t).1 = s + (k - 1 - t.1) := by
      intro t
      have hm := fin_mono_val (f := fun u : Fin k => s + (k - 1) - (p u).1)
        (fun a b h => by dsimp only; have : (p b).1 < (p a).1 := hanti_p h; have := hno_R a; omega)
        (fun _ => Nat.zero_le _) (fun u => by have := hno_L u; omega) t
      have := hno_L t; have := hno_R t; omega
    funext t
    have hpe : p t = w.symm (f0 t) := Fin.ext ((hp_val t).trans (hf0_symm t).symm)
    simpa [p] using congrArg w hpe
  have hmin : ∀ (S : Finset (Fin d)) (v : Equiv.Perm (Fin n)),
      invKSet k v = I → inv2Set v ⊆ inv2Set (antichainPerm hk hn S) →
      v = antichainPerm hk hn S := by
    intro S v hv hsub
    obtain ⟨h0, h1, htop, hS_in, hS_out⟩ := hsymm_props S
    set w := antichainPerm hk hn S
    set s := S.card
    have hsle : s ≤ d := by simpa [s, d] using S.card_le_univ
    have hS_in' : ∀ r : Fin d, r ∈ S → (w.symm ⟨2 + r.1, by omega⟩).1 < S.card := hS_in
    have hS_out' : ∀ r : Fin d, r ∉ S → S.card + k ≤ (w.symm ⟨2 + r.1, by omega⟩).1 := hS_out
    have hf0_v : f0 ∈ invKSet k v := by rw [hv]; exact Set.mem_singleton f0
    have hnot_inv : ∀ x y : Fin n, x < y → w.symm x < w.symm y → v.symm x < v.symm y := by
      intro x y hxy hwx
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with he | hlt
      · exact ne_of_lt hxy (v.symm.injective he.symm)
      · have hm : (x, y) ∈ inv2Set w := hsub ⟨hxy, hlt⟩; exact not_lt_of_gt hwx hm.2
    let x1 : Fin n := ⟨1, by omega⟩
    let xd2 : Fin n := ⟨d + 2, by omega⟩
    have hv_f0 : ∀ t1 t2 : Fin k, t1 < t2 → v.symm (f0 t2) < v.symm (f0 t1) :=
      fun _ _ h => hf0_v.2 h
    have h1_eq : f0 ⟨1, by omega⟩ = x1 := by simp [f0, x1]
    have hd2_eq : f0 ⟨2, by omega⟩ = xd2 := by simp [f0, xd2]
    have hv_d2_1 : v.symm xd2 < v.symm x1 := by
      rw [← h1_eq, ← hd2_eq]; exact hv_f0 _ _ (by rw [Fin.lt_def]; norm_num)
    have hv_S_lt : ∀ r : Fin d, r ∈ S → v.symm ⟨2 + r.1, by omega⟩ < v.symm xd2 := by
      intro r hr
      refine hnot_inv _ xd2 (by rw [Fin.lt_def]; dsimp [xd2]; omega) ?_
      rw [Fin.lt_def, htop 2 (by omega) (by omega)]
      have hlt := hS_in' r hr
      change (w.symm _).1 < S.card + (k - 1 - 2); omega
    have hv_SC_gt : ∀ r : Fin d, r ∉ S → v.symm x1 < v.symm ⟨2 + r.1, by omega⟩ := by
      intro r hr
      refine hnot_inv x1 _ (by rw [Fin.lt_def]; dsimp [x1]; omega) ?_
      rw [Fin.lt_def, h1]
      have hgt := hS_out' r hr
      change S.card + (k - 2) < (w.symm _).1; omega
    have hclass : ∀ z : Fin n,
        (∃ t : Fin k, z = f0 t) ∨ (∃ r : Fin d, z = ⟨2 + r.1, by omega⟩) := by
      intro z
      by_cases hz1 : z.1 ≤ 1
      · left
        rcases (show z.1 = 0 ∨ z.1 = 1 by omega) with h | h
        · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [f0, h])⟩
        · exact ⟨⟨1, by omega⟩, Fin.ext (by simp [f0, h])⟩
      · by_cases hzd : z.1 ≤ d + 1
        · right; exact ⟨⟨z.1 - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · left; refine ⟨⟨z.1 - d, by have := z.2; omega⟩, Fin.ext (by
            have c1 : z.1 - d ≠ 0 := by omega
            have c2 : z.1 - d ≠ 1 := by omega
            simp only [f0, c1, c2, ↓reduceIte]; omega)⟩
    refine inv2Set_inj_local (Set.Subset.antisymm hsub ?_)
    rintro ⟨x, y⟩ ⟨hxy, hwy⟩
    refine ⟨hxy, ?_⟩
    rcases hclass x with ⟨tx, rfl⟩ | ⟨rx, rfl⟩ <;>
      rcases hclass y with ⟨ty, rfl⟩ | ⟨ry, rfl⟩
    · have htxy : tx < ty := by
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
        · exact lt_irrefl _ hxy
        · exact not_lt_of_gt hxy (hf0_mono hgt)
      exact hv_f0 tx ty htxy
    · have htx1 : tx.1 ≤ 1 := by
        by_contra hgt
        have : f0 tx = ⟨d + tx.1, by omega⟩ := by simp only [f0]; split_ifs <;> omega
        rw [this, Fin.lt_def] at hxy; have := ry.2; dsimp only at hxy; omega
      have hry : ry ∈ S := by
        by_contra hnot
        have hpos_y := hS_out ry hnot
        have hpos_x : (w.symm (f0 tx)).1 ≤ s + (k - 1) := by
          rcases (show tx.1 = 0 ∨ tx.1 = 1 by omega) with h | h
          · have : f0 tx = ⟨0, by omega⟩ := by simp [f0, h]
            rw [this, h0]
          · have : f0 tx = ⟨1, by omega⟩ := by simp [f0, h]
            rw [this, h1]
            change S.card + (k - 2) ≤ s + (k - 1); dsimp only [s]; omega
        have hwy' : (w.symm ⟨2 + ry.1, by omega⟩).1 < (w.symm (f0 tx)).1 := hwy
        dsimp only [s] at hpos_x; omega
      have h1_le_tx : v.symm x1 ≤ v.symm (f0 tx) := by
        rcases (show tx.1 = 0 ∨ tx.1 = 1 by omega) with h | h
        · have htx : tx = ⟨0, by omega⟩ := Fin.ext h
          rw [← h1_eq, htx]
          exact le_of_lt (hv_f0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by rw [Fin.lt_def]; norm_num))
        · have : tx = ⟨1, by omega⟩ := Fin.ext h; rw [this, h1_eq]
      exact lt_of_lt_of_le (lt_trans (hv_S_lt ry hry) hv_d2_1) h1_le_tx
    · have hty2 : 2 ≤ ty.1 := by
        by_contra hlt
        have : (f0 ty).1 ≤ 1 := by dsimp only [f0]; split_ifs <;> dsimp only <;> omega
        have hxy' : 2 + rx.1 < (f0 ty).1 := hxy; omega
      have hrx : rx ∉ S := by
        intro hin
        have hpos_x := hS_in rx hin
        have hfy : f0 ty = ⟨d + ty.1, by omega⟩ := by simp only [f0]; split_ifs <;> omega
        rw [hfy, htop ty.1 hty2 ty.2] at hwy
        have hwy' : S.card + (k - 1 - ty.1) < (w.symm ⟨2 + rx.1, by omega⟩).1 := hwy
        omega
      have hty_le_d2 : v.symm (f0 ty) ≤ v.symm xd2 := by
        rcases eq_or_lt_of_le hty2 with he | hgt
        · have : ty = ⟨2, by omega⟩ := Fin.ext he.symm; rw [this, hd2_eq]
        · rw [← hd2_eq]; exact le_of_lt (hv_f0 ⟨2, by omega⟩ ty (Fin.lt_def.mpr hgt))
      exact lt_trans (lt_of_le_of_lt hty_le_d2 hv_d2_1) (hv_SC_gt rx hrx)
    · have hrr : rx < ry := by rw [Fin.lt_def] at hxy ⊢; dsimp at hxy; omega
      by_cases hrx : rx ∈ S
      · exfalso
        by_cases hry : ry ∈ S
        · have hwx := hS_in rx hrx; have hwy' := hS_in ry hry
          have hlt : acPermFun hk hn S (w.symm ⟨2 + ry.1, by omega⟩) <
              acPermFun hk hn S (w.symm ⟨2 + rx.1, by omega⟩) := by
            unfold acPermFun; dsimp only; rw [dif_pos hwy', dif_pos hwx, Fin.lt_def]
            have hm := Fin.lt_def.mp (Subtype.mk_lt_mk.mp
              ((S.orderIsoOfFin rfl).strictMono
                (show ⟨_, hwy'⟩ < ⟨_, hwx⟩ from Fin.lt_def.mpr hwy)))
            exact Nat.add_lt_add_left hm 2
          change w (w.symm _) < w (w.symm _) at hlt
          simp only [w.apply_symm_apply] at hlt
          exact not_lt_of_gt hxy hlt
        · have h1' := hS_in' rx hrx; have h2' := hS_out' ry hry
          have hwy' : (w.symm ⟨2 + ry.1, by omega⟩).1 < (w.symm ⟨2 + rx.1, by omega⟩).1 := hwy
          omega
      · have hry : ry ∈ S := by
          by_contra hnry
          have hcC : (Sᶜ : Finset (Fin d)).card = d - S.card := by
            rw [card_compl, Fintype.card_fin]
          have hwx : S.card + k ≤ (w.symm ⟨2 + rx.1, by omega⟩).1 := hS_out rx hrx
          have hwy' : S.card + k ≤ (w.symm ⟨2 + ry.1, by omega⟩).1 := hS_out ry hnry
          have hlt : acPermFun hk hn S (w.symm ⟨2 + ry.1, by omega⟩) <
              acPermFun hk hn S (w.symm ⟨2 + rx.1, by omega⟩) := by
            have h1a : ¬(w.symm ⟨2 + ry.1, by omega⟩).1 < S.card := by omega
            have h1b : ¬(w.symm ⟨2 + ry.1, by omega⟩).1 < S.card + (k - 2) := by omega
            have h1c : ¬(w.symm ⟨2 + ry.1, by omega⟩).1 = S.card + (k - 2) := by omega
            have h1d : ¬(w.symm ⟨2 + ry.1, by omega⟩).1 = S.card + (k - 1) := by omega
            have h2a : ¬(w.symm ⟨2 + rx.1, by omega⟩).1 < S.card := by omega
            have h2b : ¬(w.symm ⟨2 + rx.1, by omega⟩).1 < S.card + (k - 2) := by omega
            have h2c : ¬(w.symm ⟨2 + rx.1, by omega⟩).1 = S.card + (k - 2) := by omega
            have h2d : ¬(w.symm ⟨2 + rx.1, by omega⟩).1 = S.card + (k - 1) := by omega
            unfold acPermFun; dsimp only
            rw [dif_neg h1a, dif_neg h1b, dif_neg h1c, dif_neg h1d,
              dif_neg h2a, dif_neg h2b, dif_neg h2c, dif_neg h2d, Fin.lt_def]
            have : (w.symm ⟨2 + ry.1, by omega⟩).1 < (w.symm ⟨2 + rx.1, by omega⟩).1 := hwy
            let jy : Fin (d - S.card) :=
              ⟨(w.symm ⟨2 + ry.1, by omega⟩).1 - (S.card + k), by omega⟩
            let jx : Fin (d - S.card) :=
              ⟨(w.symm ⟨2 + rx.1, by omega⟩).1 - (S.card + k), by omega⟩
            have hjlt : jy < jx := Fin.lt_def.mpr (Nat.sub_lt_sub_right hwy' this)
            have hm := Fin.lt_def.mp (Subtype.mk_lt_mk.mp
              (((Sᶜ : Finset (Fin d)).orderIsoOfFin hcC).strictMono hjlt))
            exact Nat.add_lt_add_left hm 2
          change w (w.symm _) < w (w.symm _) at hlt
          simp only [w.apply_symm_apply] at hlt
          exact not_lt_of_gt hxy hlt
        exact lt_trans (lt_trans (hv_S_lt ry hry) hv_d2_1) (hv_SC_gt rx hrx)
  have hinj_A : Function.Injective (antichainPerm hk hn) := by
    intro S1 S2 heq
    ext r
    obtain ⟨h01, _, _, hin1, hout1⟩ := hsymm_props S1
    obtain ⟨h02, _, _, hin2, hout2⟩ := hsymm_props S2
    have hiff1 : r ∈ S1 ↔
        ((antichainPerm hk hn S1).symm ⟨2 + r.1, by omega⟩).1 <
          ((antichainPerm hk hn S1).symm ⟨0, by omega⟩).1 :=
      ⟨fun h => by rw [h01]; have := hin1 r h; dsimp; omega,
       fun h => by by_contra hn'; rw [h01] at h; have := hout1 r hn'; dsimp at h; omega⟩
    have hiff2 : r ∈ S2 ↔
        ((antichainPerm hk hn S2).symm ⟨2 + r.1, by omega⟩).1 <
          ((antichainPerm hk hn S2).symm ⟨0, by omega⟩).1 :=
      ⟨fun h => by rw [h02]; have := hin2 r h; dsimp; omega,
       fun h => by by_contra hn'; rw [h02] at h; have := hout2 r hn'; dsimp at h; omega⟩
    rw [hiff1, hiff2, heq]
  have hirr_A : ∀ S : Finset (Fin d), InvKSwapIrreducible k (antichainPerm hk hn S) := by
    intro S a b hab hba heq
    set w := antichainPerm hk hn S
    set v := (Equiv.swap a b).trans w
    have hsub : inv2Set v ⊆ inv2Set w := by
      rintro ⟨x, y⟩ ⟨hxy, hvy⟩
      refine ⟨hxy, ?_⟩
      have hvs : ∀ z, v.symm z = Equiv.swap a b (w.symm z) := fun z => by
        simp [v, Equiv.trans_apply, Equiv.symm_swap]
      rw [hvs, hvs] at hvy
      by_cases hxa : w.symm x = a <;> by_cases hxb : w.symm x = b <;>
        by_cases hya : w.symm y = a <;> by_cases hyb : w.symm y = b
      · exfalso; have := congrArg Fin.val (hxa.symm.trans hxb); omega
      · exfalso; have := congrArg Fin.val (hxa.symm.trans hxb); omega
      · exfalso; have := congrArg Fin.val (hxa.symm.trans hxb); omega
      · exfalso; have := congrArg Fin.val (hxa.symm.trans hxb); omega
      · exfalso; have := congrArg Fin.val (hya.symm.trans hyb); omega
      · exfalso; exact ne_of_lt hxy (w.symm.injective (hxa.trans hya.symm))
      · exfalso
        have hx : x = w a := by rw [← hxa, w.apply_symm_apply]
        have hy : y = w b := by rw [← hyb, w.apply_symm_apply]
        exact not_lt_of_gt hba (hx ▸ hy ▸ hxy)
      · rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb] at hvy
        have hny : (w.symm y).1 ≠ a.1 := fun e => hya (Fin.ext e)
        have hvy' : (w.symm y).1 < b.1 := hvy
        exact show (w.symm y).1 < (w.symm x).1 by rw [hxa]; omega
      · exfalso; have := congrArg Fin.val (hya.symm.trans hyb); omega
      · exact show (w.symm y).1 < (w.symm x).1 by rw [hxb, hya]; omega
      · exfalso; exact ne_of_lt hxy (w.symm.injective (hxb.trans hyb.symm))
      · rw [hxb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb] at hvy
        have hvy' : (w.symm y).1 < a.1 := hvy
        exact show (w.symm y).1 < (w.symm x).1 by rw [hxb]; omega
      · exfalso; have := congrArg Fin.val (hya.symm.trans hyb); omega
      · rw [hya, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb] at hvy
        have hvy' : b.1 < (w.symm x).1 := hvy
        exact show (w.symm y).1 < (w.symm x).1 by rw [hya]; omega
      · rw [hyb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb] at hvy
        have hnx : (w.symm x).1 ≠ b.1 := fun e => hxb (Fin.ext e)
        have hvy' : a.1 < (w.symm x).1 := hvy
        exact show (w.symm y).1 < (w.symm x).1 by rw [hyb]; omega
      · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hya hyb] at hvy
    have hvw := hmin S v (heq.trans (hinvK S)) hsub
    have := congrArg (fun u => u a) hvw
    simp only [v, Equiv.trans_apply, Equiv.swap_apply_left] at this
    exact ne_of_lt hba this
  refine ⟨I, A, Set.ncard_singleton f0, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hinj_A, Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]
  · rintro _ ⟨S, rfl⟩; exact ⟨hinvK S, hirr_A S⟩
  · rintro _ ⟨S, rfl⟩ v hv hsub; exact hmin S v hv hsub

end

/-- Sharp `k = 3` versus `k >= 4` threshold dichotomy for higher `k`-inversion sets (A399980):
general adjacent-descent invariance criterion, boundary evaluations (`k in {1, 2, 3, n}`),
unique swap-irreducible fiber representatives for `k in {2, 3}` and `n <= k`, and exponential
antichains of `2 ^ (n - k)` strict weak-Bruhat minimal swap-irreducible elements inside a single
singleton `k`-inversion fiber for every `k >= 4` and `n >= k + 1`. -/
theorem higher_k_inversion_threshold_dichotomy :
    (∀ {n k : ℕ}, 2 ≤ k → ∀ (w : Equiv.Perm (Fin n)) (a b : Fin n),
      b.1 = a.1 + 1 → w b < w a →
        (invKSet k ((Equiv.swap a b).trans w) = invKSet k w ↔
          prefixDecGtLen w a + suffixDecLtLen w b + 3 ≤ k)) ∧
    (∀ n : ℕ, 1 ≤ n → a399980 n 1 = 1) ∧
    (∀ n : ℕ, a399980 n 2 = n.factorial) ∧
    (∀ n : ℕ, a399980 n 3 = a399986 n) ∧
    (∀ n : ℕ, 2 ≤ n → a399980 n n = 2) ∧
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      ∃! u : Equiv.Perm (Fin n), invKSet 2 u = invKSet 2 w ∧ InvKSwapIrreducible 2 u) ∧
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      ∃! u : Equiv.Perm (Fin n), invKSet 3 u = invKSet 3 w ∧ InvKSwapIrreducible 3 u) ∧
    (∀ {n k : ℕ}, 2 ≤ k → n ≤ k → ∀ w : Equiv.Perm (Fin n),
      ∃! u : Equiv.Perm (Fin n), invKSet k u = invKSet k w ∧ InvKSwapIrreducible k u) ∧
    (∀ {n k : ℕ}, 4 ≤ k → k + 1 ≤ n →
      ∃ (I : Set (Fin k → Fin n)) (A : Set (Equiv.Perm (Fin n))),
        I.ncard = 1 ∧
        A.ncard = 2 ^ (n - k) ∧
        (∀ u ∈ A, invKSet k u = I ∧ InvKSwapIrreducible k u) ∧
        (∀ u ∈ A, ∀ v : Equiv.Perm (Fin n),
          invKSet k v = I → inv2Set v ⊆ inv2Set u → v = u)) :=
  ⟨fun hk w a b hab hw => invKSet_adj_swap_iff hk w a b hab hw,
   a399980_boundary.1, a399980_boundary.2.1, a399980_boundary.2.2.1, a399980_boundary.2.2.2,
   low_k_unique_irreducible.1, low_k_unique_irreducible.2.1,
   fun hk hnk w => low_k_unique_irreducible.2.2 hk hnk w,
   fun hk hn => high_k_exponential_minima hk hn⟩

open Finset Filter

section

private lemma bonferroni_pointwise (c : ℕ) :
    ((1 : ℝ) - (c : ℝ) + (c.choose 2 : ℝ) - (c.choose 3 : ℝ) ≤ if c = 0 then 1 else 0) ∧
    ((if c = 0 then (1 : ℝ) else 0) ≤ 1 - (c : ℝ) + (c.choose 2 : ℝ)) := by
  have hc2 : (c.choose 2 : ℝ) = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    rcases c with _ | m
    · simp
    · have hd : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      rw [Nat.add_sub_cancel, Nat.cast_div hd (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast; ring
  have hc3 : (c.choose 3 : ℝ) = (c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2) / 6 := by
    have h6 : 6 * c.choose 3 = c * (c - 1) * (c - 2) := by
      simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, mul_assoc,
        mul_left_comm, mul_comm] using (Nat.descFactorial_eq_factorial_mul_choose c 3).symm
    have h6r : (6 : ℝ) * (c.choose 3 : ℝ) = (c : ℝ) * ((c : ℝ) - 1) * ((c : ℝ) - 2) := by
      rcases c with _ | _ | m
      · simp
      · simp [Nat.choose]
      · have h6' : (m + 2) * (m + 1) * m = 6 * (m + 2).choose 3 := h6.symm
        have hr : (((m + 2) * (m + 1) * m : ℕ) : ℝ) = ((6 * (m + 2).choose 3 : ℕ) : ℝ) :=
          congrArg Nat.cast h6'
        push_cast at hr ⊢; linarith
    linarith
  rcases c with _ | _ | _ | m
  · simp
  · simp
  · norm_num [Nat.choose]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, hc2, hc3]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
    push_cast
    constructor <;> nlinarith

private noncomputable def event60 (n i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun w : Equiv.Perm (Fin n) => i ∈ occSet60Dual w)
    (fun _ => Classical.propDecidable _) univ

@[simp] private lemma mem_event60 {n i : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ event60 n i ↔ i ∈ occSet60Dual w := by
  simp [event60]

private lemma bonferroni_occ60 (n : ℕ) :
    let E (i : ℕ) : Finset (Equiv.Perm (Fin n)) := event60 n i
    let S1 : ℝ := ∑ i ∈ range (n - 1), ((E i).card : ℝ)
    let S2 : ℝ := ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1), ((E i ∩ E j).card : ℝ)
    let S3 : ℝ := ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1),
      ∑ k ∈ Ico (j + 1) (n - 1), ((E i ∩ E j ∩ E k).card : ℝ)
    (n.factorial : ℝ) - S1 + S2 - S3 ≤ (a399986 n : ℝ) ∧
    (a399986 n : ℝ) ≤ (n.factorial : ℝ) - S1 + S2 := by
  intro E S1 S2 S3
  let cnt (w : Equiv.Perm (Fin n)) : Finset ℕ := (range (n - 1)).filter fun i => w ∈ E i
  have ha : (a399986 n : ℝ) =
      ∑ w : Equiv.Perm (Fin n), if (cnt w).card = 0 then (1 : ℝ) else 0 := by
    have hnf : a399986 n = {w : Equiv.Perm (Fin n) | occSet60Dual w = ∅}.ncard := by
      unfold a399986
      let f : {w : Equiv.Perm (Fin n) | occSet60Dual w = ∅} →
          Set.range (@inv3Set n) := fun x => ⟨inv3Set x.1, x.1, rfl⟩
      have hbij : Function.Bijective f :=
        ⟨fun x y h => Subtype.ext (by
          have heq : inv3Set x.1 = inv3Set y.1 := congrArg Subtype.val h
          obtain ⟨u, _, hu⟩ := (inv3_fiber_minimum_and_semilattice n).2.2.1 y.1
          exact (hu x.1 ⟨x.2, heq⟩).trans (hu y.1 ⟨y.2, rfl⟩).symm),
         fun ⟨_, w, rfl⟩ => by
          obtain ⟨u, ⟨hu2, hu1⟩, _⟩ := (inv3_fiber_minimum_and_semilattice n).2.2.1 w
          exact ⟨⟨u, hu2⟩, Subtype.ext hu1⟩⟩
      symm
      exact Set.ncard_congr (fun x hx => (f ⟨x, hx⟩).1) (fun x hx => (f ⟨x, hx⟩).2)
        (fun _ _ _ _ h => congrArg Subtype.val (hbij.1 (Subtype.ext h)))
        (fun y hy => let ⟨q, hq⟩ := hbij.2 ⟨y, hy⟩; ⟨q.1, q.2, congrArg Subtype.val hq⟩)
    have hiff : ∀ w : Equiv.Perm (Fin n), (cnt w).card = 0 ↔ occSet60Dual w = ∅ := by
      intro w
      rw [card_eq_zero, eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
      refine ⟨fun h i hi => h i (mem_filter.mpr
          ⟨mem_range.mpr (by have := hi.1; omega), mem_event60.mpr hi⟩),
        fun h i hi => h i (mem_event60.mp (mem_filter.mp hi).2)⟩
    rw [hnf, sum_boole]
    congr 1
    classical
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [hiff]
  have hS0 : ∑ _w : Equiv.Perm (Fin n), (1 : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  have hS1 : ∑ w : Equiv.Perm (Fin n), ((cnt w).card : ℝ) = S1 := by
    have : ∀ w : Equiv.Perm (Fin n), ((cnt w).card : ℝ) =
        ∑ i ∈ range (n - 1), if w ∈ E i then (1 : ℝ) else 0 := fun w => by
      simp [cnt, sum_boole]
    simp only [this]; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp
  have hS2 : ∑ w : Equiv.Perm (Fin n), (((cnt w).card.choose 2 : ℕ) : ℝ) = S2 := by
    have hcw : ∀ w : Equiv.Perm (Fin n), ((cnt w).card.choose 2 : ℝ) =
        ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1),
          if w ∈ E i ∩ E j then (1 : ℝ) else 0 := by
      intro w
      rw [← card_powersetCard 2 (cnt w)]
      let pairs := ((range (n - 1)).biUnion fun i =>
        (Ico (i + 1) (n - 1)).image fun j => (i, j)).filter fun p => w ∈ E p.1 ∩ E p.2
      have hcb : (powersetCard 2 (cnt w)).card = pairs.card := by
        symm
        refine card_bij (fun p _ => {p.1, p.2})
          (fun p hp => by
            obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
            rcases mem_biUnion.mp hp1 with ⟨i, hi, hij⟩
            rcases mem_image.mp hij with ⟨j, hj, rfl⟩
            obtain ⟨hwi, hwj⟩ := mem_inter.mp hp2
            refine mem_powersetCard.mpr ⟨?_, card_pair (by have := (mem_Ico.mp hj).1; omega)⟩
            intro x hx
            rcases mem_insert.mp hx with rfl | hx
            · exact mem_filter.mpr ⟨hi, hwi⟩
            · rw [mem_singleton.mp hx]
              exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hj).2, hwj⟩)
          (fun p1 hp1 p2 hp2 heq => by
            have hlt1 : p1.1 < p1.2 := by
              rcases mem_biUnion.mp (mem_filter.mp hp1).1 with ⟨i, _, hij⟩
              rcases mem_image.mp hij with ⟨j, hj, rfl⟩
              exact (mem_Ico.mp hj).1
            have hlt2 : p2.1 < p2.2 := by
              rcases mem_biUnion.mp (mem_filter.mp hp2).1 with ⟨i, _, hij⟩
              rcases mem_image.mp hij with ⟨j, hj, rfl⟩
              exact (mem_Ico.mp hj).1
            have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ mem_insert_self _ _
            have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) :=
              heq ▸ mem_insert.mpr (Or.inr (mem_singleton_self _))
            have h3 : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ mem_insert_self _ _
            have h4 : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) :=
              heq.symm ▸ mem_insert.mpr (Or.inr (mem_singleton_self _))
            simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
            exact Prod.ext (by omega) (by omega))
          (fun T hT => by
            obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp hT
            rcases card_eq_two.mp hc2 with ⟨a, b, hab, rfl⟩
            have ha' := mem_filter.mp (hsub (mem_insert_self a {b}))
            have hb' := mem_filter.mp (hsub (mem_insert.mpr (Or.inr (mem_singleton_self b))))
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(a, b), mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, ha'.1,
                mem_image.mpr ⟨b, mem_Ico.mpr ⟨hlt, mem_range.mp hb'.1⟩, rfl⟩⟩,
                mem_inter.mpr ⟨ha'.2, hb'.2⟩⟩, rfl⟩
            · exact ⟨(b, a), mem_filter.mpr ⟨mem_biUnion.mpr ⟨b, hb'.1,
                mem_image.mpr ⟨a, mem_Ico.mpr ⟨hgt, mem_range.mp ha'.1⟩, rfl⟩⟩,
                mem_inter.mpr ⟨hb'.2, ha'.2⟩⟩, pair_comm b a⟩)
      rw [hcb]
      have hsum : (pairs.card : ℝ) =
          ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1),
            if w ∈ E i ∩ E j then (1 : ℝ) else 0 := by
        simp only [pairs, ← sum_boole]
        rw [sum_biUnion]
        · refine sum_congr rfl fun i _ => ?_
          rw [sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
        · intro i1 _ i2 _ hne
          simp only [disjoint_left, mem_image]
          rintro _ ⟨j1, _, rfl⟩ ⟨j2, _, he⟩; exact hne (Prod.mk.inj he).1.symm
      exact hsum
    simp only [hcw]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => by
      have he : ∀ w, (if w ∈ E i ∧ w ∈ E j then (1 : ℝ) else 0) =
        if w ∈ E i ∩ E j then 1 else 0 := fun w => by simp [mem_inter]
      simp [he]
  have hS3 : ∑ w : Equiv.Perm (Fin n), (((cnt w).card.choose 3 : ℕ) : ℝ) = S3 := by
    have hcw : ∀ w : Equiv.Perm (Fin n), ((cnt w).card.choose 3 : ℝ) =
        ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1), ∑ k ∈ Ico (j + 1) (n - 1),
          if w ∈ E i ∩ E j ∩ E k then (1 : ℝ) else 0 := by
      intro w
      rw [← card_powersetCard 3 (cnt w)]
      let all3 := (range (n - 1)).biUnion fun i =>
        (Ico (i + 1) (n - 1)).biUnion fun j =>
          (Ico (j + 1) (n - 1)).image fun k => (i, j, k)
      let trip := all3.filter fun t => w ∈ E t.1 ∩ E t.2.1 ∩ E t.2.2
      have hord : ∀ t ∈ all3, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n - 1 := by
        intro t ht
        rcases mem_biUnion.mp ht with ⟨i, _, h1⟩
        rcases mem_biUnion.mp h1 with ⟨j, hj, h2⟩
        rcases mem_image.mp h2 with ⟨k, hk, rfl⟩
        exact ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hk).1, (mem_Ico.mp hk).2⟩
      have hcb : (powersetCard 3 (cnt w)).card = trip.card := by
        symm
        refine card_bij (fun t _ => {t.1, t.2.1, t.2.2})
          (fun t ht => by
            obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
            obtain ⟨h12, h23, h3n⟩ := hord t ht1
            obtain ⟨hwij, hwk⟩ := mem_inter.mp ht2
            obtain ⟨hwi, hwj⟩ := mem_inter.mp hwij
            refine mem_powersetCard.mpr ⟨?_, ?_⟩
            · intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_range.mpr (by omega), hwi⟩
              · exact mem_filter.mpr ⟨mem_range.mpr (by omega), hwj⟩
              · exact mem_filter.mpr ⟨mem_range.mpr h3n, hwk⟩
            · rw [card_insert_of_notMem (by simp; omega),
                card_pair (by omega)])
          (fun t1 ht1 t2 ht2 heq => by
            obtain ⟨a12, a23, _⟩ := hord t1 (mem_filter.mp ht1).1
            obtain ⟨b12, b23, _⟩ := hord t2 (mem_filter.mp ht2).1
            have hmem : ∀ x, x ∈ ({t1.1, t1.2.1, t1.2.2} : Finset ℕ) ↔
                x ∈ ({t2.1, t2.2.1, t2.2.2} : Finset ℕ) := fun x => by rw [heq]
            simp only [mem_insert, mem_singleton] at hmem
            have := (hmem t1.1).mp (Or.inl rfl)
            have := (hmem t1.2.1).mp (Or.inr (Or.inl rfl))
            have := (hmem t1.2.2).mp (Or.inr (Or.inr rfl))
            have := (hmem t2.1).mpr (Or.inl rfl)
            have := (hmem t2.2.1).mpr (Or.inr (Or.inl rfl))
            have := (hmem t2.2.2).mpr (Or.inr (Or.inr rfl))
            exact Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
          (fun T hT => by
            obtain ⟨hsub, hc3⟩ := mem_powersetCard.mp hT
            have hne1 : T.Nonempty := card_pos.mp (by omega)
            let a := T.min' hne1
            have haT : a ∈ T := min'_mem T hne1
            have hc2 : (T.erase a).card = 2 := by rw [card_erase_of_mem haT]; omega
            have hne2 : (T.erase a).Nonempty := card_pos.mp (by omega)
            let b := (T.erase a).min' hne2
            have hbE : b ∈ T.erase a := min'_mem _ hne2
            have hc1 : ((T.erase a).erase b).card = 1 := by rw [card_erase_of_mem hbE]; omega
            rcases card_eq_one.mp hc1 with ⟨c, hceq⟩
            have hcE : c ∈ (T.erase a).erase b := hceq ▸ mem_singleton_self c
            have hab : a < b := lt_of_le_of_ne (min'_le T b (mem_of_mem_erase hbE))
              (mem_erase.mp hbE).1.symm
            have hbc : b < c := lt_of_le_of_ne (min'_le _ c (mem_of_mem_erase hcE))
              (mem_erase.mp hcE).1.symm
            have hTeq : {a, b, c} = T := by
              ext x; simp only [mem_insert, mem_singleton]
              refine ⟨?_, fun hx => ?_⟩
              · rintro (rfl | rfl | rfl)
                · exact haT
                · exact mem_of_mem_erase hbE
                · exact mem_of_mem_erase (mem_of_mem_erase hcE)
              · by_cases hxa : x = a
                · exact Or.inl hxa
                · by_cases hxb : x = b
                  · exact Or.inr (Or.inl hxb)
                  · have : x ∈ (T.erase a).erase b :=
                      mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
                    rw [hceq, mem_singleton] at this
                    exact Or.inr (Or.inr this)
            have ha' := mem_filter.mp (hsub haT)
            have hb' := mem_filter.mp (hsub (mem_of_mem_erase hbE))
            have hc' := mem_filter.mp (hsub (mem_of_mem_erase (mem_of_mem_erase hcE)))
            refine ⟨(a, b, c), mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, ha'.1,
              mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hab, mem_range.mp hb'.1⟩,
                mem_image.mpr ⟨c, mem_Ico.mpr ⟨hbc, mem_range.mp hc'.1⟩, rfl⟩⟩⟩,
              mem_inter.mpr ⟨mem_inter.mpr ⟨ha'.2, hb'.2⟩, hc'.2⟩⟩, hTeq⟩)
      rw [hcb]
      simp only [trip, all3, ← sum_boole]
      rw [sum_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_biUnion]
        · refine sum_congr rfl fun j _ => ?_
          rw [sum_image fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2]
        · intro j1 _ j2 _ hne
          simp only [disjoint_left, mem_image]
          rintro _ ⟨k1, _, rfl⟩ ⟨k2, _, he⟩; exact hne (Prod.mk.inj (Prod.mk.inj he).2).1.symm
      · intro i1 _ i2 _ hne
        simp only [disjoint_left, mem_biUnion, mem_image]
        rintro _ ⟨j1, _, k1, _, rfl⟩ ⟨j2, _, k2, _, he⟩; exact hne (Prod.mk.inj he).1.symm
    simp only [hcw]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun k _ => by
      have he : ∀ w, (if w ∈ E i ∧ w ∈ E j ∧ w ∈ E k then (1 : ℝ) else 0) =
        if w ∈ E i ∩ E j ∩ E k then 1 else 0 := fun w => by
        by_cases h1 : w ∈ E i <;> by_cases h2 : w ∈ E j <;> by_cases h3 : w ∈ E k <;>
          simp [h1, h2, h3]
      simp [he]
  rw [ha, ← hS0, ← hS1, ← hS2, ← hS3]
  constructor
  · calc ∑ _w : Equiv.Perm (Fin n), (1 : ℝ) - ∑ w, ((cnt w).card : ℝ) +
          ∑ w, ((cnt w).card.choose 2 : ℝ) - ∑ w, ((cnt w).card.choose 3 : ℝ)
        = ∑ w : Equiv.Perm (Fin n),
            ((1 : ℝ) - ((cnt w).card : ℝ) + ((cnt w).card.choose 2 : ℝ) -
              ((cnt w).card.choose 3 : ℝ)) := by
          simp only [sum_sub_distrib, sum_add_distrib]
      _ ≤ ∑ w : Equiv.Perm (Fin n), if (cnt w).card = 0 then (1 : ℝ) else 0 :=
          sum_le_sum fun w _ => (bonferroni_pointwise (cnt w).card).1
  · calc ∑ w : Equiv.Perm (Fin n), (if (cnt w).card = 0 then (1 : ℝ) else 0)
        ≤ ∑ w : Equiv.Perm (Fin n),
            ((1 : ℝ) - ((cnt w).card : ℝ) + ((cnt w).card.choose 2 : ℝ)) :=
          sum_le_sum fun w _ => (bonferroni_pointwise (cnt w).card).2
      _ = ∑ _w : Equiv.Perm (Fin n), (1 : ℝ) - ∑ w, ((cnt w).card : ℝ) +
            ∑ w, ((cnt w).card.choose 2 : ℝ) := by
          simp only [sum_sub_distrib, sum_add_distrib]

private lemma event60_adj_empty (n i : ℕ) :
    (event60 n i) ∩
      (event60 n (i + 1)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨h1, h2⟩ := mem_inter.mp hw
  obtain ⟨hi1, ho1⟩ := mem_event60.mp h1
  obtain ⟨hi2, ho2⟩ := mem_event60.mp h2
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, hi1⟩
  let c : Fin n := ⟨i + 2, hi2⟩
  have hba := (ho1 a b rfl rfl).1
  have hab := (ho2 b c rfl rfl).2.1 a (by rw [Fin.lt_def]; dsimp [a, b]; omega)
  exact lt_irrefl _ (lt_trans hba hab)

private lemma event60_single_card {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n - 1) :
    (event60 n (L - 1)).card =
      (n.choose L - 1) * (L - 1).factorial * (n - L - 1).factorial := by
  classical
  let R := n - L
  have hR1 : 1 ≤ R := by omega
  let A0 : Finset (Fin n) := univ.filter fun x => x.1 < L
  have hA0_card : A0.card = L := by
    refine (card_bij (fun (x : Fin n) _ => x.1)
      (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, by have := mem_range.mp hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)).trans (card_range L)
  let sets := (powersetCard L (univ : Finset (Fin n))).erase A0
  have hsets_card : sets.card = n.choose L - 1 := by
    rw [card_erase_of_mem (mem_powersetCard.mpr ⟨subset_univ _, hA0_card⟩),
      card_powersetCard, card_fin]
  have hmax_gt_min : ∀ (A : Finset (Fin n)), A ∈ sets →
      ∀ (hneA : A.Nonempty) (hneC : (Aᶜ : Finset (Fin n)).Nonempty),
      (Aᶜ : Finset (Fin n)).min' hneC < A.max' hneA := by
    intro A hA hneA hneC
    by_contra hge
    have hle : A.max' hneA ≤ (Aᶜ : Finset (Fin n)).min' hneC := le_of_not_gt hge
    have hA_eq : A = A0 := by
      refine eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        (by rw [hA0_card, (mem_powersetCard.mp (mem_of_mem_erase hA)).2])
      by_contra hxge
      have hsub : Aᶜ ⊆ univ.filter (fun y : Fin n => L ≤ y.1) := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, le_trans (Nat.le_of_not_lt hxge)
          (Fin.le_def.mp (le_trans (le_max' A x hx) (le_trans hle (min'_le Aᶜ y hy))))⟩
      have hsub' : insert x Aᶜ ⊆ univ.filter (fun y : Fin n => L ≤ y.1) :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hxge⟩, hsub⟩
      have hcl := card_le_card hsub'
      rw [card_insert_of_notMem (notMem_compl.mpr hx), card_compl, Fintype.card_fin,
        (mem_powersetCard.mp (mem_of_mem_erase hA)).2] at hcl
      have hcr : (univ.filter fun y : Fin n => L ≤ y.1).card = n - L := by
        have : univ.filter (fun y : Fin n => L ≤ y.1) = A0ᶜ := by
          ext y; simp [A0]
        rw [this, card_compl, Fintype.card_fin, hA0_card]
      omega
    exact (mem_erase.mp hA).1 hA_eq
  let dom := sets ×ˢ ((univ : Finset (Equiv.Perm (Fin (L - 1)))) ×ˢ
    (univ : Finset (Equiv.Perm (Fin (R - 1)))))
  have hdom_card : dom.card = (n.choose L - 1) * (L - 1).factorial * (n - L - 1).factorial := by
    simp only [dom, card_product, hsets_card, card_univ, Fintype.card_perm, Fintype.card_fin, R]
    ring
  rw [← hdom_card]
  let fA (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin L)).image fun k : Fin L => w ⟨k.1, by omega⟩
  have hfAc (w : Equiv.Perm (Fin n)) : (fA w).card = L := by
    dsimp only [fA]
    have hinj : Function.Injective (fun k : Fin L => w ⟨k.1, by omega⟩) := fun a b h =>
      Fin.ext (show (⟨a.1, by omega⟩ : Fin n).1 = (⟨b.1, by omega⟩ : Fin n).1 from
        congrArg Fin.val (w.injective h))
    rw [card_image_of_injective univ hinj, card_fin]
  refine card_bij (s := event60 n (L - 1))
    (t := sets ×ˢ (univ ×ˢ univ))
    (fun (w : Equiv.Perm (Fin n)) _ =>
      let A : Finset (Fin n) := fA w
      have hAc : A.card = L := hfAc w
      have hCc : (Aᶜ : Finset (Fin n)).card = R := by
        rw [card_compl, Fintype.card_fin, hAc]
      have hA_er : (A.erase (w ⟨L - 1, by omega⟩)).card = L - 1 := by
        rw [card_erase_of_mem (mem_image.mpr ⟨(⟨L - 1, by omega⟩ : Fin L), mem_univ _, rfl⟩), hAc]
      have hC_er : ((Aᶜ : Finset (Fin n)).erase (w ⟨L, by omega⟩)).card = R - 1 := by
        have hmemC : w ⟨L, by omega⟩ ∈ Aᶜ := mem_compl.mpr fun hm => by
          rcases mem_image.mp hm with ⟨k, _, hk⟩
          have := congrArg Fin.val (w.injective hk); dsimp at this; omega
        rw [card_erase_of_mem hmemC, hCc]
      let eL := (A.erase (w ⟨L - 1, by omega⟩)).orderIsoOfFin hA_er
      let eR := ((Aᶜ : Finset (Fin n)).erase (w ⟨L, by omega⟩)).orderIsoOfFin hC_er
      let fL : Fin (L - 1) → Fin (L - 1) := fun k =>
        eL.symm ⟨w ⟨k.1, by omega⟩, mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val (w.injective h); dsimp at this; omega,
           mem_image.mpr ⟨⟨k.1, by omega⟩, mem_univ _, rfl⟩⟩⟩
      have hfL : Function.Injective fL := fun a b h => by
        have := congrArg (fun z => z.1) (eL.symm.injective h)
        exact Fin.ext (by simpa using congrArg Fin.val (w.injective this))
      let fR : Fin (R - 1) → Fin (R - 1) := fun k =>
        eR.symm ⟨w ⟨L + 1 + k.1, by omega⟩, mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val (w.injective h); dsimp at this; omega,
           mem_compl.mpr fun hm => by
             rcases mem_image.mp hm with ⟨q, _, hq⟩
             have := congrArg Fin.val (w.injective hq); dsimp at this; omega⟩⟩
      have hfR : Function.Injective fR := fun a b h => by
        have := congrArg (fun z => z.1) (eR.symm.injective h)
        have hv := congrArg Fin.val (w.injective this); dsimp at hv
        exact Fin.ext (by omega)
      (A, (Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL),
           Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR))))
    (fun w hw => by
      obtain ⟨_, hocc⟩ := mem_event60.mp hw
      obtain ⟨hba, _, _⟩ := hocc ⟨L - 1, by omega⟩ ⟨L, by omega⟩ rfl (by dsimp; omega)
      refine mem_product.mpr ⟨mem_erase.mpr ⟨fun heq => ?_, mem_powersetCard.mpr
        ⟨subset_univ _, by
          rw [card_image_of_injective _ fun a b h =>
            Fin.ext (by simpa using congrArg Fin.val (w.injective h)), card_fin]⟩⟩,
        mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
      have h1 : (w ⟨L - 1, by omega⟩).1 < L := by
        have : w ⟨L - 1, by omega⟩ ∈ A0 :=
          heq ▸ mem_image.mpr ⟨⟨L - 1, by omega⟩, mem_univ _, rfl⟩
        exact (mem_filter.mp this).2
      have h2 : ¬(w ⟨L, by omega⟩).1 < L := fun hlt => by
        have hfe : fA w = A0 := heq
        have : w ⟨L, by omega⟩ ∈ fA w := by rw [hfe]; exact mem_filter.mpr ⟨mem_univ _, hlt⟩
        rcases mem_image.mp this with ⟨k, _, hk⟩
        have := congrArg Fin.val (w.injective hk); dsimp at this; omega
      rw [Fin.lt_def] at hba; omega)
    (fun w1 hw1 w2 hw2 heq => by
      have hAeq : ((univ : Finset (Fin L)).image fun k => w1 ⟨k.1, by omega⟩) =
          ((univ : Finset (Fin L)).image fun k => w2 ⟨k.1, by omega⟩) := (Prod.mk.inj heq).1
      have huLeq := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have huReq := (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hmax_eq : ∀ (w : Equiv.Perm (Fin n)),
          w ∈ univ.filter (fun w => L - 1 ∈ occSet60Dual w) →
          ∀ x ∈ ((univ : Finset (Fin L)).image fun k => w ⟨k.1, by omega⟩),
            x ≤ w ⟨L - 1, by omega⟩ := by
        intro w hw x hx
        obtain ⟨_, hocc⟩ := mem_event60.mp hw
        obtain ⟨_, hl, _⟩ := hocc ⟨L - 1, by omega⟩ ⟨L, by omega⟩ rfl (by dsimp; omega)
        rcases mem_image.mp hx with ⟨k, _, rfl⟩
        rcases eq_or_lt_of_le (show k.1 ≤ L - 1 by omega) with hk | hk
        · have : (⟨k.1, by omega⟩ : Fin n) = ⟨L - 1, by omega⟩ := Fin.ext hk
          rw [this]
        · exact le_of_lt (hl _ (Fin.lt_def.mpr hk))
      have hwL1 : w1 ⟨L - 1, by omega⟩ = w2 ⟨L - 1, by omega⟩ :=
        le_antisymm
          (hmax_eq w2 hw2 _ (hAeq ▸ mem_image.mpr ⟨(⟨L - 1, by omega⟩ : Fin L), mem_univ _, rfl⟩))
          (hmax_eq w1 hw1 _ (hAeq.symm ▸ mem_image.mpr ⟨(⟨L - 1, by omega⟩ : Fin L),
            mem_univ _, rfl⟩))
      have hmin_eq : ∀ (w : Equiv.Perm (Fin n)),
          w ∈ univ.filter (fun w => L - 1 ∈ occSet60Dual w) →
          ∀ x ∈ ((univ : Finset (Fin L)).image fun k => w ⟨k.1, by omega⟩)ᶜ,
            w ⟨L, by omega⟩ ≤ x := by
        intro w hw x hx
        obtain ⟨_, hocc⟩ := mem_event60.mp hw
        obtain ⟨_, _, hr⟩ := hocc ⟨L - 1, by omega⟩ ⟨L, by omega⟩ rfl (by dsimp; omega)
        have hge : L ≤ (w.symm x).1 := by
          by_contra hlt
          exact mem_compl.mp hx (mem_image.mpr ⟨(⟨(w.symm x).1, by omega⟩ : Fin L), mem_univ _,
            by simp⟩)
        rcases eq_or_lt_of_le hge with hk | hk
        · have : w ⟨L, by omega⟩ = w (w.symm x) := congrArg w (Fin.ext hk)
          rw [this, w.apply_symm_apply]
        · simpa using le_of_lt (hr (w.symm x) (Fin.lt_def.mpr hk))
      have hwL : w1 ⟨L, by omega⟩ = w2 ⟨L, by omega⟩ := by
        have hm1 : w1 ⟨L, by omega⟩ ∈
            ((univ : Finset (Fin L)).image fun k => w1 ⟨k.1, by omega⟩)ᶜ :=
          mem_compl.mpr fun hm => by
            rcases mem_image.mp hm with ⟨k, _, hk⟩
            have := congrArg Fin.val (w1.injective hk); dsimp at this; omega
        have hm2 : w2 ⟨L, by omega⟩ ∈
            ((univ : Finset (Fin L)).image fun k => w2 ⟨k.1, by omega⟩)ᶜ :=
          mem_compl.mpr fun hm => by
            rcases mem_image.mp hm with ⟨k, _, hk⟩
            have := congrArg Fin.val (w2.injective hk); dsimp at this; omega
        exact le_antisymm (hmin_eq w1 hw1 _ (hAeq.symm ▸ hm2)) (hmin_eq w2 hw2 _ (hAeq ▸ hm1))
      have heL_eq : ∀ {S1 S2 : Finset (Fin n)} (hS : S1 = S2) {m : ℕ}
          (hc1 : S1.card = m) (hc2 : S2.card = m) {x1 : S1} {x2 : S2},
          (S1.orderIsoOfFin hc1).symm x1 = (S2.orderIsoOfFin hc2).symm x2 → x1.1 = x2.1 := by
        rintro S1 _ rfl m hc1 hc2 x1 x2 h
        exact congrArg Subtype.val ((S1.orderIsoOfFin hc1).symm.injective h)
      ext k
      by_cases hk1 : k.1 < L - 1
      · have ht := congrArg (fun u => u ⟨k.1, hk1⟩) huLeq
        simp only [Equiv.ofBijective_apply] at ht
        exact congrArg Fin.val (heL_eq (by dsimp only [fA]; rw [hAeq, hwL1]) _ _ ht)
      · by_cases hk2 : k.1 = L - 1
        · have : k = ⟨L - 1, by omega⟩ := Fin.ext hk2
          rw [this, hwL1]
        · by_cases hk3 : k.1 = L
          · have : k = ⟨L, by omega⟩ := Fin.ext hk3
            rw [this, hwL]
          · have hkr : k.1 - (L + 1) < R - 1 := by omega
            have ht := congrArg (fun u => u ⟨k.1 - (L + 1), hkr⟩) huReq
            simp only [Equiv.ofBijective_apply] at ht
            have hveq := heL_eq (by dsimp only [fA]; rw [hAeq, hwL]) _ _ ht
            have hke : (⟨L + 1 + (k.1 - (L + 1)), by omega⟩ : Fin n) = k :=
              Fin.ext (by dsimp; omega)
            dsimp at hveq; rw [hke] at hveq
            exact congrArg Fin.val hveq)
    (fun t ht => by
      obtain ⟨hA, hu⟩ := mem_product.mp ht
      set A := t.1; set uL := t.2.1; set uR := t.2.2
      have hAc : A.card = L := (mem_powersetCard.mp (mem_of_mem_erase hA)).2
      have hCc : (Aᶜ : Finset (Fin n)).card = R := by rw [card_compl, Fintype.card_fin, hAc]
      have hneA : A.Nonempty := card_pos.mp (by omega)
      have hneC : (Aᶜ : Finset (Fin n)).Nonempty := card_pos.mp (by omega)
      let mx := A.max' hneA
      let mn := (Aᶜ : Finset (Fin n)).min' hneC
      have hlt_mm : mn < mx := hmax_gt_min A hA hneA hneC
      have hAer : (A.erase mx).card = L - 1 := by rw [card_erase_of_mem (max'_mem A hneA), hAc]
      have hCer : ((Aᶜ : Finset (Fin n)).erase mn).card = R - 1 := by
        rw [card_erase_of_mem (min'_mem Aᶜ hneC), hCc]
      let eL := (A.erase mx).orderIsoOfFin hAer
      let eR := ((Aᶜ : Finset (Fin n)).erase mn).orderIsoOfFin hCer
      let fn (k : Fin n) : Fin n :=
        if h1 : k.1 < L - 1 then (eL (uL ⟨k.1, h1⟩)).1
        else if h2 : k.1 = L - 1 then mx
        else if h3 : k.1 = L then mn
        else (eR (uR ⟨k.1 - (L + 1), by have := k.2; omega⟩)).1
      have hA_mem : ∀ k : Fin n, fn k ∈ A ↔ k.1 < L := by
        intro k; dsimp only [fn]
        by_cases h1 : k.1 < L - 1
        · simp only [h1, ↓reduceDIte]
          exact ⟨fun _ => by omega, fun _ => mem_of_mem_erase (eL _).2⟩
        · by_cases h2 : k.1 = L - 1
          · rw [dif_neg h1, dif_pos h2]
            exact ⟨fun _ => by omega, fun _ => max'_mem A hneA⟩
          · by_cases h3 : k.1 = L
            · rw [dif_neg h1, dif_neg h2, dif_pos h3]
              exact ⟨fun h => absurd h (mem_compl.mp (min'_mem Aᶜ hneC)), fun _ => by omega⟩
            · rw [dif_neg h1, dif_neg h2, dif_neg h3]
              exact ⟨fun h => absurd h (mem_compl.mp (mem_of_mem_erase (eR _).2)),
                fun h => by omega⟩
      have hfn_inj : Function.Injective fn := by
        intro k1 k2 heq
        have hiff : k1.1 < L ↔ k2.1 < L := by rw [← hA_mem k1, ← hA_mem k2, heq]
        by_cases hL : k1.1 < L
        · have hL2 : k2.1 < L := hiff.mp hL
          by_cases h1 : k1.1 < L - 1 <;> by_cases h2 : k2.1 < L - 1
          · simp only [fn, h1, h2, ↓reduceDIte] at heq
            have := uL.injective (eL.injective (Subtype.ext heq))
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · have h2' : k2.1 = L - 1 := by omega
            dsimp only [fn] at heq; rw [dif_pos h1, dif_neg h2, dif_pos h2'] at heq
            exact absurd heq (mem_erase.mp (eL _).2).1
          · have h1' : k1.1 = L - 1 := by omega
            dsimp only [fn] at heq; rw [dif_neg h1, dif_pos h1', dif_pos h2] at heq
            exact absurd heq.symm (mem_erase.mp (eL _).2).1
          · exact Fin.ext (by omega)
        · have hL2 : ¬k2.1 < L := mt hiff.mpr hL
          have hn1 : ¬k1.1 < L - 1 := by omega
          have hn1' : ¬k1.1 = L - 1 := by omega
          have hn2 : ¬k2.1 < L - 1 := by omega
          have hn2' : ¬k2.1 = L - 1 := by omega
          by_cases h1 : k1.1 = L <;> by_cases h2 : k2.1 = L
          · exact Fin.ext (h1.trans h2.symm)
          · dsimp only [fn] at heq
            rw [dif_neg hn1, dif_neg hn1', dif_pos h1, dif_neg hn2, dif_neg hn2',
              dif_neg h2] at heq
            exact absurd heq.symm (mem_erase.mp (eR _).2).1
          · dsimp only [fn] at heq
            rw [dif_neg hn1, dif_neg hn1', dif_neg h1, dif_neg hn2, dif_neg hn2',
              dif_pos h2] at heq
            exact absurd heq (mem_erase.mp (eR _).2).1
          · dsimp only [fn] at heq
            rw [dif_neg hn1, dif_neg hn1', dif_neg h1, dif_neg hn2, dif_neg hn2',
              dif_neg h2] at heq
            have := congrArg Fin.val (uR.injective (eR.injective (Subtype.ext heq)))
            dsimp at this; exact Fin.ext (by omega)
      let w : Equiv.Perm (Fin n) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
      have hwL1 : w ⟨L - 1, by omega⟩ = mx := by
        change fn ⟨L - 1, by omega⟩ = mx; simp [fn]
      have hwL : w ⟨L, by omega⟩ = mn := by
        change fn ⟨L, by omega⟩ = mn
        have h1 : ¬L < L - 1 := by omega
        have h2 : ¬L = L - 1 := by omega
        simp [fn, h1, h2]
      have hAimg : ((univ : Finset (Fin L)).image fun k => w ⟨k.1, by omega⟩) = A := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · rcases mem_image.mp hx with ⟨k, _, rfl⟩
          exact (hA_mem ⟨k.1, by omega⟩).mpr k.2
        · rw [hAc, card_image_of_injective _ fun a b h =>
            Fin.ext (by simpa using congrArg Fin.val (w.injective h)), card_fin]
      refine ⟨w, mem_event60.mpr ⟨by omega, fun a b ha hb => ?_⟩, ?_⟩
      · have hae : a = ⟨L - 1, by omega⟩ := Fin.ext ha
        have hbe : b = ⟨L, by omega⟩ := Fin.ext (by rw [hb]; dsimp only; omega)
        have hwa : w a = mx := (congrArg w hae).trans hwL1
        have hwb : w b = mn := (congrArg w hbe).trans hwL
        refine ⟨by rw [hwa, hwb]; exact hlt_mm, fun k hk => ?_, fun k hk => ?_⟩
        · have hkL : k.1 < L - 1 := by rw [hae] at hk; exact hk
          have hwk : w k = (eL (uL ⟨k.1, hkL⟩)).1 := by change fn k = _; simp [fn, hkL]
          rw [hwk, hwa]
          exact lt_of_le_of_ne (le_max' A _ (mem_of_mem_erase (eL _).2))
            (mem_erase.mp (eL _).2).1
        · have hkL : L < k.1 := by rw [hbe] at hk; exact hk
          have hwk : w k = (eR (uR ⟨k.1 - (L + 1), by have := k.2; omega⟩)).1 := by
            change fn k = _
            have n1 : ¬k.1 < L - 1 := by omega
            have n2 : ¬k.1 = L - 1 := by omega
            have n3 : ¬k.1 = L := by omega
            dsimp only [fn]; rw [dif_neg n1, dif_neg n2, dif_neg n3]
          rw [hwk, hwb]
          exact lt_of_le_of_ne (min'_le Aᶜ _ (mem_of_mem_erase (eR _).2))
            (mem_erase.mp (eR _).2).1.symm
      · have heq_iso : ∀ {S1 S2 : Finset (Fin n)} (hS : S1 = S2) {m : ℕ}
            (hc1 : S1.card = m) (hc2 : S2.card = m) (y : Fin m) (x : S1),
            x.1 = (S2.orderIsoOfFin hc2 y).1 → (S1.orderIsoOfFin hc1).symm x = y := by
          rintro S1 _ rfl m hc1 hc2 y x hx
          have hsub : x = S1.orderIsoOfFin hc1 y := Subtype.ext hx
          rw [hsub, OrderIso.symm_apply_apply]
        refine Prod.ext hAimg (Prod.ext (Equiv.ext fun k => ?_) (Equiv.ext fun k => ?_))
        · refine heq_iso (by dsimp only [fA]; rw [hAimg, hwL1])
            (by dsimp only [fA]; rw [hAimg, hwL1]; exact hAer) hAer (uL k) _ ?_
          change fn ⟨k.1, by omega⟩ = _; simp only [fn, k.2, ↓reduceDIte]; rfl
        · refine heq_iso (by dsimp only [fA]; rw [hAimg, hwL])
            (by dsimp only [fA]; rw [hAimg, hwL]; exact hCer) hCer (uR k) _ ?_
          change fn ⟨L + 1 + k.1, by omega⟩ = _
          have n1 : ¬L + 1 + k.1 < L - 1 := by omega
          have n2 : ¬L + 1 + k.1 = L - 1 := by omega
          have n3 : ¬L + 1 + k.1 = L := by omega
          dsimp only [fn]
          simp only [n1, n2, n3, ↓reduceDIte]
          have hke : (⟨L + 1 + k.1 - (L + 1), by omega⟩ : Fin (R - 1)) = k :=
            Fin.ext (by dsimp; omega)
          rw [hke])

private lemma oIso_symm_inj {α : Type*} [LinearOrder α] {S1 S2 : Finset α}
    (hS : S1 = S2) {m : ℕ} (hc1 : S1.card = m) (hc2 : S2.card = m) (x1 : S1) (x2 : S2)
    (h : (S1.orderIsoOfFin hc1).symm x1 = (S2.orderIsoOfFin hc2).symm x2) :
    x1.1 = x2.1 := by
  subst hS
  exact congrArg Subtype.val ((S1.orderIsoOfFin hc1).symm.injective h)

private lemma oIso_symm_eq {α : Type*} [LinearOrder α] {S1 S2 : Finset α}
    (hS : S1 = S2) {m : ℕ} (hc1 : S1.card = m) (hc2 : S2.card = m) (y : Fin m) (x : S1)
    (hx : x.1 = (S2.orderIsoOfFin hc2 y).1) :
    (S1.orderIsoOfFin hc1).symm x = y := by
  subst hS
  have hsub : x = S1.orderIsoOfFin hc1 y := Subtype.ext hx
  rw [hsub, OrderIso.symm_apply_apply]

private noncomputable def extractBlockPerm {n m : ℕ} (w : Equiv.Perm (Fin n)) (off : ℕ)
    (hoff : off + m ≤ n) (S : Finset (Fin n)) (hc : S.card = m)
    (hmem : ∀ k : Fin m, w ⟨off + k.1, by omega⟩ ∈ S) : Equiv.Perm (Fin m) :=
  let e := S.orderIsoOfFin hc
  let f : Fin m → Fin m := fun k => e.symm ⟨w ⟨off + k.1, by omega⟩, hmem k⟩
  have hf : Function.Injective f := fun a b h => by
    have hv := congrArg Fin.val (w.injective (congrArg Subtype.val (e.symm.injective h)))
    dsimp at hv; exact Fin.ext (by omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

private lemma extractBlockPerm_eq {n m : ℕ} {w1 w2 : Equiv.Perm (Fin n)} {off : ℕ}
    (hoff : off + m ≤ n) {S1 S2 : Finset (Fin n)} (hS : S1 = S2)
    (hc1 : S1.card = m) (hc2 : S2.card = m)
    (hm1 : ∀ k : Fin m, w1 ⟨off + k.1, by omega⟩ ∈ S1)
    (hm2 : ∀ k : Fin m, w2 ⟨off + k.1, by omega⟩ ∈ S2)
    (heq : extractBlockPerm w1 off hoff S1 hc1 hm1 = extractBlockPerm w2 off hoff S2 hc2 hm2)
    (k : Fin m) :
    w1 ⟨off + k.1, by omega⟩ = w2 ⟨off + k.1, by omega⟩ :=
  oIso_symm_inj hS hc1 hc2 _ _ (congrArg (fun p => p k) heq)

private lemma card_fin_Ico {n a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun x : Fin n => a ≤ x.1 ∧ x.1 < b).card = b - a := by
  refine (card_bij (fun (x : Fin n) _ => x.1)
    (fun x hx => mem_Ico.mpr (mem_filter.mp hx).2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun k hk => ⟨⟨k, lt_of_lt_of_le (mem_Ico.mp hk).2 hb⟩,
      mem_filter.mpr ⟨mem_univ _, mem_Ico.mp hk⟩, rfl⟩)).trans (Nat.card_Ico a b)

private def tag7Idx (L1 L2 a : ℕ) : ℕ :=
  if a < L1 - 1 then 0 else if a = L1 - 1 then 1 else if a = L1 then 2
  else if a < L2 - 1 then 3 else if a = L2 - 1 then 4 else if a = L2 then 5 else 6

private lemma tag7Idx_eq_cases {L1 L2 a b : ℕ} (h1 : 1 ≤ L1) (h12 : L1 + 2 ≤ L2)
    (h : tag7Idx L1 L2 a = tag7Idx L1 L2 b) :
    (a < L1 - 1 → b < L1 - 1) ∧ (a = L1 - 1 → b = L1 - 1) ∧ (a = L1 → b = L1) ∧
    (L1 < a → a < L2 - 1 → L1 < b ∧ b < L2 - 1) ∧ (a = L2 - 1 → b = L2 - 1) ∧
    (a = L2 → b = L2) ∧ (L2 < a → L2 < b) := by
  have h0 : tag7Idx L1 L2 b = 0 → b < L1 - 1 := by
    by_cases c : b < L1 - 1
    · exact fun _ => c
    · intro e; unfold tag7Idx at e; rw [if_neg c] at e; split_ifs at e
  have h1' : tag7Idx L1 L2 b = 1 → b = L1 - 1 := by
    intro e; unfold tag7Idx at e; split_ifs at e <;> omega
  have h2 : tag7Idx L1 L2 b = 2 → b = L1 := by
    intro e; unfold tag7Idx at e; split_ifs at e <;> omega
  have h3 : tag7Idx L1 L2 b = 3 → L1 < b ∧ b < L2 - 1 := by
    intro e; unfold tag7Idx at e; split_ifs at e <;> omega
  have h4 : tag7Idx L1 L2 b = 4 → b = L2 - 1 := by
    intro e; unfold tag7Idx at e; split_ifs at e <;> omega
  have h5 : tag7Idx L1 L2 b = 5 → b = L2 := by
    intro e; unfold tag7Idx at e; split_ifs at e <;> omega
  have h6 : tag7Idx L1 L2 b = 6 → L2 < b := by
    intro e; unfold tag7Idx at e; split_ifs at e <;> omega
  refine ⟨fun ha => h0 ?_, fun ha => h1' ?_, fun ha => h2 ?_, fun ha1 ha2 => h3 ?_,
    fun ha => h4 ?_, fun ha => h5 ?_, fun ha => h6 ?_⟩ <;>
    (rw [← h]; unfold tag7Idx; split_ifs <;> omega)

private def pFn {n : ℕ} (L1 L2 : ℕ) (gA : Fin (L1 - 1) → Fin n) (y1 x0 : Fin n)
    (gB : Fin (L2 - L1 - 2) → Fin n) (y2 x2 : Fin n) (gC : Fin (n - L2 - 1) → Fin n)
    (k : Fin n) : Fin n :=
  if h1 : k.1 < L1 - 1 then gA ⟨k.1, h1⟩
  else if _ : k.1 = L1 - 1 then y1
  else if _ : k.1 = L1 then x0
  else if _ : k.1 < L2 - 1 then gB ⟨k.1 - (L1 + 1), by omega⟩
  else if _ : k.1 = L2 - 1 then y2
  else if _ : k.1 = L2 then x2
  else gC ⟨k.1 - (L2 + 1), by have := k.2; omega⟩

private lemma pFn_injective {n L1 L2 : ℕ} (hL1 : 1 ≤ L1) (hL12 : L1 + 2 ≤ L2)
    {gA : Fin (L1 - 1) → Fin n} {y1 x0 : Fin n} {gB : Fin (L2 - L1 - 2) → Fin n}
    {y2 x2 : Fin n} {gC : Fin (n - L2 - 1) → Fin n}
    (hgA : Function.Injective gA) (hgB : Function.Injective gB) (hgC : Function.Injective gC)
    (tag : Fin n → ℕ)
    (htag : ∀ k : Fin n, tag (pFn L1 L2 gA y1 x0 gB y2 x2 gC k) = tag7Idx L1 L2 k.1) :
    Function.Injective (pFn L1 L2 gA y1 x0 gB y2 x2 gC) := fun k1 k2 heq => by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := tag7Idx_eq_cases hL1 hL12
    ((htag k1).symm.trans ((congrArg tag heq).trans (htag k2)))
  by_cases c1 : k1.1 < L1 - 1
  · have d1 := s0 c1; dsimp only [pFn] at heq; rw [dif_pos c1, dif_pos d1] at heq
    exact Fin.ext (by simpa using congrArg Fin.val (hgA heq))
  · by_cases c2 : k1.1 = L1 - 1
    · exact Fin.ext (c2.trans (s1 c2).symm)
    · by_cases c3 : k1.1 = L1
      · exact Fin.ext (c3.trans (s2 c3).symm)
      · by_cases c4 : k1.1 < L2 - 1
        · obtain ⟨d4a, d4b⟩ := s3 (by omega) c4; dsimp only [pFn] at heq
          rw [dif_neg c1, dif_neg c2, dif_neg c3, dif_pos c4, dif_neg (by omega),
            dif_neg (by omega), dif_neg (by omega), dif_pos d4b] at heq
          have := congrArg Fin.val (hgB heq); dsimp only at this; exact Fin.ext (by omega)
        · by_cases c5 : k1.1 = L2 - 1
          · exact Fin.ext (c5.trans (s4 c5).symm)
          · by_cases c6 : k1.1 = L2
            · exact Fin.ext (c6.trans (s5 c6).symm)
            · have d7 := s6 (by omega); dsimp only [pFn] at heq
              rw [dif_neg c1, dif_neg c2, dif_neg c3, dif_neg c4, dif_neg c5, dif_neg c6,
                dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at heq
              have := congrArg Fin.val (hgC heq); dsimp only at this; exact Fin.ext (by omega)

private lemma pFn_mk_ev60 {n L1 L2 : ℕ} (hL1 : 1 ≤ L1) (hL12 : L1 + 2 ≤ L2) (hL2 : L2 ≤ n - 1)
    {Afull B C Vhi : Finset (Fin n)} {y1 x0 y2 x2 : Fin n} {gA : Fin (L1 - 1) → Fin n}
    {gB : Fin (L2 - L1 - 2) → Fin n} {gC : Fin (n - L2 - 1) → Fin n}
    (hgA : Function.Injective gA) (hgB : Function.Injective gB) (hgC : Function.Injective gC)
    (hgAm : ∀ j, gA j ∈ Afull.erase y1) (hgBm : ∀ j, gB j ∈ B) (hgCm : ∀ j, gC j ∈ C.erase x2)
    (hy1 : y1 ∈ Afull) (hy1_max : ∀ z ∈ Afull, z ≤ y1) (hy2 : y2 ∈ Vhi \ C)
    (hy2_max : ∀ z ∈ Vhi \ C, z ≤ y2) (hx2 : x2 ∈ C) (hx2_min : ∀ z ∈ C, x2 ≤ z)
    (hCsub : C ⊆ Vhi) (hBsub : B ⊆ (Vhi \ C).erase y2) (hx0_lt_y1 : x0 < y1)
    (hx2_lt_y2 : x2 < y2) (hx0_notV : x0 ∉ Vhi) (hVhi_gt : ∀ z ∈ Vhi, x0 < z)
    (hA_lt_y2 : ∀ z ∈ Afull, z < y2) (hAnot : ∀ z ∈ Afull, z ≠ x0 ∧ z ∉ B ∧ z ≠ y2 ∧ z ∉ C)
    (hBnot : ∀ z ∈ B, z ≠ x0 ∧ z ≠ y2 ∧ z ∉ C) :
    ∃ w : Equiv.Perm (Fin n), (∀ k, w k = pFn L1 L2 gA y1 x0 gB y2 x2 gC k) ∧
      w ∈ event60 n (L1 - 1) ∩ event60 n (L2 - 1) := by
  classical
  let fn : Fin n → Fin n := pFn L1 L2 gA y1 x0 gB y2 x2 gC
  let tag (z : Fin n) : ℕ :=
    if z ∈ Afull.erase y1 then 0 else if z = y1 then 1 else if z = x0 then 2
    else if z ∈ B then 3 else if z = y2 then 4 else if z = x2 then 5 else 6
  have htag_fn : ∀ k : Fin n, tag (fn k) = tag7Idx L1 L2 k.1 := by
    intro k; dsimp only [fn, pFn, tag7Idx]
    by_cases c1 : k.1 < L1 - 1
    · rw [dif_pos c1, if_pos c1]; dsimp only [tag]; exact if_pos (hgAm _)
    · rw [dif_neg c1, if_neg c1]
      by_cases c2 : k.1 = L1 - 1
      · rw [dif_pos c2, if_pos c2]; dsimp only [tag]
        rw [if_neg (notMem_erase y1 Afull), if_pos rfl]
      · rw [dif_neg c2, if_neg c2]
        by_cases c3 : k.1 = L1
        · have hnA : x0 ∉ Afull := fun h => (hAnot x0 h).1 rfl
          rw [dif_pos c3, if_pos c3]; dsimp only [tag]
          rw [if_neg fun h => hnA (mem_of_mem_erase h), if_neg (ne_of_lt hx0_lt_y1), if_pos rfl]
        · rw [dif_neg c3, if_neg c3]
          by_cases c4 : k.1 < L2 - 1
          · have hzB : gB ⟨k.1 - (L1 + 1), by omega⟩ ∈ B := hgBm _
            have hnA : _ ∉ Afull := fun h => (hAnot _ h).2.1 hzB
            rw [dif_pos c4, if_pos c4]; dsimp only [tag]
            rw [if_neg fun h => hnA (mem_of_mem_erase h),
              if_neg fun e => hnA (by rw [e]; exact hy1), if_neg (hBnot _ hzB).1, if_pos hzB]
          · rw [dif_neg c4, if_neg c4]
            by_cases c5 : k.1 = L2 - 1
            · have hnA : y2 ∉ Afull := fun h => (hAnot y2 h).2.2.1 rfl
              rw [dif_pos c5, if_pos c5]; dsimp only [tag]
              rw [if_neg fun h => hnA (mem_of_mem_erase h),
                if_neg fun e => hnA (by rw [e]; exact hy1),
                if_neg fun e => hx0_notV (by rw [← e]; exact (Finset.mem_sdiff.mp hy2).1),
                if_neg fun h => (hBnot y2 h).2.1 rfl, if_pos rfl]
            · rw [dif_neg c5, if_neg c5]; by_cases c6 : k.1 = L2
              · have hnA : x2 ∉ Afull := fun h => (hAnot x2 h).2.2.2 hx2
                rw [dif_pos c6, if_pos c6]; dsimp only [tag]
                rw [if_neg fun h => hnA (mem_of_mem_erase h),
                  if_neg fun e => hnA (by rw [e]; exact hy1),
                  if_neg fun e => hx0_notV (hCsub (by rw [← e]; exact hx2)),
                    if_neg fun h => (hBnot x2 h).2.2 hx2,
                  if_neg (ne_of_lt hx2_lt_y2), if_pos rfl]
              · have hzE : gC ⟨k.1 - (L2 + 1), by have := k.2; omega⟩ ∈ C.erase x2 := hgCm _
                have hzC : _ ∈ C := mem_of_mem_erase hzE
                have hnA : _ ∉ Afull := fun h => (hAnot _ h).2.2.2 hzC
                rw [dif_neg c6, if_neg c6]; dsimp only [tag]
                rw [if_neg fun h => hnA (mem_of_mem_erase h),
                  if_neg fun e => hnA (by rw [e]; exact hy1),
                  if_neg fun e => hx0_notV (hCsub (by rw [← e]; exact hzC)),
                    if_neg fun h => (hBnot _ h).2.2 hzC,
                  if_neg fun e => (Finset.mem_sdiff.mp hy2).2 (by rw [← e]; exact hzC),
                  if_neg (mem_erase.mp hzE).1]
  have hfn_inj : Function.Injective fn := pFn_injective hL1 hL12 hgA hgB hgC tag htag_fn
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
  have hwf : ∀ k, w k = fn k := fun _ => rfl
  have hwy1 : w ⟨L1 - 1, by omega⟩ = y1 := by
    rw [hwf]; dsimp only [fn, pFn]; rw [dif_neg (by omega), dif_pos rfl]
  have hwx0 : w ⟨L1, by omega⟩ = x0 := by
    rw [hwf]; dsimp only [fn, pFn]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  have hwy2 : w ⟨L2 - 1, by omega⟩ = y2 := by
    rw [hwf]; dsimp only [fn, pFn]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_pos rfl]
  have hwx2 : w ⟨L2, by omega⟩ = x2 := by
    rw [hwf]; dsimp only [fn, pFn]; rw [dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  refine ⟨w, hwf, mem_inter.mpr ⟨mem_event60.mpr ⟨by omega, ?_⟩,
    mem_event60.mpr ⟨by omega, ?_⟩⟩⟩
  · have ⟨ha', hb'⟩ : L1 - 1 < n ∧ L1 < n := ⟨by omega, by omega⟩
    rintro a b ha hb
    rw [show a = ⟨L1 - 1, ha'⟩ from Fin.ext ha,
      show b = ⟨L1, hb'⟩ from Fin.ext (by dsimp only; omega), hwy1, hwx0]
    refine ⟨hx0_lt_y1, fun k hk => ?_, fun k hk => ?_⟩
    · have c1 : k.1 < L1 - 1 := Fin.lt_def.mp hk
      rw [hwf]; dsimp only [fn, pFn]
      rw [dif_pos c1]
      exact lt_of_le_of_ne (hy1_max _ (mem_of_mem_erase (hgAm _))) (mem_erase.mp (hgAm _)).1
    · have c : L1 < k.1 := Fin.lt_def.mp hk
      rw [hwf]; dsimp only [fn, pFn]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      split_ifs
      · exact hVhi_gt _ (Finset.mem_sdiff.mp (mem_of_mem_erase (hBsub (hgBm _)))).1
      · exact hVhi_gt _ (Finset.mem_sdiff.mp hy2).1
      · exact hVhi_gt _ (hCsub hx2)
      · exact hVhi_gt _ (hCsub (mem_of_mem_erase (hgCm _)))
  · have ha' : L2 - 1 < n := by omega
    have hb' : L2 < n := by omega
    rintro a b ha hb
    rw [show a = ⟨L2 - 1, ha'⟩ from Fin.ext ha,
      show b = ⟨L2, hb'⟩ from Fin.ext (by dsimp only; omega), hwy2, hwx2]
    refine ⟨hx2_lt_y2, fun k hk => ?_, fun k hk => ?_⟩
    · have c : k.1 < L2 - 1 := Fin.lt_def.mp hk
      rw [hwf]; dsimp only [fn, pFn]; split_ifs
      · exact hA_lt_y2 _ (mem_of_mem_erase (hgAm _))
      · exact hA_lt_y2 y1 hy1
      · exact hVhi_gt y2 (Finset.mem_sdiff.mp hy2).1
      · obtain ⟨hney, hsd⟩ := mem_erase.mp (hBsub (hgBm _))
        exact lt_of_le_of_ne (hy2_max _ hsd) hney
    · have c : L2 < k.1 := Fin.lt_def.mp hk
      rw [hwf]; dsimp only [fn, pFn]
      rw [dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      exact lt_of_le_of_ne (hx2_min _ (mem_of_mem_erase (hgCm _))) (mem_erase.mp (hgCm _)).1.symm

private lemma ev60_pair_fib {n L1 L2 : ℕ}
    (hL1 : 1 ≤ L1) (hL12 : L1 + 2 ≤ L2) (hL2 : L2 ≤ n - 1) :
    ∀ u ∈ Icc 1 L1,
      ((event60 n (L1 - 1) ∩ event60 n (L2 - 1)).filter
        fun w => (w ⟨L1, by omega⟩).1 + 1 = u).card =
        (L1 - 1).factorial * (L2 - L1 - 2).factorial * (n - L2 - 1).factorial *
          (((n - u).choose (n - L2) - 1) * (L2 - u - 1).choose (L2 - L1 - 2)) := by
  classical
  set M := L2 - L1
  set R2 := n - L2
  set E12 := event60 n (L1 - 1) ∩ event60 n (L2 - 1)
  have hocc12 : ∀ w ∈ E12,
      (w ⟨L1, by omega⟩ < w ⟨L1 - 1, by omega⟩ ∧
        (∀ k : Fin n, k.1 < L1 - 1 → w k < w ⟨L1 - 1, by omega⟩) ∧
        (∀ k : Fin n, L1 < k.1 → w ⟨L1, by omega⟩ < w k)) ∧
      (w ⟨L2, by omega⟩ < w ⟨L2 - 1, by omega⟩ ∧
        (∀ k : Fin n, k.1 < L2 - 1 → w k < w ⟨L2 - 1, by omega⟩) ∧
        (∀ k : Fin n, L2 < k.1 → w ⟨L2, by omega⟩ < w k)) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_inter.mp hw
    obtain ⟨_, o1⟩ := (mem_filter.mp h1).2
    obtain ⟨_, o2⟩ := (mem_filter.mp h2).2
    obtain ⟨a1, b1, c1⟩ := o1 ⟨L1 - 1, by omega⟩ ⟨L1, by omega⟩ rfl (by dsimp; omega)
    obtain ⟨a2, b2, c2⟩ := o2 ⟨L2 - 1, by omega⟩ ⟨L2, by omega⟩ rfl (by dsimp; omega)
    exact ⟨⟨a1, fun k hk => b1 k (Fin.lt_def.mpr hk), fun k hk => c1 k (Fin.lt_def.mpr hk)⟩,
      ⟨a2, fun k hk => b2 k (Fin.lt_def.mpr hk), fun k hk => c2 k (Fin.lt_def.mpr hk)⟩⟩
  intro u hu
  obtain ⟨hu1, huL1⟩ := mem_Icc.mp hu
  let x0 : Fin n := ⟨u - 1, by omega⟩
  let Vlo : Finset (Fin n) := univ.filter fun z => z.1 < u - 1
  let Vhi : Finset (Fin n) := univ.filter fun z => u ≤ z.1
  let Ctop : Finset (Fin n) := univ.filter fun z => L2 ≤ z.1
  have hVlo_c : Vlo.card = u - 1 := by
    simpa [Vlo] using card_fin_Ico (n := n) (a := 0) (b := u - 1) (by omega)
  have hVhi_c : Vhi.card = n - u := by
    simpa [Vhi] using card_fin_Ico (n := n) (a := u) (b := n) (le_refl n)
  have hCtop_c : Ctop.card = R2 := by
    simpa [Ctop, R2] using card_fin_Ico (n := n) (a := L2) (b := n) (le_refl n)
  have hCtop_sub : Ctop ⊆ Vhi := fun z hz =>
    mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hz).2; omega⟩
  let Csets := (powersetCard R2 Vhi).erase Ctop
  have hCsets_c : Csets.card = (n - u).choose R2 - 1 := by
    rw [card_erase_of_mem (mem_powersetCard.mpr ⟨hCtop_sub, hCtop_c⟩),
      card_powersetCard, hVhi_c]
  have hrem_c : ∀ C ∈ Csets, (Vhi \ C).card = L2 - u := fun C hC => by
    obtain ⟨hsub, hcc⟩ := mem_powersetCard.mp (mem_of_mem_erase hC)
    rw [card_sdiff_of_subset hsub, hVhi_c, hcc]; omega
  have hrem_ne : ∀ C ∈ Csets, (Vhi \ C).Nonempty := fun C hC =>
    card_pos.mp (by rw [hrem_c C hC]; omega)
  have hC_ne : ∀ C ∈ Csets, C.Nonempty := fun C hC =>
    card_pos.mp (by rw [(mem_powersetCard.mp (mem_of_mem_erase hC)).2]; omega)
  have hC_lt : ∀ (C : Finset (Fin n)) (hC : C ∈ Csets),
      C.min' (hC_ne C hC) < (Vhi \ C).max' (hrem_ne C hC) := by
    intro C hC; by_contra hge
    have hle := le_of_not_gt hge
    have hCeq : C = Ctop := by
      obtain ⟨hsub, hcc⟩ := mem_powersetCard.mp (mem_of_mem_erase hC)
      refine eq_of_subset_of_card_le (fun z hz => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        (by rw [hCtop_c, hcc])
      by_contra hzlt
      have hsub' : insert z (Vhi \ C) ⊆
          univ.filter (fun y : Fin n => u ≤ y.1 ∧ y.1 < L2) := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hsub hz)).2, by omega⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (Finset.mem_sdiff.mp hy).1).2,
            lt_of_le_of_lt (Fin.le_def.mp (le_trans (le_max' _ y hy)
              (le_trans hle (min'_le C z hz)))) (by omega)⟩
      have hcl := card_le_card hsub'
      rw [card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hz), hrem_c C hC,
        card_fin_Ico (by omega)] at hcl; omega
    exact (mem_erase.mp hC).1 hCeq
  let CB := Csets.sigma fun C =>
    if hC : C ∈ Csets then
      powersetCard (M - 2) ((Vhi \ C).erase ((Vhi \ C).max' (hrem_ne C hC)))
    else ∅
  have hCB_c : CB.card = ((n - u).choose R2 - 1) * (L2 - u - 1).choose (M - 2) := by
    rw [card_sigma]
    have hfc : ∀ C ∈ Csets,
        (if hC : C ∈ Csets then
          powersetCard (M - 2) ((Vhi \ C).erase ((Vhi \ C).max' (hrem_ne C hC)))
        else ∅).card = (L2 - u - 1).choose (M - 2) := fun C hC => by
      rw [dif_pos hC, card_powersetCard, card_erase_of_mem (max'_mem _ _), hrem_c C hC]
    rw [sum_congr rfl hfc, sum_const, hCsets_c, smul_eq_mul]
  let P3 := (univ : Finset (Equiv.Perm (Fin (L1 - 1)))) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin (M - 2)))) ×ˢ
     (univ : Finset (Equiv.Perm (Fin (R2 - 1)))))
  let dom := CB ×ˢ P3
  have hdom_c : dom.card =
      (L1 - 1).factorial * (M - 2).factorial * (R2 - 1).factorial *
        (((n - u).choose R2 - 1) * (L2 - u - 1).choose (M - 2)) := by
    simp only [dom, P3, card_product, hCB_c, card_univ, Fintype.card_perm, Fintype.card_fin]
    ring
  rw [← hdom_c]
  let fib := E12.filter fun w => (w ⟨L1, by omega⟩).1 + 1 = u
  let C_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin R2)).image fun k => w ⟨L2 + k.1, by omega⟩
  let B_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin (M - 2))).image fun k => w ⟨L1 + 1 + k.1, by omega⟩
  let A_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin (L1 - 1))).image fun k => w ⟨k.1, by omega⟩
  have hfib_props : ∀ w ∈ fib,
      w ⟨L1, by omega⟩ = x0 ∧ C_of w ∈ Csets ∧
      (∀ hC : C_of w ∈ Csets, w ⟨L2 - 1, by omega⟩ = (Vhi \ C_of w).max' (hrem_ne _ hC)) ∧
      (∀ hC : C_of w ∈ Csets, w ⟨L2, by omega⟩ = (C_of w).min' (hC_ne _ hC)) ∧
      B_of w ⊆ (Vhi \ C_of w).erase (w ⟨L2 - 1, by omega⟩) ∧
      A_of w = (Vlo ∪ (((Vhi \ C_of w).erase (w ⟨L2 - 1, by omega⟩)) \ B_of w)).erase
        (w ⟨L1 - 1, by omega⟩) ∧
      (∀ x ∈ Vlo ∪ (((Vhi \ C_of w).erase (w ⟨L2 - 1, by omega⟩)) \ B_of w),
        x ≤ w ⟨L1 - 1, by omega⟩) := by
    intro w hw
    obtain ⟨hwE, hwu⟩ := mem_filter.mp hw
    obtain ⟨⟨_, hl1, hr1⟩, ⟨ha2, hl2, hr2⟩⟩ := hocc12 w hwE
    have hwx0 : w ⟨L1, by omega⟩ = x0 := Fin.ext (by dsimp [x0]; omega)
    have hCsub : C_of w ⊆ Vhi := by
      intro z hz; rcases mem_image.mp hz with ⟨k, _, rfl⟩
      have hlt := hr1 ⟨L2 + k.1, by omega⟩ (by dsimp; omega)
      rw [hwx0, Fin.lt_def] at hlt
      exact mem_filter.mpr ⟨mem_univ _, by dsimp [x0] at hlt; omega⟩
    have hCc : (C_of w).card = R2 := by
      rw [card_image_of_injective _ fun a b h => by
        have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
        card_fin]
    have hCne_top : C_of w ≠ Ctop := fun heq => by
      have h1 : L2 ≤ (w ⟨L2, by omega⟩).1 := by
        have : w ⟨L2, by omega⟩ ∈ Ctop :=
          heq ▸ mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, by simp⟩
        exact (mem_filter.mp this).2
      have h2 : ¬L2 ≤ (w ⟨L2 - 1, by omega⟩).1 := fun hge => by
        have : w ⟨L2 - 1, by omega⟩ ∈ C_of w :=
          heq.symm ▸ mem_filter.mpr ⟨mem_univ _, hge⟩
        rcases mem_image.mp this with ⟨k, _, hk⟩
        have := congrArg Fin.val (w.injective hk); dsimp at this; omega
      rw [Fin.lt_def] at ha2; omega
    have hCin : C_of w ∈ Csets :=
      mem_erase.mpr ⟨hCne_top, mem_powersetCard.mpr ⟨hCsub, hCc⟩⟩
    have hpos_of_sdiff : ∀ z ∈ Vhi \ C_of w, (w.symm z).1 < L2 := by
      intro z hz; by_contra hge
      exact (Finset.mem_sdiff.mp hz).2 (mem_image.mpr ⟨⟨(w.symm z).1 - L2, by omega⟩, mem_univ _,
        by have he : (⟨L2 + ((w.symm z).1 - L2), by omega⟩ : Fin n) = w.symm z :=
             Fin.ext (by dsimp; omega)
           rw [he, w.apply_symm_apply]⟩)
    have hwL2m_in : w ⟨L2 - 1, by omega⟩ ∈ Vhi \ C_of w := by
      refine Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fun hm => ?_⟩
      · have := hr1 ⟨L2 - 1, by omega⟩ (by dsimp; omega)
        rw [hwx0, Fin.lt_def] at this; dsimp [x0] at this; omega
      · rcases mem_image.mp hm with ⟨k, _, hk⟩
        have := congrArg Fin.val (w.injective hk); dsimp at this; omega
    have hmax2 : ∀ hC, w ⟨L2 - 1, by omega⟩ = (Vhi \ C_of w).max' (hrem_ne _ hC) :=
      fun _ => by
        refine le_antisymm (le_max' _ _ hwL2m_in) (max'_le _ _ _ fun z hz => ?_)
        have hlt := hpos_of_sdiff z hz
        rcases eq_or_lt_of_le (show (w.symm z).1 ≤ L2 - 1 by omega) with he | hl
        · have : w (w.symm z) = w ⟨L2 - 1, by omega⟩ := congrArg w (Fin.ext he)
          rw [w.apply_symm_apply] at this; exact le_of_eq this
        · simpa using le_of_lt (hl2 (w.symm z) hl)
    have hmin2 : ∀ hC, w ⟨L2, by omega⟩ = (C_of w).min' (hC_ne _ hC) := fun _ => by
      have hm0 : w ⟨L2, by omega⟩ ∈ C_of w :=
        mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, by simp⟩
      refine le_antisymm (le_min' _ _ _ fun z hz => ?_) (min'_le _ _ hm0)
      rcases mem_image.mp hz with ⟨k, _, rfl⟩
      rcases Nat.eq_zero_or_pos k.1 with _ | _
      · exact le_of_eq (congrArg w (Fin.ext (by dsimp; omega)))
      · exact le_of_lt (hr2 _ (by dsimp; omega))
    have hBsub : B_of w ⊆ (Vhi \ C_of w).erase (w ⟨L2 - 1, by omega⟩) := by
      intro z hz; rcases mem_image.mp hz with ⟨k, _, rfl⟩
      refine mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val (w.injective h); dsimp at this; omega,
        Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fun hm => ?_⟩⟩
      · have := hr1 ⟨L1 + 1 + k.1, by omega⟩ (by dsimp; omega)
        rw [hwx0, Fin.lt_def] at this; dsimp [x0] at this; omega
      · rcases mem_image.mp hm with ⟨q, _, hq⟩
        have := congrArg Fin.val (w.injective hq); dsimp at this; omega
    let Afull := Vlo ∪ (((Vhi \ C_of w).erase (w ⟨L2 - 1, by omega⟩)) \ B_of w)
    have hAfull_iff : ∀ z : Fin n, z ∈ Afull ↔ (w.symm z).1 < L1 := by
      intro z; constructor
      · intro hz
        rcases mem_union.mp hz with hlo | hhi
        · have hzlt : z < x0 := Fin.lt_def.mpr (mem_filter.mp hlo).2
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with he | hgt
          · have : z = x0 := by
              rw [← hwx0, ← w.apply_symm_apply z]; exact congrArg w (Fin.ext he.symm)
            exact lt_irrefl _ (this ▸ hzlt)
          · have := hr1 (w.symm z) hgt
            rw [hwx0, w.apply_symm_apply] at this
            exact lt_irrefl _ (lt_trans hzlt this)
        · obtain ⟨her, hnB⟩ := Finset.mem_sdiff.mp hhi
          obtain ⟨hne2, hsd⟩ := mem_erase.mp her
          have hlt2 := hpos_of_sdiff z hsd
          have hne_L2m : (w.symm z).1 ≠ L2 - 1 := fun he =>
            hne2 (by exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he)))
          have hne_L1 : (w.symm z).1 ≠ L1 := fun he => by
            have hz_eq : z = x0 := by
              rw [← hwx0, ← w.apply_symm_apply z]; exact congrArg w (Fin.ext he)
            have := (mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
            rw [hz_eq] at this; dsimp [x0] at this; omega
          by_contra hge
          exact hnB (mem_image.mpr ⟨⟨(w.symm z).1 - (L1 + 1), by omega⟩, mem_univ _,
            by have he : (⟨L1 + 1 + ((w.symm z).1 - (L1 + 1)), by omega⟩ : Fin n) =
                 w.symm z := Fin.ext (by dsimp; omega)
               rw [he, w.apply_symm_apply]⟩)
      · intro hlt1
        by_cases hlo : z.1 < u - 1
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hlo⟩))
        · have hne0 : z.1 ≠ u - 1 := fun he => by
            have : w.symm z = ⟨L1, by omega⟩ := by
              rw [← w.symm_apply_apply ⟨L1, by omega⟩, hwx0]
              exact congrArg w.symm (Fin.ext he)
            have := congrArg Fin.val this; dsimp at this; omega
          refine mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun he => ?_,
            Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, fun hm => ?_⟩⟩,
            fun hm => ?_⟩))
          · rw [he, w.symm_apply_apply] at hlt1; dsimp at hlt1; omega
          · rcases mem_image.mp hm with ⟨k, _, hk⟩
            rw [← hk, w.symm_apply_apply] at hlt1; dsimp at hlt1; omega
          · rcases mem_image.mp hm with ⟨k, _, hk⟩
            rw [← hk, w.symm_apply_apply] at hlt1; dsimp at hlt1; omega
    have hAeq : A_of w = Afull.erase (w ⟨L1 - 1, by omega⟩) := by
      ext z; simp only [A_of, mem_image, mem_univ, true_and, mem_erase, hAfull_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩
        exact ⟨fun h => by have := congrArg Fin.val (w.injective h); dsimp at this; omega,
          by rw [w.symm_apply_apply]; dsimp; omega⟩
      · rintro ⟨hne, hlt⟩
        have hne' : (w.symm z).1 ≠ L1 - 1 := fun he =>
          hne (by exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he)))
        exact ⟨⟨(w.symm z).1, by omega⟩, by simp⟩
    have hAmax : ∀ x ∈ Afull, x ≤ w ⟨L1 - 1, by omega⟩ := fun x hx => by
      have hlt := (hAfull_iff x).mp hx
      rcases eq_or_lt_of_le (show (w.symm x).1 ≤ L1 - 1 by omega) with he | hl
      · exact le_of_eq (by rw [← w.apply_symm_apply x]; exact congrArg w (Fin.ext he))
      · simpa using le_of_lt (hl1 (w.symm x) hl)
    exact ⟨hwx0, hCin, hmax2, hmin2, hBsub, hAeq, hAmax⟩
  have hAc_of : ∀ w : Equiv.Perm (Fin n), (A_of w).card = L1 - 1 := fun w => by
    rw [card_image_of_injective _ fun a b h =>
      Fin.ext (by simpa using congrArg Fin.val (w.injective h)), card_fin]
  have hBc_of : ∀ w : Equiv.Perm (Fin n), (B_of w).card = M - 2 := fun w => by
    rw [card_image_of_injective _ fun a b h => by
      have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
      card_fin]
  have hCer_of : ∀ w : Equiv.Perm (Fin n),
      ((C_of w).erase (w ⟨L2, by omega⟩)).card = R2 - 1 := fun w => by
    have hm : w ⟨L2, by omega⟩ ∈ C_of w :=
      mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, by simp⟩
    rw [card_erase_of_mem hm, card_image_of_injective _ fun a b h => by
      have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
      card_fin]
  refine card_bij
    (fun w _ =>
      (⟨C_of w, B_of w⟩,
       (extractBlockPerm w 0 (by omega) (A_of w) (hAc_of w)
          (fun k => mem_image.mpr ⟨k, mem_univ _, by simp⟩),
        (extractBlockPerm w (L1 + 1) (by omega) (B_of w) (hBc_of w)
          (fun k => mem_image.mpr ⟨k, mem_univ _, rfl⟩),
         extractBlockPerm w (L2 + 1) (by omega) ((C_of w).erase (w ⟨L2, by omega⟩))
          (hCer_of w) (fun k => mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val (w.injective h); dsimp at this; omega,
             mem_image.mpr ⟨⟨1 + k.1, by omega⟩, mem_univ _,
               congrArg w (Fin.ext (by dsimp; omega))⟩⟩)))))
    (fun w hw => by
      obtain ⟨_, hCin, hmax2, _, hBsub, _, _⟩ := hfib_props w hw
      refine mem_product.mpr ⟨mem_sigma.mpr ⟨hCin, ?_⟩,
        mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩
      rw [dif_pos hCin]
      exact mem_powersetCard.mpr ⟨hmax2 hCin ▸ hBsub, hBc_of w⟩)
    (fun w1 hw1 w2 hw2 heq => by
      obtain ⟨hx1, hC1, hmx1, hmn1, _, hA1, ham1⟩ := hfib_props w1 hw1
      obtain ⟨hx2, _, hmx2, hmn2, _, hA2, ham2⟩ := hfib_props w2 hw2
      have hsig := (Prod.mk.inj heq).1
      have hCeq : C_of w1 = C_of w2 := congrArg Sigma.fst hsig
      have hBeq : B_of w1 = B_of w2 := eq_of_heq (Sigma.mk.inj hsig).2
      have hp := (Prod.mk.inj heq).2
      have hp1 := (Prod.mk.inj hp).1
      have hpM := (Prod.mk.inj (Prod.mk.inj hp).2).1
      have hp2 := (Prod.mk.inj (Prod.mk.inj hp).2).2
      have hwL2m : w1 ⟨L2 - 1, by omega⟩ = w2 ⟨L2 - 1, by omega⟩ := by
        rw [hmx1 hC1, hmx2 (hCeq ▸ hC1)]; simp [hCeq]
      have hwL2 : w1 ⟨L2, by omega⟩ = w2 ⟨L2, by omega⟩ := by
        rw [hmn1 hC1, hmn2 (hCeq ▸ hC1)]; simp [hCeq]
      have hAf_eq : Vlo ∪ (((Vhi \ C_of w1).erase (w1 ⟨L2 - 1, by omega⟩)) \ B_of w1) =
          Vlo ∪ (((Vhi \ C_of w2).erase (w2 ⟨L2 - 1, by omega⟩)) \ B_of w2) := by
        rw [hCeq, hwL2m, hBeq]
      have hw_in_Af : ∀ w ∈ fib, w ⟨L1 - 1, by omega⟩ ∈
          Vlo ∪ (((Vhi \ C_of w).erase (w ⟨L2 - 1, by omega⟩)) \ B_of w) := fun w hw => by
        obtain ⟨⟨ha1, _, _⟩, _⟩ := hocc12 w (mem_filter.mp hw).1
        have hwx := (hfib_props w hw).1
        rw [hwx] at ha1
        exact mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val (w.injective h); dsimp at this; omega,
           Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
             rw [Fin.lt_def] at ha1; dsimp [x0] at ha1; omega⟩, fun hm => by
             rcases mem_image.mp hm with ⟨k, _, hk⟩
             have := congrArg Fin.val (w.injective hk); dsimp at this; omega⟩⟩,
          fun hm => by
            rcases mem_image.mp hm with ⟨k, _, hk⟩
            have := congrArg Fin.val (w.injective hk); dsimp at this; omega⟩))
      have hwL1m : w1 ⟨L1 - 1, by omega⟩ = w2 ⟨L1 - 1, by omega⟩ :=
        le_antisymm (ham2 _ (hAf_eq ▸ hw_in_Af w1 hw1))
          (ham1 _ (hAf_eq.symm ▸ hw_in_Af w2 hw2))
      have hAeq : A_of w1 = A_of w2 := by rw [hA1, hA2, hAf_eq, hwL1m]
      ext k
      by_cases c1 : k.1 < L1 - 1
      · simpa using congrArg Fin.val
          (extractBlockPerm_eq (by omega) hAeq (hAc_of w1) (hAc_of w2) _ _ hp1 ⟨k.1, c1⟩)
      · by_cases c2 : k.1 = L1 - 1
        · have hke : k = ⟨L1 - 1, by omega⟩ := Fin.ext c2
          rw [hke, hwL1m]
        · by_cases c3 : k.1 = L1
          · have hke : k = ⟨L1, by omega⟩ := Fin.ext c3
            rw [hke, hx1, hx2]
          · by_cases c4 : k.1 < L2 - 1
            · have h := extractBlockPerm_eq (by omega) hBeq (hBc_of w1) (hBc_of w2) _ _ hpM
                ⟨k.1 - (L1 + 1), by omega⟩
              have hke : (⟨L1 + 1 + (k.1 - (L1 + 1)), by omega⟩ : Fin n) = k :=
                Fin.ext (by dsimp; omega)
              rw [hke] at h; exact congrArg Fin.val h
            · by_cases c5 : k.1 = L2 - 1
              · have hke : k = ⟨L2 - 1, by omega⟩ := Fin.ext c5
                rw [hke, hwL2m]
              · by_cases c6 : k.1 = L2
                · have hke : k = ⟨L2, by omega⟩ := Fin.ext c6
                  rw [hke, hwL2]
                · have h := extractBlockPerm_eq (by omega) (by rw [hCeq, hwL2])
                    (hCer_of w1) (hCer_of w2) _ _ hp2 ⟨k.1 - (L2 + 1), by omega⟩
                  have hke : (⟨L2 + 1 + (k.1 - (L2 + 1)), by omega⟩ : Fin n) = k :=
                    Fin.ext (by dsimp; omega)
                  rw [hke] at h; exact congrArg Fin.val h)
    (fun ⟨⟨C, B⟩, p1, pM, p2⟩ hd => by
      obtain ⟨hCB, _⟩ := mem_product.mp hd
      obtain ⟨hCin, hBin⟩ := mem_sigma.mp hCB
      rw [dif_pos hCin] at hBin
      obtain ⟨hCsub, hCc⟩ := mem_powersetCard.mp (mem_of_mem_erase hCin)
      obtain ⟨hBsub, hBc⟩ := mem_powersetCard.mp hBin
      let y2 := (Vhi \ C).max' (hrem_ne C hCin)
      let x2 := C.min' (hC_ne C hCin)
      have hx2_lt_y2 : x2 < y2 := hC_lt C hCin
      let Rhi := ((Vhi \ C).erase y2) \ B
      have hRhi_c : Rhi.card = L1 - u + 1 := by
        rw [card_sdiff_of_subset hBsub, card_erase_of_mem (max'_mem _ _),
          hrem_c C hCin, hBc]; omega
      have hRhi_ne : Rhi.Nonempty := card_pos.mp (by rw [hRhi_c]; omega)
      let Afull := Vlo ∪ Rhi
      have hdisj_AR : Disjoint Vlo Rhi := by
        simp only [disjoint_left]; intro z hlo hhi
        have := (mem_filter.mp hlo).2
        have := (mem_filter.mp (Finset.mem_sdiff.mp
          (mem_of_mem_erase (Finset.mem_sdiff.mp hhi).1)).1).2
        omega
      have hAfull_c : Afull.card = L1 := by
        rw [card_union_of_disjoint hdisj_AR, hVlo_c, hRhi_c]; omega
      have hAfull_ne : Afull.Nonempty := card_pos.mp (by rw [hAfull_c]; omega)
      let y1 := Afull.max' hAfull_ne
      have hx0_lt_y1 : x0 < y1 := by
        obtain ⟨z, hz⟩ := hRhi_ne
        have := (mem_filter.mp (Finset.mem_sdiff.mp
          (mem_of_mem_erase (Finset.mem_sdiff.mp hz).1)).1).2
        exact lt_of_lt_of_le (by rw [Fin.lt_def]; dsimp [x0]; omega)
          (le_max' Afull z (mem_union.mpr (Or.inr hz)))
      have hAer_c : (Afull.erase y1).card = L1 - 1 := by
        rw [card_erase_of_mem (max'_mem _ _), hAfull_c]
      have hCer_c : (C.erase x2).card = R2 - 1 := by
        rw [card_erase_of_mem (min'_mem _ _), hCc]
      let eA := (Afull.erase y1).orderIsoOfFin hAer_c
      let eB := B.orderIsoOfFin hBc
      let eC := (C.erase x2).orderIsoOfFin hCer_c
      have hy1_mem : y1 ∈ Afull := max'_mem Afull hAfull_ne
      have hy2_mem : y2 ∈ Vhi \ C := max'_mem _ _
      have hx2_mem : x2 ∈ C := min'_mem _ _
      have hAfull_not : ∀ z ∈ Afull, z ≠ x0 ∧ z ∉ B ∧ z ≠ y2 ∧ z ∉ C := by
        intro z hz; rcases mem_union.mp hz with hlo | hhi
        · have hl := (mem_filter.mp hlo).2
          have hnV : z ∉ Vhi := fun hv => by have := (mem_filter.mp hv).2; omega
          exact ⟨fun e => by rw [e] at hl; dsimp [x0] at hl; omega,
            fun hb => hnV (Finset.mem_sdiff.mp (mem_of_mem_erase (hBsub hb))).1,
            fun e => hnV (e ▸ (Finset.mem_sdiff.mp hy2_mem).1), fun hc => hnV (hCsub hc)⟩
        · obtain ⟨her, hnB⟩ := Finset.mem_sdiff.mp hhi
          obtain ⟨hney2, hsd⟩ := mem_erase.mp her
          have hge := (mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
          exact ⟨fun e => by rw [e] at hge; dsimp [x0] at hge; omega,
            hnB, hney2, (Finset.mem_sdiff.mp hsd).2⟩
      have hB_not : ∀ z ∈ B, z ≠ x0 ∧ z ≠ y2 ∧ z ∉ C := fun z hz => by
        obtain ⟨hney2, hsd⟩ := mem_erase.mp (hBsub hz)
        have hge := (mem_filter.mp (Finset.mem_sdiff.mp hsd).1).2
        exact ⟨fun e => by rw [e] at hge; dsimp [x0] at hge; omega,
          hney2, (Finset.mem_sdiff.mp hsd).2⟩
      have hx0_notV : x0 ∉ Vhi := fun hv => by
        have := (mem_filter.mp hv).2; dsimp [x0] at this; omega
      have hVhi_gt : ∀ z ∈ Vhi, x0 < z := fun z hz => by
        have := (mem_filter.mp hz).2
        rw [Fin.lt_def]; dsimp [x0]; omega
      have hA_lt_y2 : ∀ z ∈ Afull, z < y2 := fun z hz => by
        rcases mem_union.mp hz with hlo | hhi
        · exact lt_trans (Fin.lt_def.mpr (mem_filter.mp hlo).2)
            (hVhi_gt y2 (Finset.mem_sdiff.mp hy2_mem).1)
        · obtain ⟨hney, hsd⟩ := mem_erase.mp (Finset.mem_sdiff.mp hhi).1
          exact lt_of_le_of_ne (le_max' _ z hsd) hney
      obtain ⟨w, hwf, hwE⟩ := pFn_mk_ev60 hL1 hL12 hL2
        (fun _ _ h => p1.injective (eA.injective (Subtype.ext h)))
        (fun _ _ h => pM.injective (eB.injective (Subtype.ext h)))
        (fun _ _ h => p2.injective (eC.injective (Subtype.ext h)))
        (fun _ => (eA _).2) (fun _ => (eB _).2) (fun _ => (eC _).2)
        hy1_mem (fun z hz => le_max' Afull z hz) hy2_mem (fun z hz => le_max' _ z hz)
        hx2_mem (fun z hz => min'_le C z hz) hCsub hBsub hx0_lt_y1 hx2_lt_y2
        hx0_notV hVhi_gt hA_lt_y2 hAfull_not hB_not
      have hwx0 : w ⟨L1, by omega⟩ = x0 := by
        rw [hwf]; dsimp only [pFn]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
      have hwx2 : w ⟨L2, by omega⟩ = x2 := by
        rw [hwf]; dsimp only [pFn]
        rw [dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
      have hw_in : w ∈ fib := mem_filter.mpr ⟨hwE, by rw [hwx0]; dsimp [x0]; omega⟩
      have hCw : C_of w = C := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · rcases mem_image.mp hz with ⟨k, _, rfl⟩
          rcases Nat.eq_zero_or_pos k.1 with _ | _
          · rw [show (⟨L2 + k.1, by omega⟩ : Fin n) = ⟨L2, by omega⟩ from
              Fin.ext (by dsimp; omega), hwx2]; exact hx2_mem
          · rw [hwf]; dsimp only [pFn]
            rw [dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            exact mem_of_mem_erase (eC _).2
        · rw [hCc, card_image_of_injective _ fun a b h => by
            have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
            card_fin]
      have hBw : B_of w = B := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hBc, hBc_of w])
        rcases mem_image.mp hz with ⟨k, _, rfl⟩
        have hk2 : k.1 < M - 2 := k.2
        rw [hwf]; dsimp only [pFn]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact (eB _).2
      have hAw : A_of w = Afull.erase y1 := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hAer_c, hAc_of w])
        rcases mem_image.mp hz with ⟨k, _, rfl⟩
        rw [hwf]; dsimp only [pFn]
        rw [dif_pos k.2]; exact (eA _).2
      refine ⟨w, hw_in, Prod.ext (Sigma.ext hCw (heq_of_eq hBw))
        (Prod.ext (Equiv.ext fun k => ?_) (Prod.ext (Equiv.ext fun k => ?_)
          (Equiv.ext fun k => ?_)))⟩
      · refine oIso_symm_eq hAw (hAc_of w) hAer_c (p1 k) _ ?_
        change w _ = _; rw [hwf]; dsimp only [pFn]
        rw [dif_pos (by omega)]
        exact congrArg (fun j => (eA (p1 j)).1) (Fin.ext (Nat.zero_add k.1))
      · refine oIso_symm_eq hBw (hBc_of w) hBc (pM k) _ ?_
        have hk2 : k.1 < M - 2 := k.2
        change w _ = _; rw [hwf]; dsimp only [pFn]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun j => (eB (pM j)).1) (Fin.ext (by dsimp; omega))
      · refine oIso_symm_eq (by rw [hCw, hwx2]) (hCer_of w) hCer_c (p2 k) _ ?_
        change w _ = _; rw [hwf]; dsimp only [pFn]
        rw [dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        exact congrArg (fun j => (eC (p2 j)).1)
          (Fin.ext (Nat.add_sub_cancel_left (L2 + 1) k.1)))

private lemma event60_pair_card {n L1 L2 : ℕ}
    (hL1 : 1 ≤ L1) (hL12 : L1 + 2 ≤ L2) (hL2 : L2 ≤ n - 1) :
    ((event60 n (L1 - 1)) ∩
      (event60 n (L2 - 1))).card =
      (L1 - 1).factorial * (L2 - L1 - 2).factorial * (n - L2 - 1).factorial *
        ∑ u ∈ Icc 1 L1, ((n - u).choose (n - L2) - 1) * (L2 - u - 1).choose (L2 - L1 - 2) := by
  classical
  set M := L2 - L1
  set R2 := n - L2
  set E12 := (event60 n (L1 - 1)) ∩
    (event60 n (L2 - 1))
  have hocc12 : ∀ w ∈ E12,
      (w ⟨L1, by omega⟩ < w ⟨L1 - 1, by omega⟩ ∧
        (∀ k : Fin n, k.1 < L1 - 1 → w k < w ⟨L1 - 1, by omega⟩) ∧
        (∀ k : Fin n, L1 < k.1 → w ⟨L1, by omega⟩ < w k)) ∧
      (w ⟨L2, by omega⟩ < w ⟨L2 - 1, by omega⟩ ∧
        (∀ k : Fin n, k.1 < L2 - 1 → w k < w ⟨L2 - 1, by omega⟩) ∧
        (∀ k : Fin n, L2 < k.1 → w ⟨L2, by omega⟩ < w k)) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_inter.mp hw
    obtain ⟨_, o1⟩ := (mem_filter.mp h1).2
    obtain ⟨_, o2⟩ := (mem_filter.mp h2).2
    obtain ⟨a1, b1, c1⟩ := o1 ⟨L1 - 1, by omega⟩ ⟨L1, by omega⟩ rfl (by dsimp; omega)
    obtain ⟨a2, b2, c2⟩ := o2 ⟨L2 - 1, by omega⟩ ⟨L2, by omega⟩ rfl (by dsimp; omega)
    exact ⟨⟨a1, fun k hk => b1 k (Fin.lt_def.mpr hk), fun k hk => c1 k (Fin.lt_def.mpr hk)⟩,
      ⟨a2, fun k hk => b2 k (Fin.lt_def.mpr hk), fun k hk => c2 k (Fin.lt_def.mpr hk)⟩⟩
  have hu_range : ∀ w ∈ E12, (w ⟨L1, by omega⟩).1 + 1 ∈ Icc 1 L1 := by
    intro w hw
    obtain ⟨⟨_, _, hr1⟩, _⟩ := hocc12 w hw
    refine mem_Icc.mpr ⟨by omega, ?_⟩
    let suf := (univ.filter fun k : Fin n => L1 ≤ k.1 ∧ k.1 < n).image w
    have hsc : suf.card = n - L1 := by
      rw [card_image_of_injective _ w.injective, card_fin_Ico (le_refl n)]
    have hsub : suf ⊆ univ.filter (fun z : Fin n => (w ⟨L1, by omega⟩).1 ≤ z.1 ∧ z.1 < n) := by
      intro z hz; rcases mem_image.mp hz with ⟨k, hk, rfl⟩
      have hge := (mem_filter.mp hk).2.1
      refine mem_filter.mpr ⟨mem_univ _, ?_, (w k).2⟩
      rcases eq_or_lt_of_le hge with he | hlt
      · exact le_of_eq (congrArg (fun x => (w x).1) (Fin.ext he))
      · exact le_of_lt (Fin.lt_def.mp (hr1 k hlt))
    have hcl := card_le_card hsub
    rw [hsc, card_fin_Ico (le_refl n)] at hcl
    by_contra hgt; push Not at hgt
    have heqS : suf = univ.filter (fun z : Fin n => (w ⟨L1, by omega⟩).1 ≤ z.1 ∧ z.1 < n) :=
      eq_of_subset_of_card_le hsub (by
        rw [hsc, card_fin_Ico (le_refl n)]; exact Nat.sub_le_sub_left (by omega) n)
    have hm : w ⟨L1 - 1, by omega⟩ ∈ suf := by
      rw [heqS]; refine mem_filter.mpr ⟨mem_univ _, ?_, (w _).2⟩
      exact le_of_lt (Fin.lt_def.mp (hocc12 w hw).1.1)
    rcases mem_image.mp hm with ⟨k, hk, hke⟩
    have : k.1 = L1 - 1 := congrArg Fin.val (w.injective hke)
    have := (mem_filter.mp hk).2.1; omega
  have hpart : E12.card =
      ∑ u ∈ Icc 1 L1, (E12.filter fun w => (w ⟨L1, by omega⟩).1 + 1 = u).card := by
    rw [← card_biUnion]
    · congr 1; ext w; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hw => ⟨_, hu_range w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
    · intro u1 _ u2 _ hne; simp only [disjoint_left, mem_filter]
      rintro w ⟨_, rfl⟩ ⟨_, h⟩; exact hne h
  rw [hpart, mul_sum]
  exact sum_congr rfl (ev60_pair_fib hL1 hL12 hL2)

private lemma event60_triple_le {n L1 L2 L3 : ℕ}
    (hL1 : 1 ≤ L1) (h12 : L1 + 2 ≤ L2) (h23 : L2 + 2 ≤ L3) (hL3 : L3 ≤ n - 1) :
    (((event60 n (L1 - 1)) ∩
      (event60 n (L2 - 1))) ∩
      (event60 n (L3 - 1))).card ≤
      (L1 - 1).factorial * (L2 - L1 - 2).factorial * (L3 - L2 - 2).factorial *
        (n - L3 - 1).factorial *
        ∑ u1 ∈ Icc 1 L1, ∑ v2 ∈ Icc (L3 + 1) n,
          (v2 - u1 - 1).choose (L2 - u1) * (L2 - u1 - 1).choose (L2 - L1 - 2) *
            (v2 - L2 - 2).choose (L3 - L2 - 2) := by
  classical
  set M1 := L2 - L1; set M2 := L3 - L2; set R3 := n - L3
  set E123 := ((event60 n (L1 - 1)) ∩
    (event60 n (L2 - 1))) ∩
    (event60 n (L3 - 1))
  have hocc : ∀ (w : Equiv.Perm (Fin n)) (L : ℕ) (h1 : 1 ≤ L) (h2 : L ≤ n - 1),
      L - 1 ∈ occSet60Dual w →
      w ⟨L, by omega⟩ < w ⟨L - 1, by omega⟩ ∧
      (∀ k : Fin n, k.1 < L - 1 → w k < w ⟨L - 1, by omega⟩) ∧
      (∀ k : Fin n, L < k.1 → w ⟨L, by omega⟩ < w k) := by
    intro w L _ _ ⟨_, ho⟩
    obtain ⟨a, b, c⟩ := ho ⟨L - 1, by omega⟩ ⟨L, by omega⟩ rfl (by dsimp; omega)
    exact ⟨a, fun k hk => b k (Fin.lt_def.mpr hk), fun k hk => c k (Fin.lt_def.mpr hk)⟩
  have huv : ∀ w ∈ E123,
      (w ⟨L1, by omega⟩).1 + 1 ∈ Icc 1 L1 ∧
        (w ⟨L3 - 1, by omega⟩).1 + 1 ∈ Icc (L3 + 1) n := by
    intro w hw
    obtain ⟨⟨hw1, _⟩, hw3⟩ :
        (L1 - 1 ∈ occSet60Dual w ∧ L2 - 1 ∈ occSet60Dual w) ∧ L3 - 1 ∈ occSet60Dual w := by
      simpa only [E123, mem_inter, mem_event60] using hw
    obtain ⟨_, _, hr1⟩ := hocc w L1 hL1 (by omega) hw1
    obtain ⟨ha3, hl3, _⟩ := hocc w L3 (by omega) hL3 hw3
    constructor
    · refine mem_Icc.mpr ⟨by omega, ?_⟩
      let S := (univ.filter fun k : Fin n => L1 ≤ k.1 ∧ k.1 < n).image w
      have hsc : S.card = n - L1 := by
        rw [card_image_of_injective _ w.injective, card_fin_Ico (le_refl n)]
      have hsub : S ⊆
          univ.filter (fun z : Fin n => (w ⟨L1, by omega⟩).1 ≤ z.1 ∧ z.1 < n) := by
        intro z hz; rcases mem_image.mp hz with ⟨k, hk, rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_, (w k).2⟩
        rcases eq_or_lt_of_le (mem_filter.mp hk).2.1 with he | hlt
        · exact le_of_eq (congrArg (fun x => (w x).1) (Fin.ext he))
        · exact le_of_lt (Fin.lt_def.mp (hr1 k hlt))
      have hcl := card_le_card hsub
      rw [hsc, card_fin_Ico (le_refl n)] at hcl
      by_contra hgt; push Not at hgt
      have heqS : S = univ.filter (fun z : Fin n => (w ⟨L1, by omega⟩).1 ≤ z.1 ∧ z.1 < n) :=
        eq_of_subset_of_card_le hsub (by
          rw [hsc, card_fin_Ico (le_refl n)]; exact Nat.sub_le_sub_left (by omega) n)
      have hm : w ⟨L1 - 1, by omega⟩ ∈ S := by
        rw [heqS]; refine mem_filter.mpr ⟨mem_univ _, ?_, (w _).2⟩
        exact le_of_lt (Fin.lt_def.mp (hocc w L1 hL1 (by omega) hw1).1)
      rcases mem_image.mp hm with ⟨k, hk, hke⟩
      have : k.1 = L1 - 1 := congrArg Fin.val (w.injective hke)
      have := (mem_filter.mp hk).2.1; omega
    · refine mem_Icc.mpr ⟨?_, by have := (w ⟨L3 - 1, by omega⟩).2; omega⟩
      let T := insert (w ⟨L3, by omega⟩)
        ((univ.filter fun k : Fin n => 0 ≤ k.1 ∧ k.1 < L3).image w)
      have htc : T.card = L3 + 1 := by
        rw [card_insert_of_notMem (fun hm => by
          rcases mem_image.mp hm with ⟨k, hk, he⟩
          have he' : k.1 = L3 := congrArg Fin.val (w.injective he)
          have := (mem_filter.mp hk).2.2; omega),
          card_image_of_injective _ w.injective, card_fin_Ico (by omega)]; omega
      have hsub : T ⊆ univ.filter
          (fun z : Fin n => 0 ≤ z.1 ∧ z.1 < (w ⟨L3 - 1, by omega⟩).1 + 1) := by
        intro z hz; refine mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        · have := Fin.lt_def.mp ha3; omega
        · rcases mem_image.mp hz with ⟨k, hk, rfl⟩
          have hlt := (mem_filter.mp hk).2.2
          rcases eq_or_lt_of_le (show k.1 ≤ L3 - 1 by omega) with he | hl
          · have := congrArg (fun x => (w x).1) (Fin.ext he : k = ⟨L3 - 1, by omega⟩); omega
          · have := Fin.lt_def.mp (hl3 k hl); omega
      have hcl := card_le_card hsub
      rw [htc, card_fin_Ico (by have := (w ⟨L3 - 1, by omega⟩).2; omega)] at hcl; omega
  have hpart : E123.card = ∑ u1 ∈ Icc 1 L1, ∑ v2 ∈ Icc (L3 + 1) n,
      (E123.filter fun w =>
        (w ⟨L1, by omega⟩).1 + 1 = u1 ∧ (w ⟨L3 - 1, by omega⟩).1 + 1 = v2).card := by
    rw [← sum_product', ← card_biUnion]
    · congr 1; ext w; simp only [mem_biUnion, mem_product, mem_filter]
      exact ⟨fun hw => ⟨((w ⟨L1, by omega⟩).1 + 1, (w ⟨L3 - 1, by omega⟩).1 + 1), huv w hw, hw,
        rfl, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
    · intro p1 _ p2 _ hne; simp only [disjoint_left, mem_filter]
      rintro w ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
  rw [hpart, mul_sum]; refine sum_le_sum fun u1 hu1 => ?_
  rw [mul_sum]; refine sum_le_sum fun v2 hv2 => ?_
  obtain ⟨hu1a, hu1b⟩ := mem_Icc.mp hu1
  obtain ⟨hv2a, hv2b⟩ := mem_Icc.mp hv2
  let fib := E123.filter fun w =>
    (w ⟨L1, by omega⟩).1 + 1 = u1 ∧ (w ⟨L3 - 1, by omega⟩).1 + 1 = v2
  let U : Finset (Fin n) := univ.filter fun z => u1 ≤ z.1 ∧ z.1 < v2 - 1
  have hUc : U.card = v2 - u1 - 1 := by rw [card_fin_Ico (by omega)]; omega
  let Ssets := powersetCard (L2 - u1) U
  have hS_ne : ∀ S ∈ Ssets, S.Nonempty := fun S hS =>
    card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; omega)
  have hUS_c : ∀ S ∈ Ssets, (U \ S).card = v2 - L2 - 1 := fun S hS => by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
    rw [card_sdiff_of_subset hs, hUc, hc]; omega
  have hUS_ne : ∀ S ∈ Ssets, (U \ S).Nonempty := fun S hS =>
    card_pos.mp (by rw [hUS_c S hS]; omega)
  let SBB := Ssets.sigma fun S =>
    if hS : S ∈ Ssets then
      powersetCard (M1 - 2) (S.erase (S.max' (hS_ne S hS))) ×ˢ
        powersetCard (M2 - 2) ((U \ S).erase ((U \ S).min' (hUS_ne S hS)))
    else ∅
  have hSBB_c : SBB.card = (v2 - u1 - 1).choose (L2 - u1) *
      (L2 - u1 - 1).choose (M1 - 2) * (v2 - L2 - 2).choose (M2 - 2) := by
    rw [card_sigma]
    have hfc : ∀ S ∈ Ssets,
        (if hS : S ∈ Ssets then
          powersetCard (M1 - 2) (S.erase (S.max' (hS_ne S hS))) ×ˢ
            powersetCard (M2 - 2) ((U \ S).erase ((U \ S).min' (hUS_ne S hS)))
        else ∅).card = (L2 - u1 - 1).choose (M1 - 2) * (v2 - L2 - 2).choose (M2 - 2) :=
      fun S hS => by
        rw [dif_pos hS, card_product, card_powersetCard, card_powersetCard,
          card_erase_of_mem (max'_mem _ _), card_erase_of_mem (min'_mem _ _),
          (mem_powersetCard.mp hS).2, hUS_c S hS, show v2 - L2 - 1 - 1 = v2 - L2 - 2 by omega]
    rw [sum_congr rfl hfc, sum_const, card_powersetCard, hUc, smul_eq_mul, mul_assoc]
  let P4 := (univ : Finset (Equiv.Perm (Fin (L1 - 1)))) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin (M1 - 2)))) ×ˢ
     ((univ : Finset (Equiv.Perm (Fin (M2 - 2)))) ×ˢ
      (univ : Finset (Equiv.Perm (Fin (R3 - 1))))))
  let dom := SBB ×ˢ P4
  have hdom_c : dom.card =
      (L1 - 1).factorial * (M1 - 2).factorial * (M2 - 2).factorial * (R3 - 1).factorial *
        ((v2 - u1 - 1).choose (L2 - u1) * (L2 - u1 - 1).choose (M1 - 2) *
          (v2 - L2 - 2).choose (M2 - 2)) := by
    simp only [dom, P4, card_product, hSBB_c, card_univ, Fintype.card_perm, Fintype.card_fin]
    ring
  rw [← hdom_c]
  let S_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    ((univ : Finset (Fin L2)).image fun k => w ⟨k.1, by omega⟩).filter fun z => u1 ≤ z.1
  let B1_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin (M1 - 2))).image fun k => w ⟨L1 + 1 + k.1, by omega⟩
  let B2_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin (M2 - 2))).image fun k => w ⟨L2 + 1 + k.1, by omega⟩
  let A_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin (L1 - 1))).image fun k => w ⟨k.1, by omega⟩
  let D_of (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    (univ : Finset (Fin (R3 - 1))).image fun k => w ⟨L3 + 1 + k.1, by omega⟩
  have hAc : ∀ w, (A_of w).card = L1 - 1 := fun w => by
    rw [card_image_of_injective _ fun a b h =>
      Fin.ext (by simpa using congrArg Fin.val (w.injective h)), card_fin]
  have hB1c : ∀ w, (B1_of w).card = M1 - 2 := fun w => by
    rw [card_image_of_injective _ fun a b h => by
      have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
      card_fin]
  have hB2c : ∀ w, (B2_of w).card = M2 - 2 := fun w => by
    rw [card_image_of_injective _ fun a b h => by
      have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
      card_fin]
  have hDc : ∀ w, (D_of w).card = R3 - 1 := fun w => by
    rw [card_image_of_injective _ fun a b h => by
      have := congrArg Fin.val (w.injective h); dsimp at this; exact Fin.ext (by omega),
      card_fin]
  have hprops : ∀ w ∈ fib,
      w ⟨L1, by omega⟩ = ⟨u1 - 1, by omega⟩ ∧
      w ⟨L3 - 1, by omega⟩ = ⟨v2 - 1, by omega⟩ ∧
      S_of w ∈ Ssets ∧
      (∀ hS, w ⟨L2 - 1, by omega⟩ = (S_of w).max' (hS_ne _ hS)) ∧
      (∀ hS, w ⟨L2, by omega⟩ = (U \ S_of w).min' (hUS_ne _ hS)) ∧
      B1_of w ⊆ (S_of w).erase (w ⟨L2 - 1, by omega⟩) ∧
      B2_of w ⊆ (U \ S_of w).erase (w ⟨L2, by omega⟩) ∧
      insert (w ⟨L1 - 1, by omega⟩) (A_of w) =
        (univ.filter fun z : Fin n => z.1 < u1 - 1) ∪
          (((S_of w).erase (w ⟨L2 - 1, by omega⟩)) \ B1_of w) ∧
      insert (w ⟨L3, by omega⟩) (D_of w) =
        (univ.filter fun z : Fin n => v2 ≤ z.1) ∪
          (((U \ S_of w).erase (w ⟨L2, by omega⟩)) \ B2_of w) := by
    intro w hw
    obtain ⟨hwE, hwu, hwv⟩ := mem_filter.mp hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ :
        (L1 - 1 ∈ occSet60Dual w ∧ L2 - 1 ∈ occSet60Dual w) ∧ L3 - 1 ∈ occSet60Dual w := by
      simpa only [E123, mem_inter, mem_event60] using hwE
    obtain ⟨_, _, hr1⟩ := hocc w L1 hL1 (by omega) hw1
    obtain ⟨_, hl2, hr2⟩ := hocc w L2 (by omega) (by omega) hw2
    obtain ⟨ha3, hl3, _⟩ := hocc w L3 (by omega) hL3 hw3
    have hx1 : w ⟨L1, by omega⟩ = ⟨u1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hy2 : w ⟨L3 - 1, by omega⟩ = ⟨v2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hgt_u1 : ∀ k : Fin n, L1 < k.1 → u1 ≤ (w k).1 := fun k hk => by
      have := Fin.lt_def.mp (hr1 k hk); rw [hx1] at this; dsimp at this; omega
    have hlt_v2 : ∀ k : Fin n, k.1 < L3 - 1 → (w k).1 < v2 - 1 := fun k hk => by
      have := Fin.lt_def.mp (hl3 k hk); rw [hy2] at this; dsimp at this; omega
    have hlo_L2 : ∀ z : Fin n, z.1 < u1 → (w.symm z).1 < L2 := fun z hz => by
      by_contra hge
      have := hgt_u1 (w.symm z) (by omega); rw [w.apply_symm_apply] at this; omega
    have hhi_L3 : ∀ z : Fin n, v2 ≤ z.1 → L3 < (w.symm z).1 := fun z hz => by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with he | hlt
      · have hze : z = w ⟨L3, by omega⟩ := by
          exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he))
        have := Fin.lt_def.mp ha3; rw [← hze, hy2] at this; dsimp at this; omega
      · rcases eq_or_lt_of_le (show (w.symm z).1 ≤ L3 - 1 by omega) with he | hl
        · have hze : z = w ⟨L3 - 1, by omega⟩ := by
            exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he))
          rw [hze, hy2] at hz; dsimp at hz; omega
        · have := hlt_v2 (w.symm z) hl; rw [w.apply_symm_apply] at this; omega
    have hSsub : S_of w ⊆ U := by
      intro z hz; obtain ⟨himg, hge⟩ := mem_filter.mp hz
      rcases mem_image.mp himg with ⟨k, _, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hge, hlt_v2 ⟨k.1, by omega⟩ (by dsimp; omega)⟩
    have hSc : (S_of w).card = L2 - u1 := by
      let P := (univ : Finset (Fin L2)).image fun k => w ⟨k.1, by omega⟩
      have hPc : P.card = L2 := by
        rw [card_image_of_injective _ fun a b h =>
          Fin.ext (by simpa using congrArg Fin.val (w.injective h)), card_fin]
      have hPlo : P.filter (fun z => ¬u1 ≤ z.1) =
          univ.filter (fun z : Fin n => 0 ≤ z.1 ∧ z.1 < u1) := by
        ext z; simp only [mem_filter, mem_univ, true_and, not_le, Nat.zero_le]
        exact ⟨fun h => h.2, fun hz => ⟨mem_image.mpr ⟨⟨(w.symm z).1, hlo_L2 z hz⟩,
          mem_univ _, by simp⟩, hz⟩⟩
      have hsp := card_filter_add_card_filter_not (s := P) (p := fun z => u1 ≤ z.1)
      rw [hPlo, card_fin_Ico (by omega), hPc] at hsp
      change (P.filter fun z => u1 ≤ z.1).card = L2 - u1; omega
    have hSin : S_of w ∈ Ssets := mem_powersetCard.mpr ⟨hSsub, hSc⟩
    have hUS_iff : ∀ z : Fin n, z ∈ U \ S_of w ↔
        u1 ≤ z.1 ∧ z.1 < v2 - 1 ∧ L2 ≤ (w.symm z).1 := by
      intro z; simp only [U, S_of, Finset.mem_sdiff, mem_filter, mem_image, mem_univ, true_and]
      refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ => ⟨h1, h2, by
        by_contra hlt; exact hn ⟨⟨⟨(w.symm z).1, by omega⟩, by simp⟩, h1⟩⟩,
        fun ⟨h1, h2, hge⟩ => ⟨⟨h1, h2⟩, fun ⟨⟨k, hk⟩, _⟩ => by
          rw [← hk, w.symm_apply_apply] at hge; dsimp at hge; omega⟩⟩
    have hmax2 : ∀ hS, w ⟨L2 - 1, by omega⟩ = (S_of w).max' (hS_ne _ hS) := fun _ => by
      have hm : w ⟨L2 - 1, by omega⟩ ∈ S_of w := mem_filter.mpr
        ⟨mem_image.mpr ⟨⟨L2 - 1, by omega⟩, mem_univ _, rfl⟩, hgt_u1 _ (by dsimp; omega)⟩
      refine le_antisymm (le_max' _ _ hm) (max'_le _ _ _ fun z hz => ?_)
      rcases mem_image.mp (mem_filter.mp hz).1 with ⟨k, _, rfl⟩
      rcases eq_or_lt_of_le (show k.1 ≤ L2 - 1 by omega) with he | hl
      · exact le_of_eq (congrArg w (Fin.ext he))
      · exact le_of_lt (hl2 _ hl)
    have hmin2 : ∀ hS, w ⟨L2, by omega⟩ = (U \ S_of w).min' (hUS_ne _ hS) := fun _ => by
      have hm : w ⟨L2, by omega⟩ ∈ U \ S_of w := (hUS_iff _).mpr
        ⟨hgt_u1 _ (by dsimp; omega), hlt_v2 _ (by dsimp; omega),
         by rw [w.symm_apply_apply]⟩
      refine le_antisymm (le_min' _ _ _ fun z hz => ?_) (min'_le _ _ hm)
      obtain ⟨_, _, hge⟩ := (hUS_iff z).mp hz
      rcases eq_or_lt_of_le hge with he | hgt
      · exact le_of_eq ((congrArg w (Fin.ext he)).trans (w.apply_symm_apply z))
      · simpa using le_of_lt (hr2 (w.symm z) hgt)
    have hB1sub : B1_of w ⊆ (S_of w).erase (w ⟨L2 - 1, by omega⟩) := by
      intro z hz; rcases mem_image.mp hz with ⟨k, _, rfl⟩
      exact mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val (w.injective h); dsimp at this; omega,
        mem_filter.mpr ⟨mem_image.mpr ⟨⟨L1 + 1 + k.1, by omega⟩, mem_univ _, rfl⟩,
          hgt_u1 _ (by dsimp; omega)⟩⟩
    have hB2sub : B2_of w ⊆ (U \ S_of w).erase (w ⟨L2, by omega⟩) := by
      intro z hz; rcases mem_image.mp hz with ⟨k, _, rfl⟩
      exact mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val (w.injective h); dsimp at this; omega,
        (hUS_iff _).mpr ⟨hgt_u1 _ (by dsimp; omega), hlt_v2 _ (by dsimp; omega),
          by rw [w.symm_apply_apply]; dsimp; omega⟩⟩
    have hAfull : insert (w ⟨L1 - 1, by omega⟩) (A_of w) =
        (univ.filter fun z : Fin n => z.1 < u1 - 1) ∪
          (((S_of w).erase (w ⟨L2 - 1, by omega⟩)) \ B1_of w) := by
      ext z
      have hlhs : z ∈ insert (w ⟨L1 - 1, by omega⟩) (A_of w) ↔ (w.symm z).1 < L1 := by
        simp only [A_of, mem_insert, mem_image, mem_univ, true_and]
        refine ⟨?_, fun h => ?_⟩
        · rintro (rfl | ⟨k, rfl⟩) <;> (rw [w.symm_apply_apply]; dsimp only; omega)
        · rcases eq_or_lt_of_le (show (w.symm z).1 ≤ L1 - 1 by omega) with he | hl
          · left; exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he))
          · right; exact ⟨⟨(w.symm z).1, hl⟩, by simp⟩
      rw [hlhs]; simp only [mem_union, Finset.mem_sdiff, mem_erase, mem_filter, mem_univ, true_and]
      refine ⟨fun hlt1 => ?_, ?_⟩
      · by_cases hlo : z.1 < u1 - 1
        · exact Or.inl hlo
        · have hne0 : z.1 ≠ u1 - 1 := fun he => by
            have : w.symm z = ⟨L1, by omega⟩ := by
              rw [← w.symm_apply_apply ⟨L1, by omega⟩, hx1]
              exact congrArg w.symm (Fin.ext he)
            have := congrArg Fin.val this; dsimp at this; omega
          exact Or.inr ⟨⟨fun he => by rw [he, w.symm_apply_apply] at hlt1; dsimp at hlt1; omega,
            mem_filter.mpr ⟨mem_image.mpr ⟨⟨(w.symm z).1, by omega⟩, mem_univ _, by simp⟩,
              by omega⟩⟩, fun hm => by
                rcases mem_image.mp hm with ⟨k, _, hk⟩
                rw [← hk, w.symm_apply_apply] at hlt1; dsimp at hlt1; omega⟩
      · rintro (hlo | ⟨⟨hne2, hSz⟩, hnB1⟩)
        · by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with he | hgt
          · have : z = w ⟨L1, by omega⟩ := by
              exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he.symm))
            rw [this, hx1] at hlo; dsimp at hlo; omega
          · have := hgt_u1 (w.symm z) hgt; rw [w.apply_symm_apply] at this; omega
        · obtain ⟨himg, hge⟩ := mem_filter.mp hSz
          rcases mem_image.mp himg with ⟨k, _, hk⟩
          have hkz : (w.symm z).1 = k.1 := by rw [← hk, w.symm_apply_apply]
          have hne_L2m : k.1 ≠ L2 - 1 := fun he => hne2 (hk ▸ congrArg w (Fin.ext he))
          have hne_L1 : k.1 ≠ L1 := fun he => by
            have : z = w ⟨L1, by omega⟩ := hk.symm.trans (congrArg w (Fin.ext he))
            rw [this, hx1] at hge; dsimp at hge; omega
          by_contra hge1
          exact hnB1 (mem_image.mpr ⟨⟨k.1 - (L1 + 1), by omega⟩, mem_univ _,
            (congrArg w (Fin.ext (by dsimp; omega))).trans hk⟩)
    have hDfull : insert (w ⟨L3, by omega⟩) (D_of w) =
        (univ.filter fun z : Fin n => v2 ≤ z.1) ∪
          (((U \ S_of w).erase (w ⟨L2, by omega⟩)) \ B2_of w) := by
      ext z
      have hlhs : z ∈ insert (w ⟨L3, by omega⟩) (D_of w) ↔ L3 ≤ (w.symm z).1 := by
        simp only [D_of, mem_insert, mem_image, mem_univ, true_and]
        refine ⟨?_, fun h => ?_⟩
        · rintro (rfl | ⟨k, rfl⟩)
          · rw [w.symm_apply_apply]
          · rw [w.symm_apply_apply]; dsimp only; omega
        · rcases eq_or_lt_of_le h with he | hgt
          · left; exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he.symm))
          · right; exact ⟨⟨(w.symm z).1 - (L3 + 1), by omega⟩,
              (congrArg w (Fin.ext (by dsimp; omega))).trans (w.apply_symm_apply z)⟩
      rw [hlhs, mem_union, Finset.mem_sdiff, mem_erase]
      refine ⟨fun hge3 => ?_, ?_⟩
      · by_cases hhi : v2 ≤ z.1
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hhi⟩)
        · have hnev : z.1 ≠ v2 - 1 := fun he => by
            have : w.symm z = ⟨L3 - 1, by omega⟩ := by
              rw [← w.symm_apply_apply ⟨L3 - 1, by omega⟩, hy2]
              exact congrArg w.symm (Fin.ext he)
            have := congrArg Fin.val this; dsimp at this; omega
          exact Or.inr ⟨⟨fun he => by rw [he, w.symm_apply_apply] at hge3; dsimp at hge3; omega,
            (hUS_iff z).mpr ⟨by
              have := hgt_u1 (w.symm z) (by omega); rwa [w.apply_symm_apply] at this,
              by omega, by omega⟩⟩, fun hm => by
              rcases mem_image.mp hm with ⟨k, _, hk⟩
              rw [← hk, w.symm_apply_apply] at hge3; dsimp at hge3; omega⟩
      · rintro (hhi | ⟨⟨hne2, hUSz⟩, hnB2⟩)
        · have := hhi_L3 z (mem_filter.mp hhi).2; omega
        · obtain ⟨_, hltv, hge2⟩ := (hUS_iff z).mp hUSz
          have hne_L2 : (w.symm z).1 ≠ L2 := fun he =>
            hne2 (by exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he)))
          have hne_L3m : (w.symm z).1 ≠ L3 - 1 := fun he => by
            have : z = w ⟨L3 - 1, by omega⟩ := by
              exact (w.apply_symm_apply z).symm.trans (congrArg w (Fin.ext he))
            rw [this, hy2] at hltv; dsimp at hltv; omega
          by_contra hlt3
          exact hnB2 (mem_image.mpr ⟨⟨(w.symm z).1 - (L2 + 1), by omega⟩, mem_univ _,
            (congrArg w (Fin.ext (by dsimp; omega))).trans (w.apply_symm_apply z)⟩)
    exact ⟨hx1, hy2, hSin, hmax2, hmin2, hB1sub, hB2sub, hAfull, hDfull⟩
  let phi (w : Equiv.Perm (Fin n)) :
      (Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) ×
        (Equiv.Perm (Fin (L1 - 1)) × Equiv.Perm (Fin (M1 - 2)) ×
         Equiv.Perm (Fin (M2 - 2)) × Equiv.Perm (Fin (R3 - 1))) :=
    (⟨S_of w, (B1_of w, B2_of w)⟩,
     (extractBlockPerm w 0 (by omega) (A_of w) (hAc w)
        (fun k => mem_image.mpr ⟨k, mem_univ _, by simp⟩),
      (extractBlockPerm w (L1 + 1) (by omega) (B1_of w) (hB1c w)
        (fun k => mem_image.mpr ⟨k, mem_univ _, rfl⟩),
       (extractBlockPerm w (L2 + 1) (by omega) (B2_of w) (hB2c w)
        (fun k => mem_image.mpr ⟨k, mem_univ _, rfl⟩),
        extractBlockPerm w (L3 + 1) (by omega) (D_of w) (hDc w)
        (fun k => mem_image.mpr ⟨k, mem_univ _, rfl⟩)))))
  refine card_le_card_of_injOn phi (fun w hw => ?_) (fun w1 hw1 w2 hw2 heq => ?_)
  · obtain ⟨_, _, hSin, hmx, hmn, hB1s, hB2s, _, _⟩ := hprops w hw
    refine mem_product.mpr ⟨mem_sigma.mpr ⟨hSin, ?_⟩, mem_product.mpr
      ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩⟩
    rw [dif_pos hSin]
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hmx hSin ▸ hB1s, hB1c w⟩,
      mem_powersetCard.mpr ⟨hmn hSin ▸ hB2s, hB2c w⟩⟩
  · obtain ⟨hx1a, hy2a, hSa, hmxa, hmna, _, _, hAfa, hDfa⟩ := hprops w1 hw1
    obtain ⟨hx1b, hy2b, _, hmxb, hmnb, _, _, hAfb, hDfb⟩ := hprops w2 hw2
    have hsig := (Prod.mk.inj heq).1
    have hSeq : S_of w1 = S_of w2 := congrArg Sigma.fst hsig
    have hBpair : (B1_of w1, B2_of w1) = (B1_of w2, B2_of w2) := eq_of_heq (Sigma.mk.inj hsig).2
    have hB1eq := (Prod.mk.inj hBpair).1
    have hB2eq := (Prod.mk.inj hBpair).2
    have hp := (Prod.mk.inj heq).2
    have hp1 := (Prod.mk.inj hp).1
    have hpM1 := (Prod.mk.inj (Prod.mk.inj hp).2).1
    have hpM2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).2).1
    have hp3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).2).2
    have hwL2m : w1 ⟨L2 - 1, by omega⟩ = w2 ⟨L2 - 1, by omega⟩ := by
      rw [hmxa hSa, hmxb (hSeq ▸ hSa)]; simp [hSeq]
    have hwL2 : w1 ⟨L2, by omega⟩ = w2 ⟨L2, by omega⟩ := by
      rw [hmna hSa, hmnb (hSeq ▸ hSa)]; simp [hSeq]
    have hAins : insert (w1 ⟨L1 - 1, by omega⟩) (A_of w1) =
        insert (w2 ⟨L1 - 1, by omega⟩) (A_of w2) := by
      rw [hAfa, hAfb, hSeq, hwL2m, hB1eq]
    have hDins : insert (w1 ⟨L3, by omega⟩) (D_of w1) =
        insert (w2 ⟨L3, by omega⟩) (D_of w2) := by
      rw [hDfa, hDfb, hSeq, hwL2, hB2eq]
    have hmaxA : ∀ w ∈ fib, ∀ z ∈ insert (w ⟨L1 - 1, by omega⟩) (A_of w),
        z ≤ w ⟨L1 - 1, by omega⟩ := fun w hw z hz => by
      have hw1 : L1 - 1 ∈ occSet60Dual w :=
        (mem_event60.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1)
      obtain ⟨_, hl1, _⟩ := hocc w L1 hL1 (by omega) hw1
      rcases mem_insert.mp hz with rfl | hz
      · exact le_refl _
      · rcases mem_image.mp hz with ⟨k, _, rfl⟩; exact le_of_lt (hl1 _ k.2)
    have hminD : ∀ w ∈ fib, ∀ z ∈ insert (w ⟨L3, by omega⟩) (D_of w),
        w ⟨L3, by omega⟩ ≤ z := fun w hw z hz => by
      have hw3 : L3 - 1 ∈ occSet60Dual w :=
        (mem_event60.mp (mem_inter.mp (mem_filter.mp hw).1).2)
      obtain ⟨_, _, hr3⟩ := hocc w L3 (by omega) hL3 hw3
      rcases mem_insert.mp hz with rfl | hz
      · exact le_refl _
      · rcases mem_image.mp hz with ⟨k, _, rfl⟩; exact le_of_lt (hr3 _ (by dsimp; omega))
    have hwL1m : w1 ⟨L1 - 1, by omega⟩ = w2 ⟨L1 - 1, by omega⟩ :=
      le_antisymm (hmaxA w2 hw2 _ (hAins ▸ mem_insert_self _ _))
        (hmaxA w1 hw1 _ (hAins.symm ▸ mem_insert_self _ _))
    have hwL3 : w1 ⟨L3, by omega⟩ = w2 ⟨L3, by omega⟩ :=
      le_antisymm (hminD w1 hw1 _ (hDins.symm ▸ mem_insert_self _ _))
        (hminD w2 hw2 _ (hDins ▸ mem_insert_self _ _))
    have hAeq : A_of w1 = A_of w2 := by
      have hn1 : w1 ⟨L1 - 1, by omega⟩ ∉ A_of w1 := fun hm => by
        rcases mem_image.mp hm with ⟨k, _, hk⟩
        have := congrArg Fin.val (w1.injective hk); dsimp at this; omega
      have hn2 : w2 ⟨L1 - 1, by omega⟩ ∉ A_of w2 := fun hm => by
        rcases mem_image.mp hm with ⟨k, _, hk⟩
        have := congrArg Fin.val (w2.injective hk); dsimp at this; omega
      have := congrArg (fun T => T.erase (w1 ⟨L1 - 1, by omega⟩)) hAins
      rwa [erase_insert hn1, hwL1m, erase_insert hn2] at this
    have hDeq : D_of w1 = D_of w2 := by
      have hn1 : w1 ⟨L3, by omega⟩ ∉ D_of w1 := fun hm => by
        rcases mem_image.mp hm with ⟨k, _, hk⟩
        have := congrArg Fin.val (w1.injective hk); dsimp at this; omega
      have hn2 : w2 ⟨L3, by omega⟩ ∉ D_of w2 := fun hm => by
        rcases mem_image.mp hm with ⟨k, _, hk⟩
        have := congrArg Fin.val (w2.injective hk); dsimp at this; omega
      have := congrArg (fun T => T.erase (w1 ⟨L3, by omega⟩)) hDins
      rwa [erase_insert hn1, hwL3, erase_insert hn2] at this
    ext k
    by_cases c1 : k.1 < L1 - 1
    · simpa using congrArg Fin.val
        (extractBlockPerm_eq (by omega) hAeq (hAc w1) (hAc w2) _ _ hp1 ⟨k.1, c1⟩)
    · by_cases c2 : k.1 = L1 - 1
      · have hke : k = ⟨L1 - 1, by omega⟩ := Fin.ext c2; rw [hke, hwL1m]
      · by_cases c3 : k.1 = L1
        · have hke : k = ⟨L1, by omega⟩ := Fin.ext c3; rw [hke, hx1a, hx1b]
        · by_cases c4 : k.1 < L2 - 1
          · have h := extractBlockPerm_eq (by omega) hB1eq (hB1c w1) (hB1c w2) _ _ hpM1
              ⟨k.1 - (L1 + 1), by omega⟩
            have hke : (⟨L1 + 1 + (k.1 - (L1 + 1)), by omega⟩ : Fin n) = k :=
              Fin.ext (by dsimp; omega)
            rw [hke] at h; exact congrArg Fin.val h
          · by_cases c5 : k.1 = L2 - 1
            · have hke : k = ⟨L2 - 1, by omega⟩ := Fin.ext c5; rw [hke, hwL2m]
            · by_cases c6 : k.1 = L2
              · have hke : k = ⟨L2, by omega⟩ := Fin.ext c6; rw [hke, hwL2]
              · by_cases c7 : k.1 < L3 - 1
                · have h := extractBlockPerm_eq (by omega) hB2eq (hB2c w1) (hB2c w2) _ _ hpM2
                    ⟨k.1 - (L2 + 1), by omega⟩
                  have hke : (⟨L2 + 1 + (k.1 - (L2 + 1)), by omega⟩ : Fin n) = k :=
                    Fin.ext (by dsimp; omega)
                  rw [hke] at h; exact congrArg Fin.val h
                · by_cases c8 : k.1 = L3 - 1
                  · have hke : k = ⟨L3 - 1, by omega⟩ := Fin.ext c8; rw [hke, hy2a, hy2b]
                  · by_cases c9 : k.1 = L3
                    · have hke : k = ⟨L3, by omega⟩ := Fin.ext c9; rw [hke, hwL3]
                    · have h := extractBlockPerm_eq (by omega) hDeq (hDc w1) (hDc w2) _ _ hp3
                        ⟨k.1 - (L3 + 1), by omega⟩
                      have hke : (⟨L3 + 1 + (k.1 - (L3 + 1)), by omega⟩ : Fin n) = k :=
                        Fin.ext (by dsimp; omega)
                      rw [hke] at h; exact congrArg Fin.val h

private lemma pascal_weighted_single {M K : ℕ} (hM : 2 ≤ M) (hKM : M - 1 ≤ K) :
    ∀ A : ℕ,
      ((M - 1 : ℕ) : ℝ) * ((A + M : ℕ) : ℝ) *
        (∑ u ∈ Icc 1 A, ((A + K + 1 - u).choose K : ℝ) / ((A + M - u : ℕ) : ℝ)) ≤
      (M : ℝ) * ((A + K + 1).choose (K + 1) : ℝ)
  | 0 => by simp
  | A + 1 => by
    have hsplit : ∑ u ∈ Icc 1 (A + 1),
          ((A + 1 + K + 1 - u).choose K : ℝ) / ((A + 1 + M - u : ℕ) : ℝ) =
        ((A + K + 1).choose K : ℝ) / ((A + M : ℕ) : ℝ) +
        ∑ u ∈ Icc 1 A, ((A + K + 1 - u).choose K : ℝ) / ((A + M - u : ℕ) : ℝ) := by
      have heq : Icc 1 (A + 1) = insert 1 ((Icc 1 A).image (· + 1)) := by
        ext x; simp only [mem_Icc, mem_insert, mem_image]
        exact ⟨fun ⟨_, _⟩ => if hx : x = 1 then Or.inl hx
          else Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
          by rintro (rfl | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega⟩
      rw [heq, sum_insert (by simp), sum_image fun _ _ _ _ h => Nat.succ.inj h]
      congr 1
      · rw [show A + 1 + K + 1 - 1 = A + K + 1 by omega, show A + 1 + M - 1 = A + M by omega]
      · exact sum_congr rfl fun u _ => by
          rw [show A + 1 + K + 1 - (u + 1) = A + K + 1 - u by omega,
            show A + 1 + M - (u + 1) = A + M - u by omega]
    rw [hsplit]
    have hih := pascal_weighted_single hM hKM A
    have hAM_pos : (0 : ℝ) < ((A + M : ℕ) : ℝ) := by exact_mod_cast (show 0 < A + M by omega)
    have hstep : ((A + 1 + K + 1).choose (K + 1) : ℝ) =
        ((A + K + 1).choose K : ℝ) + ((A + K + 1).choose (K + 1) : ℝ) := by
      rw [show A + 1 + K + 1 = (A + K + 1) + 1 by omega, Nat.choose_succ_succ]; push_cast; ring
    have habs : ((K + 1 : ℕ) : ℝ) * ((A + K + 1).choose (K + 1) : ℝ) =
        ((A + 1 : ℕ) : ℝ) * ((A + K + 1).choose K : ℝ) := by
      have hnat : (A + K + 1).choose (K + 1) * (K + 1) = (A + 1) * (A + K + 1).choose K := by
        have h1 := Nat.choose_succ_right_eq (A + K + 1) K
        rw [show A + K + 1 - K = A + 1 by omega] at h1; linarith
      have hr := congrArg (fun x : ℕ => (x : ℝ)) hnat
      push_cast at hr ⊢; linarith
    have hMle : (M : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ K + 1 by omega)
    have hMC1 : (M : ℝ) * ((A + K + 1).choose (K + 1) : ℝ) ≤
        ((A + 1 : ℕ) : ℝ) * ((A + K + 1).choose K : ℝ) :=
      by
        have hm := mul_le_mul_of_nonneg_right hMle
          (Nat.cast_nonneg (α := ℝ) ((A + K + 1).choose (K + 1)))
        linarith
    set S : ℝ := ∑ u ∈ Icc 1 A, ((A + K + 1 - u).choose K : ℝ) / ((A + M - u : ℕ) : ℝ)
    have hmul : ((M - 1 : ℕ) : ℝ) * ((A + 1 + M : ℕ) : ℝ) *
          (((A + K + 1).choose K : ℝ) / ((A + M : ℕ) : ℝ) + S) * ((A + M : ℕ) : ℝ) ≤
        ((A + 1 + M : ℕ) : ℝ) *
          (((M - 1 : ℕ) : ℝ) * ((A + K + 1).choose K : ℝ) +
            (M : ℝ) * ((A + K + 1).choose (K + 1) : ℝ)) := by
      have heq' : ((M - 1 : ℕ) : ℝ) * ((A + 1 + M : ℕ) : ℝ) *
          (((A + K + 1).choose K : ℝ) / ((A + M : ℕ) : ℝ) + S) * ((A + M : ℕ) : ℝ) =
        ((A + 1 + M : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) * ((A + K + 1).choose K : ℝ) +
          ((M - 1 : ℕ) : ℝ) * ((A + M : ℕ) : ℝ) * S) := by
        field_simp [ne_of_gt hAM_pos]
      rw [heq']
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hgoal : ((A + 1 + M : ℕ) : ℝ) *
          (((M - 1 : ℕ) : ℝ) * ((A + K + 1).choose K : ℝ) +
            (M : ℝ) * ((A + K + 1).choose (K + 1) : ℝ)) ≤
        (M : ℝ) * (((A + K + 1).choose K : ℝ) + ((A + K + 1).choose (K + 1) : ℝ)) *
          ((A + M : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at *; push_cast at *; nlinarith
    rw [hstep]
    exact le_of_mul_le_mul_right (le_trans hmul hgoal) hAM_pos

private lemma pascal_weighted_double {M1 M2 K : ℕ}
    (hM1 : 2 ≤ M1) (hM2 : 2 ≤ M2) (hKM : M1 + M2 ≤ K) :
    ∀ A : ℕ,
      ((A + M1 : ℕ) : ℝ) * ((A + M1 + M2 : ℕ) : ℝ) *
        (∑ u ∈ Icc 1 A, ((A + K + 1 - u).choose K : ℝ) /
          (((A + M1 - u : ℕ) : ℝ) * ((A + M1 + M2 - u : ℕ) : ℝ))) ≤
      3 * ((A + K + 1).choose (K + 1) : ℝ)
  | 0 => by simp
  | A + 1 => by
    have hsplit : ∑ u ∈ Icc 1 (A + 1),
          ((A + 1 + K + 1 - u).choose K : ℝ) /
            (((A + 1 + M1 - u : ℕ) : ℝ) * ((A + 1 + M1 + M2 - u : ℕ) : ℝ)) =
        ((A + K + 1).choose K : ℝ) / (((A + M1 : ℕ) : ℝ) * ((A + M1 + M2 : ℕ) : ℝ)) +
        ∑ u ∈ Icc 1 A, ((A + K + 1 - u).choose K : ℝ) /
          (((A + M1 - u : ℕ) : ℝ) * ((A + M1 + M2 - u : ℕ) : ℝ)) := by
      have heq : Icc 1 (A + 1) = insert 1 ((Icc 1 A).image (· + 1)) := by
        ext x; simp only [mem_Icc, mem_insert, mem_image]
        exact ⟨fun ⟨_, _⟩ => if hx : x = 1 then Or.inl hx
          else Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
          by rintro (rfl | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega⟩
      rw [heq, sum_insert (by simp), sum_image fun _ _ _ _ h => Nat.succ.inj h]
      congr 1
      · rw [show A + 1 + K + 1 - 1 = A + K + 1 by omega,
          show A + 1 + M1 - 1 = A + M1 by omega,
          show A + 1 + M1 + M2 - 1 = A + M1 + M2 by omega]
      · exact sum_congr rfl fun u _ => by
          rw [show A + 1 + K + 1 - (u + 1) = A + K + 1 - u by omega,
            show A + 1 + M1 - (u + 1) = A + M1 - u by omega,
            show A + 1 + M1 + M2 - (u + 1) = A + M1 + M2 - u by omega]
    rw [hsplit]
    have hih := pascal_weighted_double hM1 hM2 hKM A
    set P : ℝ := ((A + M1 : ℕ) : ℝ) * ((A + M1 + M2 : ℕ) : ℝ)
    set Q : ℝ := ((A + 1 + M1 : ℕ) : ℝ) * ((A + 1 + M1 + M2 : ℕ) : ℝ)
    set C0 : ℝ := ((A + K + 1).choose K : ℝ)
    set C1 : ℝ := ((A + K + 1).choose (K + 1) : ℝ)
    set S : ℝ := ∑ u ∈ Icc 1 A, ((A + K + 1 - u).choose K : ℝ) /
      (((A + M1 - u : ℕ) : ℝ) * ((A + M1 + M2 - u : ℕ) : ℝ))
    have hPpos : 0 < P := mul_pos (by exact_mod_cast (show 0 < A + M1 by omega))
      (by exact_mod_cast (show 0 < A + M1 + M2 by omega))
    have hstep : ((A + 1 + K + 1).choose (K + 1) : ℝ) = C0 + C1 := by
      rw [show A + 1 + K + 1 = (A + K + 1) + 1 by omega, Nat.choose_succ_succ]; push_cast; rfl
    have habs : ((K + 1 : ℕ) : ℝ) * C1 = ((A + 1 : ℕ) : ℝ) * C0 := by
      have hnat : (A + K + 1).choose (K + 1) * (K + 1) = (A + 1) * (A + K + 1).choose K := by
        have h1 := Nat.choose_succ_right_eq (A + K + 1) K
        rw [show A + K + 1 - K = A + 1 by omega] at h1; linarith
      have hr := congrArg (fun x : ℕ => (x : ℝ)) hnat
      push_cast at hr ⊢; dsimp [C0, C1]; linarith
    have hpoly : 3 * (Q - P) * ((A + 1 : ℕ) : ℝ) ≤ (3 * P - Q) * ((K + 1 : ℕ) : ℝ) := by
      obtain ⟨a, rfl⟩ : ∃ a, M1 = a + 2 := ⟨M1 - 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, M2 = b + 2 := ⟨M2 - 2, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, K = a + b + 4 + c := ⟨K - (a + b + 4), by omega⟩
      have h3PQ : 0 ≤ 3 * P - Q := by
        dsimp [P, Q]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b,
          Nat.cast_nonneg (α := ℝ) A]
      have hbase : 3 * (Q - P) * ((A + 1 : ℕ) : ℝ) ≤
          (3 * P - Q) * ((a + b + 5 : ℕ) : ℝ) := by
        suffices h0 : 0 ≤ (3 * P - Q) * ((a + b + 5 : ℕ) : ℝ) -
            3 * (Q - P) * ((A + 1 : ℕ) : ℝ) by linarith
        have hexp : (3 * P - Q) * ((a + b + 5 : ℕ) : ℝ) -
            3 * (Q - P) * ((A + 1 : ℕ) : ℝ) =
          2 * (A : ℝ) ^ 2 * (a : ℝ) + 2 * (A : ℝ) ^ 2 * (b : ℝ) + 4 * (A : ℝ) ^ 2 +
            4 * (A : ℝ) * (a : ℝ) ^ 2 + 6 * (A : ℝ) * (a : ℝ) * (b : ℝ) +
            24 * (A : ℝ) * (a : ℝ) + 2 * (A : ℝ) * (b : ℝ) ^ 2 + 17 * (A : ℝ) * (b : ℝ) +
            23 * (A : ℝ) + 2 * (a : ℝ) ^ 3 + 4 * (a : ℝ) ^ 2 * (b : ℝ) + 20 * (a : ℝ) ^ 2 +
            2 * (a : ℝ) * (b : ℝ) ^ 2 + 23 * (a : ℝ) * (b : ℝ) + 53 * (a : ℝ) +
            3 * (b : ℝ) ^ 2 + 21 * (b : ℝ) + 24 := by
          dsimp only [P, Q]; push_cast; ring
        rw [hexp]; positivity
      have hKle : ((a + b + 5 : ℕ) : ℝ) ≤ ((a + b + 4 + c + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show a + b + 5 ≤ a + b + 4 + c + 1 by omega)
      exact le_trans hbase (mul_le_mul_of_nonneg_left hKle h3PQ)
    have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hQP : Q * (C0 + 3 * C1) ≤ 3 * (C0 + C1) * P := by
      have hC0 : 0 ≤ C0 := Nat.cast_nonneg _
      have h1 : 3 * (Q - P) * (((K + 1 : ℕ) : ℝ) * C1) ≤
          (3 * P - Q) * ((K + 1 : ℕ) : ℝ) * C0 := by
        rw [habs]
        have := mul_le_mul_of_nonneg_right hpoly hC0
        linarith
      nlinarith
    have hmul : Q * (C0 / P + S) * P ≤ Q * (C0 + 3 * C1) := by
      have heq' : Q * (C0 / P + S) * P = Q * (C0 + P * S) := by field_simp [ne_of_gt hPpos]
      rw [heq']
      exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [Q]; positivity)
    rw [hstep]
    exact le_of_mul_le_mul_right (le_trans hmul hQP) hPpos

private lemma sum_div' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, sum_mul]

private lemma harmonic_eq_sum_Icc' (m : ℕ) :
    (harmonic m : ℝ) = ∑ k ∈ Icc 1 m, (1 : ℝ) / (k : ℝ) := by
  unfold harmonic; push_cast
  exact sum_bij (fun i _ => i + 1)
    (fun i hi => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun k hk => ⟨k - 1, mem_range.mpr (by have := mem_Icc.mp hk; omega),
      by have := mem_Icc.mp hk; omega⟩)
    (fun i _ => by push_cast; rw [one_div])

private lemma harmonic_nonneg' (m : ℕ) : (0 : ℝ) ≤ (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc']; exact sum_nonneg fun _ _ => by positivity

private lemma sum_partial_frac_harmonic (n : ℕ) (hn : 2 ≤ n) :
    ∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / ((L : ℝ) * ((n - L : ℕ) : ℝ)) =
      2 * (harmonic (n - 1) : ℝ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpf : ∀ L ∈ Icc 1 (n - 1),
      (1 : ℝ) / ((L : ℝ) * ((n - L : ℕ) : ℝ)) =
        (1 / (n : ℝ)) * (1 / (L : ℝ) + 1 / ((n - L : ℕ) : ℝ)) := by
    intro L hL; obtain ⟨h1, h2⟩ := mem_Icc.mp hL
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have hR0 : ((n - L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L ≠ 0 by omega)
    have hadd : (L : ℝ) + ((n - L : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : L + (n - L) = n)
    field_simp [hn0, hL0, hR0]; linarith
  rw [sum_congr rfl hpf, ← mul_sum, sum_add_distrib]
  have hrefl : ∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / ((n - L : ℕ) : ℝ) =
      ∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / (L : ℝ) :=
    sum_bij (fun L _ => n - L)
      (fun L hL => by have := mem_Icc.mp hL; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
      (fun L hL => ⟨n - L, by have := mem_Icc.mp hL; exact mem_Icc.mpr ⟨by omega, by omega⟩,
        by have := mem_Icc.mp hL; omega⟩)
      (fun _ _ => rfl)
  have hharm : ∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / (L : ℝ) = (harmonic (n - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc']
  rw [hrefl, hharm]; ring

private lemma choose_two_le_mid {n L : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n - 2) :
    n.choose 2 ≤ n.choose L := by
  have hmono : ∀ k, 2 ≤ k → 2 * (k + 1) ≤ n + 1 → n.choose k ≤ n.choose (k + 1) := by
    intro k _ hkn
    have h := Nat.choose_succ_right_eq n k
    have hle : k + 1 ≤ n - k := by omega
    nlinarith [Nat.choose_pos (show k ≤ n by omega)]
  have hup : ∀ d, 2 * (2 + d) ≤ n + 1 → n.choose 2 ≤ n.choose (2 + d) := by
    intro d; induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd; exact le_trans (ih (by omega)) (hmono (2 + d) (by omega) (by omega))
  by_cases hhalf : 2 * L ≤ n + 1
  · simpa [show 2 + (L - 2) = L by omega] using hup (L - 2) (by omega)
  · rw [← Nat.choose_symm (by omega : L ≤ n)]
    simpa [show 2 + (n - L - 2) = n - L by omega] using hup (n - L - 2) (by omega)

private lemma sum_e1_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ L ∈ Icc 1 (n - 1),
      (((L - 1).factorial * (n - L - 1).factorial : ℕ) : ℝ) / (n.factorial : ℝ) ≤
      4 / (n : ℝ) ^ 2 := by
  have hterm : ∀ L ∈ Icc 1 (n - 1),
      (((L - 1).factorial * (n - L - 1).factorial : ℕ) : ℝ) / (n.factorial : ℝ) =
        1 / ((L : ℝ) * ((n - L : ℕ) : ℝ) * (n.choose L : ℝ)) := by
    intro L hL; obtain ⟨h1, h2⟩ := mem_Icc.mp hL
    have hfac : L.factorial * (n - L).factorial * n.choose L = n.factorial := by
      rw [mul_comm _ (n.choose L), ← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]
    have hLf : L.factorial = L * (L - 1).factorial := by
      cases L with | zero => omega | succ m => simp [Nat.factorial_succ]
    have hRf : (n - L).factorial = (n - L) * (n - L - 1).factorial := by
      obtain ⟨r, hr⟩ : ∃ r, n - L = r + 1 := ⟨n - L - 1, by omega⟩
      rw [hr]; simp [Nat.factorial_succ]
    have hnat : (n.factorial : ℝ) =
        (L : ℝ) * ((n - L : ℕ) : ℝ) * (n.choose L : ℝ) *
          (((L - 1).factorial * (n - L - 1).factorial : ℕ) : ℝ) := by
      rw [← hfac, hLf, hRf]; push_cast; ring
    have hpos : (0 : ℝ) < (((L - 1).factorial * (n - L - 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < (L : ℝ) * ((n - L : ℕ) : ℝ) * (n.choose L : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (Nat.choose_pos (by omega))
    rw [hnat]; field_simp [ne_of_gt hpos, ne_of_gt hpos2]
  rw [sum_congr rfl hterm]
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · norm_num [Nat.choose]
  · have he : Icc 1 2 = {1, 2} := by ext x; simp [mem_Icc]; omega
    rw [he]; norm_num [Nat.choose]
  · have hsplit : Icc 1 (n - 1) = insert 1 (insert (n - 1) (Icc 2 (n - 2))) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp [mem_Icc]; omega), sum_insert (by simp [mem_Icc]; omega)]
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hend1 : (1 : ℝ) / (((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * (n.choose 1 : ℝ)) ≤
        4 / (3 * (n : ℝ) ^ 2) := by
      rw [Nat.choose_one_right, Nat.cast_one, one_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have hend2 : (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - (n - 1) : ℕ) : ℝ) *
        (n.choose (n - 1) : ℝ)) ≤ 4 / (3 * (n : ℝ) ^ 2) := by
      have hsub : n - (n - 1) = 1 := by omega
      have hch1 : n.choose (n - 1) = n := by
        rw [← Nat.choose_symm (by omega : n - 1 ≤ n), hsub, Nat.choose_one_right]
      rw [hsub, hch1]
      simpa [mul_comm] using hend1
    have hmid : ∀ L ∈ Icc 2 (n - 2),
        (1 : ℝ) / ((L : ℝ) * ((n - L : ℕ) : ℝ) * (n.choose L : ℝ)) ≤
          1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
      intro L hL; obtain ⟨h1, h2⟩ := mem_Icc.mp hL
      have hprod : 2 * (n - 2) ≤ L * (n - L) := by
        have hnn : 0 ≤ (L - 2) * (n - 2 - L) := Nat.zero_le _
        zify [show 2 ≤ L by omega, show L ≤ n - 2 by omega, show L ≤ n by omega,
          show 2 ≤ n by omega] at hnn ⊢; nlinarith
      have hch : n.choose 2 ≤ n.choose L := choose_two_le_mid h1 h2
      have h2ch : n * (n - 1) ≤ 2 * n.choose L := by
        have hdesc : n * (n - 1) = 2 * n.choose 2 := by
          simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, mul_comm] using
            Nat.descFactorial_eq_factorial_mul_choose n 2
        omega
      have htot : n * (n - 1) * (n - 2) ≤ L * (n - L) * n.choose L := by nlinarith
      exact one_div_le_one_div_of_le
        (by exact_mod_cast (show 0 < n * (n - 1) * (n - 2) from
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))) (by exact_mod_cast htot)
    have hmid_sum : ∑ L ∈ Icc 2 (n - 2),
          (1 : ℝ) / ((L : ℝ) * ((n - L : ℕ) : ℝ) * (n.choose L : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
      refine le_trans (sum_le_sum hmid) ?_
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show n - 2 + 1 - 2 = n - 3 by omega,
        Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have hsum_c : (4 : ℝ) / (3 * (n : ℝ) ^ 2) + (4 / (3 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2) ≤
        4 / (n : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      rw [show (4 : ℝ) / (3 * (n : ℝ) ^ 2) + (4 / (3 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2) =
        (11 / 3) * (1 / (n : ℝ) ^ 2) by ring,
        show (4 : ℝ) / (n : ℝ) ^ 2 = 4 * (1 / (n : ℝ) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · suffices h : ∀ d : ℕ,
        ∑ k ∈ Icc 1 (d + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / ((d + 1 : ℕ) : ℝ) by
      have h1 := h (N - 1)
      rw [show N - 1 + 1 = N by omega] at h1
      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    intro d; induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 2)]
      have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((d + 1 : ℕ) : ℝ) - 1 / ((d + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2),
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith

private lemma sum_inv_rpow32_le_three (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · suffices h : ∀ d : ℕ,
        ∑ k ∈ Icc 1 (d + 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
          3 - 2 / Real.sqrt ((d + 1 : ℕ) : ℝ) by
      have h1 := h (N - 1)
      rw [show N - 1 + 1 = N by omega] at h1
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (N : ℝ) by positivity]
    intro d; induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 2)]
      set a := Real.sqrt ((d + 1 : ℕ) : ℝ)
      set b := Real.sqrt ((d + 2 : ℕ) : ℝ)
      have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (show d + 1 ≤ d + 2 by omega))
      have ha2 : a ^ 2 = ((d + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = ((d + 2 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      have hstep : (1 : ℝ) / (((d + 2 : ℕ) : ℝ) * b) ≤ 2 / a - 2 / b := by
        rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (b - a) * (b + a) = 1 := by
          have : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; push_cast; ring
          linarith
        have hle : a * (b + a) ≤ 2 * ((d + 2 : ℕ) : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hb)
        nlinarith [mul_pos hb (add_pos hb ha)]
      linarith

private lemma harmonic_sq_le_succ (m : ℕ) :
    (harmonic m : ℝ) ^ 2 ≤ (m : ℝ) + 1 := by
  suffices h : (harmonic m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) by
    have hnn : (0 : ℝ) ≤ (harmonic m : ℝ) := harmonic_nonneg' m
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity),
      mul_self_le_mul_self hnn h]
  induction m with
  | zero => simp
  | succ m ih =>
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with
      rfl | rfl | rfl | rfl | hm4
    · rw [harmonic_succ, harmonic_zero]; push_cast
      norm_num
    · rw [harmonic_succ, harmonic_succ, harmonic_zero]; push_cast
      refine le_trans (by norm_num : _ ≤ (3 / 2 : ℝ)) ?_
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    · rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]; push_cast
      refine le_trans (by norm_num : _ ≤ (11 / 6 : ℝ)) ?_
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 6)]; exact Real.sqrt_le_sqrt (by norm_num)
    · rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]; push_cast
      refine le_trans (by norm_num : _ ≤ (25 / 12 : ℝ)) ?_
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 12)]; exact Real.sqrt_le_sqrt (by norm_num)
    · rw [harmonic_succ]; push_cast
      set a := Real.sqrt ((m : ℝ) + 1)
      set b := Real.sqrt ((m : ℝ) + 1 + 1)
      have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have ha2 : a ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = (m : ℝ) + 2 := by
        dsimp [b]; rw [Real.sq_sqrt (by positivity)]; ring
      have hm4r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hsum_le : a + b ≤ (m : ℝ) + 1 := by
        have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
        have h2b : (2 * b) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ b - a := by
        have hdiff : (b - a) * (a + b) = 1 := by nlinarith
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      linarith

private lemma harmonic_cube_le_four (m : ℕ) :
    (harmonic m : ℝ) ^ 3 ≤ 4 * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | rfl | hm3
    · rw [harmonic_succ, harmonic_zero]; norm_num
    · rw [harmonic_succ, harmonic_succ, harmonic_zero]; norm_num
    · rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]; norm_num
    · rw [harmonic_succ]; push_cast
      set H : ℝ := (harmonic m : ℝ)
      set x : ℝ := (m : ℝ) + 1
      have hH0 : 0 ≤ H := harmonic_nonneg' m
      have hx4 : 4 ≤ x := by
        have h3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm3
        linarith [show x = (m : ℝ) + 1 from rfl]
      have hH2 : H ^ 2 ≤ x := harmonic_sq_le_succ m
      have hHx : H ≤ x := by nlinarith
      have ht1 : 3 * H ^ 2 * x⁻¹ ≤ 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
      have ht2 : 3 * H * (x⁻¹) ^ 2 ≤ 3 / 4 := by
        have h1 : 3 * H / x ^ 2 ≤ 3 * x / x ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 : 3 * x / x ^ 2 = 3 / x := by field_simp
        have h3 : 3 / x ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        rw [h2] at h1
        simpa [div_eq_mul_inv, inv_pow] using le_trans h1 h3
      have ht3 : (x⁻¹) ^ 3 ≤ 1 / 4 := by
        have h1 : (1 : ℝ) / x ^ 3 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg x]
        simpa [one_div, inv_pow] using h1
      have hexp : (H + x⁻¹) ^ 3 =
          H ^ 3 + 3 * H ^ 2 * x⁻¹ + 3 * H * (x⁻¹) ^ 2 + (x⁻¹) ^ 3 := by ring
      change (H + x⁻¹) ^ 3 ≤ 4 * (x + 1); linarith

private lemma cross_sum_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * ((n - L1 : ℕ) : ℝ) *
        (L2 : ℝ) * ((n - L2 : ℕ) : ℝ)) ≤
      36 / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h32 : ∑ a ∈ Icc 1 (n - 1), ∑ m ∈ Icc 1 (n - 1),
      (1 : ℝ) / ((m : ℝ) * (a : ℝ) * ((a + m : ℕ) : ℝ)) ≤ 9 / 2 := by
    have hpt : ∀ a ∈ Icc 1 (n - 1), ∀ m ∈ Icc 1 (n - 1),
        (1 : ℝ) / ((m : ℝ) * (a : ℝ) * ((a + m : ℕ) : ℝ)) ≤
          (1 / 2) * ((1 / ((a : ℝ) * Real.sqrt (a : ℝ))) *
            (1 / ((m : ℝ) * Real.sqrt (m : ℝ)))) := by
      intro a ha m hm
      have hap : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
      have hmp : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
      have hsap : 0 < Real.sqrt a := Real.sqrt_pos.mpr hap
      have hsmp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmp
      have ham : 2 * (Real.sqrt a * Real.sqrt m) ≤ ((a + m : ℕ) : ℝ) := by
        have hsq := sq_nonneg (Real.sqrt a - Real.sqrt m)
        have ha2 := Real.sq_sqrt (le_of_lt hap)
        have hm2 := Real.sq_sqrt (le_of_lt hmp)
        push_cast; nlinarith
      have hden : 2 * ((a : ℝ) * Real.sqrt a * ((m : ℝ) * Real.sqrt m)) ≤
          (m : ℝ) * (a : ℝ) * ((a + m : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left ham
          (show (0 : ℝ) ≤ (m : ℝ) * (a : ℝ) by positivity)
        linarith
      refine le_trans (one_div_le_one_div_of_le (by positivity) hden) (le_of_eq ?_)
      field_simp
    refine le_trans (sum_le_sum fun a ha => sum_le_sum (hpt a ha)) ?_
    simp only [← mul_sum]
    rw [← sum_mul, ← sq]
    have hs := sum_inv_rpow32_le_three (n - 1)
    have hnn : 0 ≤ ∑ a ∈ Icc 1 (n - 1), (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) :=
      sum_nonneg fun _ _ => by positivity
    nlinarith
  have h1 : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * (L2 : ℝ)) ≤ 9 / 2 := by
    refine le_trans (sum_le_sum fun L1 hL1 => ?_) h32
    have hsub : ∑ L2 ∈ Icc (L1 + 2) (n - 1),
          (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * (L2 : ℝ)) =
        ∑ m ∈ Icc 1 (n - 1 - (L1 + 1)),
          (1 : ℝ) / ((m : ℝ) * (L1 : ℝ) * ((L1 + 1 + m : ℕ) : ℝ)) :=
      sum_bij (fun L2 _ => L2 - L1 - 1)
        (fun L2 h => by have := mem_Icc.mp h; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
        (fun m hm => ⟨L1 + 1 + m,
          by have := mem_Icc.mp hm; exact mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun L2 h => by
          have := mem_Icc.mp h; rw [show L1 + 1 + (L2 - L1 - 1) = L2 by omega])
    rw [hsub]
    refine le_trans (sum_le_sum fun m hm => ?_)
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
        fun _ _ _ => by positivity)
    have hm1 := (mem_Icc.mp hm).1; have hL1p := (mem_Icc.mp hL1).1
    exact one_div_le_one_div_of_le
      (by exact_mod_cast (show 0 < m * L1 * (L1 + m) from
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
      (by exact_mod_cast (show m * L1 * (L1 + m) ≤ m * L1 * (L1 + 1 + m) by nlinarith))
  have h2 : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) *
        ((n - L2 : ℕ) : ℝ)) ≤ 9 / 2 := by
    have hsym : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
          (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) *
            ((n - L2 : ℕ) : ℝ)) =
        ∑ A1 ∈ Icc 1 (n - 1), ∑ A2 ∈ Icc (A1 + 2) (n - 1),
          (1 : ℝ) / (((A2 - A1 - 1 : ℕ) : ℝ) * (A1 : ℝ) * (A2 : ℝ)) := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij (fun p _ => (⟨n - p.2, n - p.1⟩ : (_ : ℕ) × ℕ))
        (fun p hp => by
          obtain ⟨a, b⟩ := mem_sigma.mp hp; have := mem_Icc.mp a; have := mem_Icc.mp b
          exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
        (fun p1 hp1 p2 hp2 h => by
          obtain ⟨a1, b1⟩ := mem_sigma.mp hp1; obtain ⟨a2, b2⟩ := mem_sigma.mp hp2
          have := mem_Icc.mp a1; have := mem_Icc.mp b1
          have := mem_Icc.mp a2; have := mem_Icc.mp b2
          have e1 : n - p1.2 = n - p2.2 := congrArg Sigma.fst h
          have e2 : n - p1.1 = n - p2.1 := congrArg (fun q : Σ _ : ℕ, ℕ => q.2) h
          exact Sigma.ext (by have := mem_Icc.mp a1; have := mem_Icc.mp a2; omega)
            (heq_of_eq (by have := mem_Icc.mp b1; have := mem_Icc.mp b2; omega)))
        (fun q hq => by
          obtain ⟨a, b⟩ := mem_sigma.mp hq
          have ha := mem_Icc.mp a; have hb := mem_Icc.mp b
          exact ⟨⟨n - q.2, n - q.1⟩, mem_sigma.mpr
            ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
              mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩,
            Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))⟩)
        (fun p hp => by
          obtain ⟨a, b⟩ := mem_sigma.mp hp; have := mem_Icc.mp a; have := mem_Icc.mp b
          dsimp only; rw [show n - p.1 - (n - p.2) - 1 = p.2 - p.1 - 1 by omega]; ring)
    rw [hsym]; exact h1
  have h3 : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ)) ≤ 9 := by
    have hpt : ∀ L1 ∈ Icc 1 (n - 1), ∀ L2 ∈ Icc (L1 + 2) (n - 1),
        (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ)) ≤
          1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * (L2 : ℝ)) +
          1 / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * ((n - L2 : ℕ) : ℝ)) := by
      intro L1 hL1 L2 hL2
      have := mem_Icc.mp hL1; have := mem_Icc.mp hL2
      have nn1 : (0 : ℝ) ≤ 1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * (L2 : ℝ)) :=
        by positivity
      have nn2 : (0 : ℝ) ≤ 1 / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) *
        ((n - L2 : ℕ) : ℝ)) := by positivity
      rcases le_or_gt L1 (n - L1) with h | h
      · have hd : (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ)) ≤
            1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * (L2 : ℝ)) :=
          one_div_le_one_div_of_le
            (by exact_mod_cast (show 0 < (L2 - L1 - 1) * L1 * L2 from
              Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
            (by exact_mod_cast Nat.mul_le_mul_right L2 (Nat.mul_le_mul_left _ h))
        linarith
      · have hd : (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ)) ≤
            1 / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * ((n - L2 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le
            (by exact_mod_cast (show 0 < (L2 - L1 - 1) * (n - L1) * (n - L2) from
              Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
            (by exact_mod_cast Nat.mul_le_mul_left ((L2 - L1 - 1) * (n - L1)) (by omega))
        linarith
    refine le_trans (sum_le_sum fun L1 hL1 => sum_le_sum (hpt L1 hL1)) ?_
    simp only [sum_add_distrib]; linarith
  have h4 : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * ((n - L2 : ℕ) : ℝ)) ≤ 18 := by
    rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with hn3 | hn4
    · have hempty : ∀ L1 ∈ Icc 1 (n - 1), Icc (L1 + 2) (n - 1) = ∅ := fun L1 hL1 => by
        rw [Icc_eq_empty_iff]; have := mem_Icc.mp hL1; omega
      rw [sum_congr rfl fun L1 h => by rw [hempty L1 h, sum_empty], sum_const_zero]
      norm_num
    · have hmax3 : ∀ L1 ∈ Icc 1 (n - 1), ∀ L2 ∈ Icc (L1 + 2) (n - 1),
          (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * ((n - L2 : ℕ) : ℝ)) ≤
            (6 / (n : ℝ)) *
              (1 / ((L1 : ℝ) * ((n - L2 : ℕ) : ℝ)) +
               1 / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L2 : ℕ) : ℝ)) +
               1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ))) := by
        intro L1 hL1 L2 hL2
        have := mem_Icc.mp hL1; have := mem_Icc.mp hL2
        set m := L2 - L1 - 1; set r := n - L2
        have hn6 : (n : ℝ) / 6 ≤ ((n - 1 : ℕ) : ℝ) / 3 := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num),
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
          linarith
        have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hlp : (0 : ℝ) < L1 := by exact_mod_cast (show 0 < L1 by omega)
        have hrp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        have h3c : n - 1 ≤ 3 * m ∨ n - 1 ≤ 3 * L1 ∨ n - 1 ≤ 3 * r := by omega
        have c6 : (0 : ℝ) ≤ 6 / (n : ℝ) := by positivity
        rcases h3c with hm | hl | hr
        · have hge : (n : ℝ) / 6 ≤ (m : ℝ) := le_trans hn6 (by
            rw [div_le_iff₀ (by norm_num)]
            have : ((n - 1 : ℕ) : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by exact_mod_cast hm
            push_cast at this; linarith)
          have hd := one_div_le_one_div_of_le
            (show 0 < (n : ℝ) / 6 * ((L1 : ℝ) * (r : ℝ)) by positivity)
            (mul_le_mul_of_nonneg_right hge (by positivity))
          have h1' : (1 : ℝ) / ((m : ℝ) * (L1 : ℝ) * (r : ℝ)) ≤
              (6 / (n : ℝ)) * (1 / ((L1 : ℝ) * (r : ℝ))) :=
            le_trans (by convert hd using 2; ring) (le_of_eq (by field_simp))
          linarith [mul_nonneg c6 (show (0 : ℝ) ≤ 1 / ((m : ℝ) * (r : ℝ)) by positivity),
            mul_nonneg c6 (show (0 : ℝ) ≤ 1 / ((m : ℝ) * (L1 : ℝ)) by positivity)]
        · have hge : (n : ℝ) / 6 ≤ (L1 : ℝ) := le_trans hn6
            (by
              rw [div_le_iff₀ (by norm_num)]
              have : ((n - 1 : ℕ) : ℝ) ≤ ((3 * L1 : ℕ) : ℝ) := by exact_mod_cast hl
              push_cast at this; linarith)
          have hd := one_div_le_one_div_of_le
            (show 0 < (n : ℝ) / 6 * ((m : ℝ) * (r : ℝ)) by positivity)
            (mul_le_mul_of_nonneg_right hge (by positivity))
          have h1' : (1 : ℝ) / ((m : ℝ) * (L1 : ℝ) * (r : ℝ)) ≤
              (6 / (n : ℝ)) * (1 / ((m : ℝ) * (r : ℝ))) :=
            le_trans (by convert hd using 2; ring) (le_of_eq (by field_simp))
          linarith [mul_nonneg c6 (show (0 : ℝ) ≤ 1 / ((L1 : ℝ) * (r : ℝ)) by positivity),
            mul_nonneg c6 (show (0 : ℝ) ≤ 1 / ((m : ℝ) * (L1 : ℝ)) by positivity)]
        · have hge : (n : ℝ) / 6 ≤ (r : ℝ) := le_trans hn6
            (by
              rw [div_le_iff₀ (by norm_num)]
              have : ((n - 1 : ℕ) : ℝ) ≤ ((3 * r : ℕ) : ℝ) := by exact_mod_cast hr
              push_cast at this; linarith)
          have hd := one_div_le_one_div_of_le
            (show 0 < (n : ℝ) / 6 * ((m : ℝ) * (L1 : ℝ)) by positivity)
            (mul_le_mul_of_nonneg_right hge (by positivity))
          have h1' : (1 : ℝ) / ((m : ℝ) * (L1 : ℝ) * (r : ℝ)) ≤
              (6 / (n : ℝ)) * (1 / ((m : ℝ) * (L1 : ℝ))) :=
            le_trans (by convert hd using 2; ring) (le_of_eq (by field_simp))
          linarith [mul_nonneg c6 (show (0 : ℝ) ≤ 1 / ((L1 : ℝ) * (r : ℝ)) by positivity),
            mul_nonneg c6 (show (0 : ℝ) ≤ 1 / ((m : ℝ) * (r : ℝ)) by positivity)]
      have hH2 : (harmonic (n - 1) : ℝ) ^ 2 ≤ (n : ℝ) := by
        have := harmonic_sq_le_succ (n - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at this
      have hharm : ∑ k ∈ Icc 1 (n - 1), (1 : ℝ) / (k : ℝ) = (harmonic (n - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc']
      let S := (Icc 1 (n - 1)).biUnion fun L1 =>
        (Icc (L1 + 2) (n - 1)).image fun L2 => (L1, L2)
      have hpair_H : ∀ (f g : ℕ × ℕ → ℕ),
          (∀ p ∈ S, f p ∈ Icc 1 (n - 1) ∧ g p ∈ Icc 1 (n - 1)) →
          Set.InjOn (fun p => (f p, g p)) (S : Set (ℕ × ℕ)) →
          ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
            (1 : ℝ) / ((f (L1, L2) : ℝ) * (g (L1, L2) : ℝ)) ≤
            (harmonic (n - 1) : ℝ) ^ 2 := by
        intro f g hfg hinj
        have hsb : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
              (1 : ℝ) / ((f (L1, L2) : ℝ) * (g (L1, L2) : ℝ)) =
            ∑ p ∈ S, (1 : ℝ) / ((f p : ℝ) * (g p : ℝ)) := by
          dsimp only [S]; rw [sum_biUnion]
          · exact sum_congr rfl fun _ _ => by
              rw [sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
          · intro a _ b _ hne; simp only [disjoint_left, mem_image]
            rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm
        rw [hsb, ← sum_image (f := fun q : ℕ × ℕ => (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) hinj]
        refine le_trans (sum_le_sum_of_subset_of_nonneg
          (s := S.image fun p => (f p, g p)) (t := Icc 1 (n - 1) ×ˢ Icc 1 (n - 1))
          (fun q hq => by
            rcases mem_image.mp hq with ⟨p, hp, rfl⟩
            exact mem_product.mpr (hfg p hp))
          fun _ _ _ => by positivity) (le_of_eq ?_)
        rw [sum_product]
        have hrow : ∀ a ∈ Icc 1 (n - 1), ∑ b ∈ Icc 1 (n - 1), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) =
            (1 / (a : ℝ)) * (harmonic (n - 1) : ℝ) := fun a _ => by
          rw [← hharm, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [sum_congr rfl hrow, ← sum_mul, hharm, sq]
      have hs1 := hpair_H (fun p => p.1) (fun p => n - p.2)
        (fun p hp => by
          rcases mem_biUnion.mp hp with ⟨_, a, ha⟩; rcases mem_image.mp ha with ⟨_, b, rfl⟩
          have := mem_Icc.mp a; have := mem_Icc.mp b
          exact ⟨a, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun p1 hp1 p2 hp2 h => by
          rcases mem_biUnion.mp hp1 with ⟨_, _, ha⟩; rcases mem_image.mp ha with ⟨_, ha2, rfl⟩
          rcases mem_biUnion.mp hp2 with ⟨_, _, hb⟩; rcases mem_image.mp hb with ⟨_, hb2, rfl⟩
          have := mem_Icc.mp ha2; have := mem_Icc.mp hb2
          obtain ⟨e1, e2⟩ := Prod.mk.inj h; dsimp at e1 e2; exact Prod.ext e1 (by omega))
      have hs2 := hpair_H (fun p => p.2 - p.1 - 1) (fun p => n - p.2)
        (fun p hp => by
          rcases mem_biUnion.mp hp with ⟨_, a, ha⟩; rcases mem_image.mp ha with ⟨_, b, rfl⟩
          have := mem_Icc.mp a; have := mem_Icc.mp b
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun p1 hp1 p2 hp2 h => by
          rcases mem_biUnion.mp hp1 with ⟨_, a1, ha⟩; rcases mem_image.mp ha with ⟨_, ha2, rfl⟩
          rcases mem_biUnion.mp hp2 with ⟨_, b1, hb⟩; rcases mem_image.mp hb with ⟨_, hb2, rfl⟩
          have := mem_Icc.mp a1; have := mem_Icc.mp ha2
          have := mem_Icc.mp b1; have := mem_Icc.mp hb2
          obtain ⟨e1, e2⟩ := Prod.mk.inj h; dsimp at e1 e2; exact Prod.ext (by omega) (by omega))
      have hs3 := hpair_H (fun p => p.2 - p.1 - 1) (fun p => p.1)
        (fun p hp => by
          rcases mem_biUnion.mp hp with ⟨_, a, ha⟩; rcases mem_image.mp ha with ⟨_, b, rfl⟩
          have := mem_Icc.mp a; have := mem_Icc.mp b
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, a⟩)
        (fun p1 hp1 p2 hp2 h => by
          rcases mem_biUnion.mp hp1 with ⟨_, a1, ha⟩; rcases mem_image.mp ha with ⟨_, ha2, rfl⟩
          rcases mem_biUnion.mp hp2 with ⟨_, b1, hb⟩; rcases mem_image.mp hb with ⟨_, hb2, rfl⟩
          have := mem_Icc.mp a1; have := mem_Icc.mp ha2
          have := mem_Icc.mp b1; have := mem_Icc.mp hb2
          obtain ⟨e1, e2⟩ := Prod.mk.inj h; dsimp at e1 e2; exact Prod.ext e2 (by omega))
      refine le_trans (sum_le_sum fun L1 hL1 => sum_le_sum (hmax3 L1 hL1)) ?_
      simp only [← mul_sum, sum_add_distrib]
      have hsum3 := mul_le_mul_of_nonneg_left (by linarith [hs1, hs2, hs3] :
        (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
            (1 : ℝ) / ((x : ℝ) * ((n - y : ℕ) : ℝ))) +
          (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
            (1 : ℝ) / (((y - x - 1 : ℕ) : ℝ) * ((n - y : ℕ) : ℝ))) +
          (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
            (1 : ℝ) / (((y - x - 1 : ℕ) : ℝ) * (x : ℝ))) ≤
          3 * (harmonic (n - 1) : ℝ) ^ 2) (show (0 : ℝ) ≤ 6 / (n : ℝ) by positivity)
      have htot : (6 / (n : ℝ)) * (3 * (harmonic (n - 1) : ℝ) ^ 2) ≤ 18 := by
        rw [div_mul_eq_mul_div,
          div_le_iff₀ (by exact_mod_cast (show 0 < n by omega))]; linarith
      exact le_trans (by simpa [add_assoc] using hsum3) htot
  have hdecomp : ∀ L1 ∈ Icc 1 (n - 1), ∀ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * ((n - L1 : ℕ) : ℝ) *
        (L2 : ℝ) * ((n - L2 : ℕ) : ℝ)) =
      (1 / (n : ℝ) ^ 2) *
        (1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * (L2 : ℝ)) +
         1 / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * ((n - L2 : ℕ) : ℝ)) +
         1 / (((L2 - L1 - 1 : ℕ) : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ)) +
         1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * ((n - L2 : ℕ) : ℝ))) := by
    intro L1 hL1 L2 hL2
    have := mem_Icc.mp hL1; have := mem_Icc.mp hL2
    have hm0 : ((L2 - L1 - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show L2 - L1 - 1 ≠ 0 by omega)
    have hl10 : (L1 : ℝ) ≠ 0 := by exact_mod_cast (show L1 ≠ 0 by omega)
    have hr10 : ((n - L1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L1 ≠ 0 by omega)
    have hl20 : (L2 : ℝ) ≠ 0 := by exact_mod_cast (show L2 ≠ 0 by omega)
    have hr20 : ((n - L2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L2 ≠ 0 by omega)
    have s1 : (L1 : ℝ) + ((n - L1 : ℕ) : ℝ) = n := by
      exact_mod_cast (by omega : L1 + (n - L1) = n)
    have s2 : (L2 : ℝ) + ((n - L2 : ℕ) : ℝ) = n := by
      exact_mod_cast (by omega : L2 + (n - L2) = n)
    field_simp [hn0, hm0, hl10, hr10, hl20, hr20]; nlinarith
  rw [sum_congr rfl fun L1 hL1 => sum_congr rfl (hdecomp L1 hL1)]
  simp only [← mul_sum, sum_add_distrib]
  have hbd := mul_le_mul_of_nonneg_left (by linarith [h1, h2, h3, h4] :
    (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
        (1 : ℝ) / (((y - x - 1 : ℕ) : ℝ) * (x : ℝ) * (y : ℝ))) +
      (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
        (1 : ℝ) / (((y - x - 1 : ℕ) : ℝ) * ((n - x : ℕ) : ℝ) * ((n - y : ℕ) : ℝ))) +
      (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
        (1 : ℝ) / (((y - x - 1 : ℕ) : ℝ) * ((n - x : ℕ) : ℝ) * (y : ℝ))) +
      (∑ x ∈ Icc 1 (n - 1), ∑ y ∈ Icc (x + 2) (n - 1),
        (1 : ℝ) / (((y - x - 1 : ℕ) : ℝ) * (x : ℝ) * ((n - y : ℕ) : ℝ))) ≤ 36)
    (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity)
  linarith [show (1 : ℝ) / (n : ℝ) ^ 2 * 36 = 36 / (n : ℝ) ^ 2 by ring]

private lemma event60_triple_prob_le {n L1 L2 L3 : ℕ}
    (hL1 : L1 ∈ Icc 1 (n - 1)) (hL2 : L2 ∈ Icc (L1 + 2) (n - 1))
    (hL3 : L3 ∈ Icc (L2 + 2) (n - 1)) :
    (((event60 n (L1 - 1)) ∩
      (event60 n (L2 - 1)) ∩
      (event60 n (L3 - 1))).card : ℝ) /
      (n.factorial : ℝ) ≤
      6 / ((L1 : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ) * ((n - L2 : ℕ) : ℝ) *
        (L3 : ℝ) * ((n - L3 : ℕ) : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hchoose_fac : ∀ a b : ℕ, b ≤ a →
      (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
    intro a b hba
    rw [eq_div_iff (by exact_mod_cast
      (Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b))).ne')]
    have h := Nat.choose_mul_factorial_mul_factorial hba; rw [mul_assoc] at h; exact_mod_cast h
  have hfac_split : ∀ k : ℕ, 1 ≤ k →
      (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    intro k hk; cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  have a1 := mem_Icc.mp hL1; have a2 := mem_Icc.mp hL2; have a3 := mem_Icc.mp hL3
  set M1 := L2 - L1; set M2 := L3 - L2; set R3 := n - L3
  have hle_c : (((event60 n (L1 - 1)) ∩
    (event60 n (L2 - 1)) ∩
      (event60 n (L3 - 1))).card : ℝ) /
        (n.factorial : ℝ) ≤
      (((L1 - 1).factorial : ℝ) * ((R3 - 1).factorial : ℝ) / (n.factorial : ℝ)) *
      ∑ u1 ∈ Icc 1 L1, (((L3 - u1 - 1).factorial : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L1 - u1 + 1).factorial : ℝ))) *
        ∑ v2 ∈ Icc (L3 + 1) n,
          ((v2 - u1 - 1).choose (L3 - u1 - 1) : ℝ) / ((v2 - L2 - 1 : ℕ) : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (event60_triple_le a1.1 a2.1 a3.1 a3.2)) (le_of_lt hfac_pos))
      (le_of_eq ?_)
    push_cast
    have hid : ∀ u1 ∈ Icc 1 L1, ∀ v2 ∈ Icc (L3 + 1) n,
        ((M1 - 2).factorial : ℝ) * ((M2 - 2).factorial : ℝ) *
          (((v2 - u1 - 1).choose (L2 - u1) : ℝ) *
           ((L2 - u1 - 1).choose (M1 - 2) : ℝ) *
           ((v2 - L2 - 2).choose (M2 - 2) : ℝ)) =
        (((L3 - u1 - 1).factorial : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L1 - u1 + 1).factorial : ℝ))) *
          (((v2 - u1 - 1).choose (L3 - u1 - 1) : ℝ) / ((v2 - L2 - 1 : ℕ) : ℝ)) := by
      intro u1 hu1 v2 hv2
      have := mem_Icc.mp hu1; have := mem_Icc.mp hv2
      rw [hchoose_fac (v2 - u1 - 1) (L2 - u1) (by omega),
        hchoose_fac (L2 - u1 - 1) (M1 - 2) (by omega),
        hchoose_fac (v2 - L2 - 2) (M2 - 2) (by omega),
        hchoose_fac (v2 - u1 - 1) (L3 - u1 - 1) (by omega),
        show v2 - u1 - 1 - (L2 - u1) = v2 - L2 - 1 by omega,
        show L2 - u1 - 1 - (M1 - 2) = L1 - u1 + 1 by omega,
        show v2 - L2 - 2 - (M2 - 2) = v2 - L3 by omega,
        show v2 - u1 - 1 - (L3 - u1 - 1) = v2 - L3 by omega,
        hfac_split (L2 - u1) (by omega), hfac_split (v2 - L2 - 1) (by omega)]
      have z1 : ((M1 - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z2 : ((M2 - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z3 : ((L2 - u1 - 1).factorial : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.factorial_pos _).ne'
      have z4 : ((v2 - L2 - 2).factorial : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.factorial_pos _).ne'
      have z5 : ((L1 - u1 + 1).factorial : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.factorial_pos _).ne'
      have z6 : ((v2 - L3).factorial : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.factorial_pos _).ne'
      have z7 : ((L3 - u1 - 1).factorial : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.factorial_pos _).ne'
      have z8 : ((L2 - u1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show L2 - u1 ≠ 0 by omega)
      have z9 : ((v2 - L2 - 1 : ℕ) : ℝ) ≠ 0 :=
        by exact_mod_cast (show v2 - L2 - 1 ≠ 0 by omega)
      field_simp [z1, z2, z3, z4, z5, z6, z7, z8, z9]
      rw [show v2 - L2 - 1 - 1 = v2 - L2 - 2 by omega]
    have hrew : ((M1 - 2).factorial : ℝ) * ((M2 - 2).factorial : ℝ) *
        (∑ u1 ∈ Icc 1 L1, ∑ v2 ∈ Icc (L3 + 1) n,
          ((v2 - u1 - 1).choose (L2 - u1) : ℝ) *
            ((L2 - u1 - 1).choose (M1 - 2) : ℝ) *
            ((v2 - L2 - 2).choose (M2 - 2) : ℝ)) =
        ∑ u1 ∈ Icc 1 L1, (((L3 - u1 - 1).factorial : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L1 - u1 + 1).factorial : ℝ))) *
          ∑ v2 ∈ Icc (L3 + 1) n,
            ((v2 - u1 - 1).choose (L3 - u1 - 1) : ℝ) / ((v2 - L2 - 1 : ℕ) : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun u1 hu1 => ?_
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun v2 hv2 => hid u1 hu1 v2 hv2
    rw [← hrew]; ring
  have hv_bound : ∀ u1 ∈ Icc 1 L1,
      ∑ v2 ∈ Icc (L3 + 1) n,
        ((v2 - u1 - 1).choose (L3 - u1 - 1) : ℝ) / ((v2 - L2 - 1 : ℕ) : ℝ) ≤
      2 * ((n - u1).choose (L3 - u1) : ℝ) / ((n - L2 : ℕ) : ℝ) := by
    intro u1 hu1; have := mem_Icc.mp hu1
    have hpas := pascal_weighted_single (M := M2) (K := L3 - u1 - 1)
      (by omega) (by omega) R3
    have hbij : ∑ w ∈ Icc 1 R3,
          ((R3 + (L3 - u1 - 1) + 1 - w).choose (L3 - u1 - 1) : ℝ) /
            ((R3 + M2 - w : ℕ) : ℝ) =
        ∑ v2 ∈ Icc (L3 + 1) n,
          ((v2 - u1 - 1).choose (L3 - u1 - 1) : ℝ) / ((v2 - L2 - 1 : ℕ) : ℝ) :=
      sum_bij (fun w _ => n + 1 - w)
        (fun w hw => by have := mem_Icc.mp hw; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
        (fun v2 hv2 => ⟨n + 1 - v2,
          by have := mem_Icc.mp hv2; exact mem_Icc.mpr ⟨by omega, by omega⟩,
          by have := mem_Icc.mp hv2; omega⟩)
        (fun w hw => by
          have := mem_Icc.mp hw
          rw [show R3 + (L3 - u1 - 1) + 1 - w = n + 1 - w - u1 - 1 by omega,
            show R3 + M2 - w = n + 1 - w - L2 - 1 by omega])
    rw [hbij, show R3 + (L3 - u1 - 1) + 1 = n - u1 by omega,
      show L3 - u1 - 1 + 1 = L3 - u1 by omega, show R3 + M2 = n - L2 by omega] at hpas
    have hM2_le : (M2 : ℝ) ≤ 2 * ((M2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show M2 ≤ 2 * (M2 - 1) by omega)
    have hpos : (0 : ℝ) < ((M2 - 1 : ℕ) : ℝ) :=
      by exact_mod_cast (show 0 < M2 - 1 by omega)
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < n - L2 by omega))]
    nlinarith [mul_le_mul_of_nonneg_right hM2_le
      (Nat.cast_nonneg ((n - u1).choose (L3 - u1)))]
  have hu_id : ∀ u1 ∈ Icc 1 L1,
      (((L3 - u1 - 1).factorial : ℝ) /
        (((L2 - u1 : ℕ) : ℝ) * ((L1 - u1 + 1).factorial : ℝ))) *
        (2 * ((n - u1).choose (L3 - u1) : ℝ) / ((n - L2 : ℕ) : ℝ)) =
      (2 * ((n - L1 - 1).factorial : ℝ) / (((n - L2 : ℕ) : ℝ) * (R3.factorial : ℝ))) *
        (((n - u1).choose (n - L1 - 1) : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L3 - u1 : ℕ) : ℝ))) := by
    intro u1 hu1; have := mem_Icc.mp hu1
    rw [hchoose_fac (n - u1) (L3 - u1) (by omega),
      hchoose_fac (n - u1) (n - L1 - 1) (by omega),
      show n - u1 - (L3 - u1) = R3 by omega,
      show n - u1 - (n - L1 - 1) = L1 - u1 + 1 by omega,
      hfac_split (L3 - u1) (by omega)]
    have z1 : ((L3 - u1 - 1).factorial : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.factorial_pos _).ne'
    have z2 : ((L1 - u1 + 1).factorial : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.factorial_pos _).ne'
    have z3 : (R3.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have z4 : ((n - L1 - 1).factorial : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.factorial_pos _).ne'
    have z5 : ((L2 - u1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show L2 - u1 ≠ 0 by omega)
    have z6 : ((L3 - u1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show L3 - u1 ≠ 0 by omega)
    have z7 : ((n - L2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L2 ≠ 0 by omega)
    field_simp [z1, z2, z3, z4, z5, z6, z7]
  have hu_bound : ∑ u1 ∈ Icc 1 L1,
        ((n - u1).choose (n - L1 - 1) : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L3 - u1 : ℕ) : ℝ)) ≤
      3 * (n.choose (n - L1) : ℝ) / ((L2 : ℝ) * (L3 : ℝ)) := by
    have hpas := pascal_weighted_double (M1 := M1) (M2 := M2) (K := n - L1 - 1)
      (by omega) (by omega) (by omega) L1
    have hrew : ∑ u ∈ Icc 1 L1,
          ((L1 + (n - L1 - 1) + 1 - u).choose (n - L1 - 1) : ℝ) /
            (((L1 + M1 - u : ℕ) : ℝ) * ((L1 + M1 + M2 - u : ℕ) : ℝ)) =
        ∑ u1 ∈ Icc 1 L1, ((n - u1).choose (n - L1 - 1) : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L3 - u1 : ℕ) : ℝ)) :=
      sum_congr rfl fun u _ => by
        rw [show L1 + (n - L1 - 1) + 1 - u = n - u by omega,
          show L1 + M1 = L2 by omega, show L2 + M2 = L3 by omega]
    rw [hrew, show L1 + (n - L1 - 1) + 1 = n by omega,
      show n - L1 - 1 + 1 = n - L1 by omega, show L1 + M1 = L2 by omega,
      show L2 + M2 = L3 by omega] at hpas
    rw [le_div_iff₀ (mul_pos (by exact_mod_cast (show 0 < L2 by omega))
      (by exact_mod_cast (show 0 < L3 by omega)))]; linarith
  have hstep1 : ∑ u1 ∈ Icc 1 L1, (((L3 - u1 - 1).factorial : ℝ) /
          (((L2 - u1 : ℕ) : ℝ) * ((L1 - u1 + 1).factorial : ℝ))) *
        ∑ v2 ∈ Icc (L3 + 1) n,
          ((v2 - u1 - 1).choose (L3 - u1 - 1) : ℝ) / ((v2 - L2 - 1 : ℕ) : ℝ) ≤
      (2 * ((n - L1 - 1).factorial : ℝ) / (((n - L2 : ℕ) : ℝ) * (R3.factorial : ℝ))) *
        (3 * (n.choose (n - L1) : ℝ) / ((L2 : ℝ) * (L3 : ℝ))) := by
    refine le_trans (sum_le_sum fun u1 hu1 =>
      le_trans (mul_le_mul_of_nonneg_left (hv_bound u1 hu1) (by positivity))
        (le_of_eq (hu_id u1 hu1))) ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hu_bound (by positivity)
  refine le_trans hle_c (le_trans (mul_le_mul_of_nonneg_left hstep1 (by positivity))
    (le_of_eq ?_))
  rw [hchoose_fac n (n - L1) (by omega), show n - (n - L1) = L1 by omega,
    hfac_split L1 a1.1, hfac_split (n - L1) (by omega), hfac_split R3 (by omega)]
  have y1 : (L1 : ℝ) ≠ 0 := by exact_mod_cast (show L1 ≠ 0 by omega)
  have y2 : ((n - L1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L1 ≠ 0 by omega)
  have y3 : (L2 : ℝ) ≠ 0 := by exact_mod_cast (show L2 ≠ 0 by omega)
  have y4 : ((n - L2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L2 ≠ 0 by omega)
  have y5 : (L3 : ℝ) ≠ 0 := by exact_mod_cast (show L3 ≠ 0 by omega)
  have y6 : (R3 : ℝ) ≠ 0 := by exact_mod_cast (show R3 ≠ 0 by omega)
  have f1 : ((L1 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have f2 : ((n - L1 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have f3 : ((R3 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [hfac_ne, y1, y2, y3, y4, y5, y6, f1, f2, f3]; ring

private lemma uncoupled_pair_sum_bounds (n : ℕ) (hn : 2 ≤ n) :
    let H : ℝ := (harmonic (n - 1) : ℝ)
    let T : ℝ := ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / ((L1 : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ) * ((n - L2 : ℕ) : ℝ))
    2 * (H / (n : ℝ)) ^ 2 - 12 / (n : ℝ) ^ 2 ≤ T ∧ T ≤ 2 * (H / (n : ℝ)) ^ 2 := by
  intro H T
  let g (L : ℕ) : ℝ := 1 / ((L : ℝ) * ((n - L : ℕ) : ℝ))
  have hsq : (∑ L ∈ Icc 1 (n - 1), g L) ^ 2 =
      2 * T + (∑ L ∈ Icc 1 (n - 1), (g L) ^ 2) +
      2 * (∑ L ∈ Icc 1 (n - 2), g L * g (L + 1)) := by
    rw [sq, sum_mul]
    have hrow : ∀ a ∈ Icc 1 (n - 1),
        (∑ b ∈ Icc 1 (n - 1), g a * g b) =
          (∑ b ∈ Icc (a + 2) (n - 1), g a * g b) +
          (∑ b ∈ Icc 1 (a - 2), g a * g b) + (g a) ^ 2 +
          (if a ≤ n - 2 then g a * g (a + 1) else 0) +
          (if 2 ≤ a then g a * g (a - 1) else 0) := by
      intro a ha; obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
      let S_hi := Icc (a + 2) (n - 1); let S_lo := Icc 1 (a - 2)
      let S_eq : Finset ℕ := {a}
      let S_p1 : Finset ℕ := if a ≤ n - 2 then {a + 1} else ∅
      let S_m1 : Finset ℕ := if 2 ≤ a then {a - 1} else ∅
      have hunion : Icc 1 (n - 1) = S_hi ∪ (S_lo ∪ (S_eq ∪ (S_p1 ∪ S_m1))) := by
        ext b; simp only [S_hi, S_lo, S_eq, S_p1, S_m1, mem_union, mem_Icc, mem_singleton]
        by_cases c1 : a ≤ n - 2 <;> by_cases c2 : 2 ≤ a <;>
          simp only [c1, c2, ↓reduceIte, mem_singleton, notMem_empty,
            or_false, false_or] <;> omega
      have hd4 : Disjoint S_p1 S_m1 := by
        simp only [S_p1, S_m1, disjoint_left]; intro b
        by_cases c1 : a ≤ n - 2 <;> by_cases c2 : 2 ≤ a <;> simp [c1, c2]; omega
      have hd3 : Disjoint S_eq (S_p1 ∪ S_m1) := by
        simp only [S_eq, S_p1, S_m1, disjoint_left, mem_union, mem_singleton]
        intro b; split_ifs <;> simp <;> omega
      have hd2 : Disjoint S_lo (S_eq ∪ (S_p1 ∪ S_m1)) := by
        simp only [S_lo, S_eq, S_p1, S_m1, disjoint_left, mem_union, mem_Icc, mem_singleton]
        intro b; split_ifs <;> simp <;> omega
      have hd1 : Disjoint S_hi (S_lo ∪ (S_eq ∪ (S_p1 ∪ S_m1))) := by
        simp only [S_hi, S_lo, S_eq, S_p1, S_m1, disjoint_left, mem_union, mem_Icc,
          mem_singleton]
        intro b; split_ifs <;> simp <;> omega
      rw [hunion, sum_union hd1, sum_union hd2, sum_union hd3, sum_union hd4]
      have hp1 : ∑ b ∈ S_p1, g a * g b = if a ≤ n - 2 then g a * g (a + 1) else 0 := by
        dsimp [S_p1]; split_ifs <;> simp
      have hm1 : ∑ b ∈ S_m1, g a * g b = if 2 ≤ a then g a * g (a - 1) else 0 := by
        dsimp [S_m1]; split_ifs <;> simp
      rw [sum_singleton, ← sq, hp1, hm1]; ring
    rw [sum_congr rfl fun a ha => (mul_sum _ _ _).trans (hrow a ha)]
    simp only [sum_add_distrib]
    have hT_eq : ∑ a ∈ Icc 1 (n - 1), ∑ b ∈ Icc (a + 2) (n - 1), g a * g b = T :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by dsimp [g]; ring
    have hlo_eq : ∑ a ∈ Icc 1 (n - 1), ∑ b ∈ Icc 1 (a - 2), g a * g b = T := by
      rw [← hT_eq, sum_sigma', sum_sigma']
      refine sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by
          obtain ⟨a, b⟩ := mem_sigma.mp hp; have := mem_Icc.mp a; have := mem_Icc.mp b
          exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
        (fun _ _ _ _ h => Sigma.ext (congrArg (fun q : Σ _ : ℕ, ℕ => q.2) h)
          (heq_of_eq (congrArg Sigma.fst h)))
        (fun q hq => by
          obtain ⟨a, b⟩ := mem_sigma.mp hq; have := mem_Icc.mp a; have := mem_Icc.mp b
          exact ⟨⟨q.2, q.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, rfl⟩)
        (fun _ _ => mul_comm _ _)
    have hp1_eq : ∑ a ∈ Icc 1 (n - 1), (if a ≤ n - 2 then g a * g (a + 1) else 0) =
        ∑ a ∈ Icc 1 (n - 2), g a * g (a + 1) := by
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext a; simp only [mem_filter, mem_Icc]; omega
    have hm1_eq : ∑ a ∈ Icc 1 (n - 1), (if 2 ≤ a then g a * g (a - 1) else 0) =
        ∑ a ∈ Icc 1 (n - 2), g a * g (a + 1) := by
      rw [← sum_filter]
      refine sum_bij (fun a _ => a - 1)
        (fun a ha => by
          have h := mem_filter.mp ha; have := mem_Icc.mp h.1
          exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb h => by
          have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega)
        (fun b hb => ⟨b + 1, mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by have := mem_Icc.mp hb; omega⟩,
            by have := mem_Icc.mp hb; omega⟩, by omega⟩)
        (fun a ha => by
          have := (mem_filter.mp ha).2; rw [show a - 1 + 1 = a by omega, mul_comm])
    rw [hT_eq, hlo_eq, hp1_eq, hm1_eq]; ring
  rw [sum_partial_frac_harmonic n hn,
    show (2 * (harmonic (n - 1) : ℝ) / (n : ℝ)) ^ 2 = 4 * (H / (n : ℝ)) ^ 2 by
      dsimp only [H]; ring] at hsq
  have hdiag_nn : 0 ≤ (∑ L ∈ Icc 1 (n - 1), (g L) ^ 2) +
      2 * (∑ L ∈ Icc 1 (n - 2), g L * g (L + 1)) :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by dsimp [g]; positivity))
  have hg2_sum : ∑ L ∈ Icc 1 (n - 1), (g L) ^ 2 ≤ 8 / (n : ℝ) ^ 2 := by
    have hpt : ∀ L ∈ Icc 1 (n - 1), (g L) ^ 2 ≤
        (2 / (n : ℝ) ^ 2) * (1 / (L : ℝ) ^ 2 + 1 / ((n - L : ℕ) : ℝ) ^ 2) := by
      intro L hL; obtain ⟨a, b⟩ := mem_Icc.mp hL
      have hpf : g L = (1 / (n : ℝ)) * (1 / (L : ℝ) + 1 / ((n - L : ℕ) : ℝ)) := by
        dsimp [g]
        have x0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have x1 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
        have x2 : ((n - L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L ≠ 0 by omega)
        have xs : (L : ℝ) + ((n - L : ℕ) : ℝ) = n := by
          exact_mod_cast (by omega : L + (n - L) = n)
        field_simp [x0, x1, x2]; linarith
      rw [hpf, mul_pow]
      have hle : (1 / (L : ℝ) + 1 / ((n - L : ℕ) : ℝ)) ^ 2 ≤
          2 * (1 / (L : ℝ) ^ 2 + 1 / ((n - L : ℕ) : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (1 / (L : ℝ) - 1 / ((n - L : ℕ) : ℝ)),
          one_div_pow (L : ℝ) 2, one_div_pow ((n - L : ℕ) : ℝ) 2]
      exact le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) (le_of_eq (by ring))
    refine le_trans (sum_le_sum hpt) ?_
    rw [← mul_sum, sum_add_distrib]
    have hrefl : ∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / ((n - L : ℕ) : ℝ) ^ 2 =
        ∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / (L : ℝ) ^ 2 :=
      sum_bij (fun L _ => n - L)
        (fun L hL => by have := mem_Icc.mp hL; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
        (fun L hL => ⟨n - L, by have := mem_Icc.mp hL; exact mem_Icc.mpr ⟨by omega, by omega⟩,
          by have := mem_Icc.mp hL; omega⟩)
        (fun _ _ => rfl)
    rw [hrefl]
    have h2 := sum_inv_sq_le_two (n - 1)
    have hm := mul_le_mul_of_nonneg_left (by linarith :
      (∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / (L : ℝ) ^ 2) +
        (∑ L ∈ Icc 1 (n - 1), (1 : ℝ) / (L : ℝ) ^ 2) ≤ 4)
      (show (0 : ℝ) ≤ 2 / (n : ℝ) ^ 2 by positivity)
    linarith [show (2 : ℝ) / (n : ℝ) ^ 2 * 4 = 8 / (n : ℝ) ^ 2 by ring]
  have hoff_sum : 2 * ∑ L ∈ Icc 1 (n - 2), g L * g (L + 1) ≤ 16 / (n : ℝ) ^ 2 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun L _ =>
      (by linarith [sq_nonneg (g L - g (L + 1))] :
        2 * (g L * g (L + 1)) ≤ (g L) ^ 2 + (g (L + 1)) ^ 2)) ?_
    rw [sum_add_distrib]
    have hs1 : ∑ L ∈ Icc 1 (n - 2), (g L) ^ 2 ≤ ∑ L ∈ Icc 1 (n - 1), (g L) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
        fun _ _ _ => sq_nonneg _
    have hs2 : ∑ L ∈ Icc 1 (n - 2), (g (L + 1)) ^ 2 ≤ ∑ L ∈ Icc 1 (n - 1), (g L) ^ 2 := by
      have hsh : ∑ L ∈ Icc 1 (n - 2), (g (L + 1)) ^ 2 = ∑ k ∈ Icc 2 (n - 1), (g k) ^ 2 :=
        sum_bij (fun L _ => L + 1)
          (fun L hL => by have := mem_Icc.mp hL; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => Nat.succ.inj h)
          (fun k hk => ⟨k - 1,
            by have := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩,
            by have := mem_Icc.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hsh]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by norm_num))
        fun _ _ _ => sq_nonneg _
    exact le_trans (add_le_add hs1 hs2)
      (le_trans (add_le_add hg2_sum hg2_sum) (le_of_eq (by ring)))
  have hsum24 : (∑ L ∈ Icc 1 (n - 1), g L ^ 2) + 2 * ∑ L ∈ Icc 1 (n - 2), g L * g (L + 1) ≤
      2 * (12 / (n : ℝ) ^ 2) :=
    le_trans (add_le_add hg2_sum hoff_sum) (le_of_eq (by ring))
  exact ⟨by linarith [hsq, hsum24], by linarith [hsq, hdiag_nn]⟩

private lemma third_moment_prob_le (n : ℕ) (hn : 2 ≤ n) :
    let E : ℕ → Finset (Equiv.Perm (Fin n)) := event60 n
    let S3 : ℝ := ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1),
      ∑ k ∈ Ico (j + 1) (n - 1), ((E i ∩ E j ∩ E k).card : ℝ)
    S3 / (n.factorial : ℝ) ≤ 32 / (n : ℝ) ^ 2 := by
  intro E S3
  have hS3_shift : S3 / (n.factorial : ℝ) =
      ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1), ∑ L3 ∈ Icc (L2 + 2) (n - 1),
        ((E (L1 - 1) ∩ E (L2 - 1) ∩ E (L3 - 1)).card : ℝ) / (n.factorial : ℝ) := by
    simp only [S3, sum_div']
    refine sum_bij (fun i _ => i + 1)
      (fun i hi => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun L1 h => ⟨L1 - 1, mem_range.mpr (by have := mem_Icc.mp h; omega),
        by have := mem_Icc.mp h; omega⟩)
      (fun i _ => ?_)
    simp only [Nat.add_sub_cancel]
    have ht1 : ∑ j ∈ Ico (i + 1) (n - 1), ∑ k ∈ Ico (j + 1) (n - 1),
          ((E i ∩ E j ∩ E k).card : ℝ) / (n.factorial : ℝ) =
        ∑ j ∈ Ico (i + 2) (n - 1), ∑ k ∈ Ico (j + 1) (n - 1),
          ((E i ∩ E j ∩ E k).card : ℝ) / (n.factorial : ℝ) := by
      symm; refine sum_subset (Ico_subset_Ico_left (by omega)) fun j hj hn' => ?_
      have : j = i + 1 := by have := mem_Ico.mp hj; rw [mem_Ico] at hn'; omega
      rw [this, event60_adj_empty]; simp
    rw [ht1]
    refine sum_bij (fun j _ => j + 1)
      (fun j hj => by have := mem_Ico.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun L2 h => ⟨L2 - 1, by have := mem_Icc.mp h; exact mem_Ico.mpr ⟨by omega, by omega⟩,
        by have := mem_Icc.mp h; omega⟩)
      (fun j _ => ?_)
    simp only [Nat.add_sub_cancel]
    have ht2 : ∑ k ∈ Ico (j + 1) (n - 1),
          ((E i ∩ E j ∩ E k).card : ℝ) / (n.factorial : ℝ) =
        ∑ k ∈ Ico (j + 2) (n - 1),
          ((E i ∩ E j ∩ E k).card : ℝ) / (n.factorial : ℝ) := by
      symm; refine sum_subset (Ico_subset_Ico_left (by omega)) fun k hk hn' => ?_
      have : k = j + 1 := by have := mem_Ico.mp hk; rw [mem_Ico] at hn'; omega
      rw [this, inter_assoc, event60_adj_empty]; simp
    rw [ht2]
    exact sum_bij (fun k _ => k + 1)
      (fun k hk => by have := mem_Ico.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun L3 h => ⟨L3 - 1, by have := mem_Icc.mp h; exact mem_Ico.mpr ⟨by omega, by omega⟩,
        by have := mem_Icc.mp h; omega⟩)
      (fun _ _ => rfl)
  let g (L : ℕ) : ℝ := 1 / ((L : ℝ) * ((n - L : ℕ) : ℝ))
  have hcube : 6 * (∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
        ∑ L3 ∈ Icc (L2 + 2) (n - 1), g L1 * g L2 * g L3) ≤
      (∑ L ∈ Icc 1 (n - 1), g L) ^ 3 := by
    let ord := (Icc 1 (n - 1)).biUnion fun L1 =>
      (Icc (L1 + 2) (n - 1)).biUnion fun L2 =>
        (Icc (L2 + 2) (n - 1)).image fun L3 => (L1, L2, L3)
    have hord_sum : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
          ∑ L3 ∈ Icc (L2 + 2) (n - 1), g L1 * g L2 * g L3 =
        ∑ t ∈ ord, g t.1 * g t.2.1 * g t.2.2 := by
      dsimp only [ord]; rw [sum_biUnion]
      · refine sum_congr rfl fun _ _ => ?_
        rw [sum_biUnion]
        · exact sum_congr rfl fun _ _ =>
            by rw [sum_image fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2]
        · intro a _ b _ hne; simp only [disjoint_left, mem_image]
          rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      · intro a _ b _ hne; simp only [disjoint_left, mem_biUnion, mem_image]
        rintro _ ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, h⟩; exact hne (Prod.mk.inj h).1.symm
    let act (π : Equiv.Perm (Fin 3)) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
      let f : Fin 3 → ℕ := fun i => if i.1 = 0 then t.1 else if i.1 = 1 then t.2.1 else t.2.2
      (f (π 0), f (π 1), f (π 2))
    have hord_lt : ∀ t ∈ ord, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        t.1 ∈ Icc 1 (n - 1) ∧ t.2.1 ∈ Icc 1 (n - 1) ∧ t.2.2 ∈ Icc 1 (n - 1) := by
      intro t ht
      rcases mem_biUnion.mp ht with ⟨_, h1, ha⟩
      rcases mem_biUnion.mp ha with ⟨_, h2, hb⟩
      rcases mem_image.mp hb with ⟨_, h3, rfl⟩
      have := mem_Icc.mp h1; have := mem_Icc.mp h2; have := mem_Icc.mp h3
      dsimp only
      exact ⟨by omega, by omega, h1, mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hact_wt : ∀ (π : Equiv.Perm (Fin 3)) (t : ℕ × ℕ × ℕ),
        g (act π t).1 * g (act π t).2.1 * g (act π t).2.2 =
          g t.1 * g t.2.1 * g t.2.2 := by
      intro π t
      let f : Fin 3 → ℕ := fun i => if i.1 = 0 then t.1 else if i.1 = 1 then t.2.1 else t.2.2
      have hprod := Equiv.prod_comp π (fun i => g (f i))
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at hprod
      simpa [act, f] using hprod
    have h6sum : 6 * ∑ t ∈ ord, g t.1 * g t.2.1 * g t.2.2 =
        ∑ p ∈ (univ : Finset (Equiv.Perm (Fin 3))) ×ˢ ord,
          g (act p.1 p.2).1 * g (act p.1 p.2).2.1 * g (act p.1 p.2).2.2 := by
      rw [sum_product, sum_congr rfl fun π _ => sum_congr rfl fun t _ => hact_wt π t,
        sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Nat.factorial]
    have hinj : Set.InjOn (fun p : Equiv.Perm (Fin 3) × (ℕ × ℕ × ℕ) => act p.1 p.2)
        (((univ : Finset (Equiv.Perm (Fin 3))) ×ˢ ord : Finset _) : Set _) := by
      intro p1 hp1 p2 hp2 heq
      have ht1 := hord_lt p1.2 (mem_product.mp hp1).2
      have ht2 := hord_lt p2.2 (mem_product.mp hp2).2
      let f1 : Fin 3 → ℕ := fun i =>
        if i.1 = 0 then p1.2.1 else if i.1 = 1 then p1.2.2.1 else p1.2.2.2
      let f2 : Fin 3 → ℕ := fun i =>
        if i.1 = 0 then p2.2.1 else if i.1 = 1 then p2.2.2.1 else p2.2.2.2
      have hfeq : ∀ j : Fin 3, f1 (p1.1 j) = f2 (p2.1 j) := by
        intro j; have := j.2
        obtain ⟨e0, e1, e2⟩ := (⟨(Prod.mk.inj heq).1, Prod.mk.inj (Prod.mk.inj heq).2⟩ :
          _ ∧ _ ∧ _)
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp only [Fin.ext_iff]; omega) with
          rfl | rfl | rfl
        · exact e0
        · exact e1
        · exact e2
      have hrng : ∀ (π : Equiv.Perm (Fin 3)) (t : ℕ × ℕ × ℕ),
          Set.range (fun j : Fin 3 =>
            if (π j).1 = 0 then t.1 else if (π j).1 = 1 then t.2.1 else t.2.2) =
            {t.1, t.2.1, t.2.2} := by
        intro π t; ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨j, hj⟩ => by rw [← hj]; split_ifs <;> simp, ?_⟩
        rintro (rfl | rfl | rfl)
        · exact ⟨π.symm 0, by simp⟩
        · exact ⟨π.symm 1, by simp⟩
        · exact ⟨π.symm 2, by simp⟩
      have hset : ({p1.2.1, p1.2.2.1, p1.2.2.2} : Set ℕ) =
          {p2.2.1, p2.2.2.1, p2.2.2.2} := by
        rw [← hrng p1.1 p1.2, ← hrng p2.1 p2.2]; exact congrArg Set.range (funext hfeq)
      have hm := Set.ext_iff.mp hset
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      have := (hm p1.2.1).mp (Or.inl rfl)
      have := (hm p1.2.2.1).mp (Or.inr (Or.inl rfl))
      have := (hm p1.2.2.2).mp (Or.inr (Or.inr rfl))
      have := (hm p2.2.1).mpr (Or.inl rfl)
      have := (hm p2.2.2.1).mpr (Or.inr (Or.inl rfl))
      have := (hm p2.2.2.2).mpr (Or.inr (Or.inr rfl))
      have hteq : p1.2 = p2.2 := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
      have hf1_inj : Function.Injective f1 := by
        intro a b hab; have := a.2; have := b.2
        dsimp [f1] at hab; split_ifs at hab <;> exact Fin.ext (by omega)
      have hπeq : p1.1 = p2.1 := Equiv.ext fun j =>
        hf1_inj (by have hj := hfeq j; dsimp only [f1, f2] at hj ⊢; rw [← hteq] at hj; exact hj)
      exact Prod.ext hπeq hteq
    rw [hord_sum, h6sum,
      ← sum_image (f := fun q : ℕ × ℕ × ℕ => g q.1 * g q.2.1 * g q.2.2) hinj]
    let box := Icc 1 (n - 1) ×ˢ (Icc 1 (n - 1) ×ˢ Icc 1 (n - 1))
    have hsub : ((univ : Finset (Equiv.Perm (Fin 3))) ×ˢ ord).image
        (fun p => act p.1 p.2) ⊆ box := by
      intro q hq; rcases mem_image.mp hq with ⟨⟨π, t⟩, hp, rfl⟩
      obtain ⟨_, _, c1, c2, c3⟩ := hord_lt t (mem_product.mp hp).2
      have hfi : ∀ i : Fin 3,
          (if i.1 = 0 then t.1 else if i.1 = 1 then t.2.1 else t.2.2) ∈ Icc 1 (n - 1) :=
        fun i => by split_ifs <;> assumption
      exact mem_product.mpr ⟨hfi _, mem_product.mpr ⟨hfi _, hfi _⟩⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [g]; positivity)
      (le_of_eq ?_)
    simp only [box, sum_product, mul_assoc, ← mul_sum, ← sum_mul]; ring
  rw [hS3_shift]
  have h1 := sum_le_sum fun L1 h1 => sum_le_sum fun L2 h2 =>
    sum_le_sum fun L3 h3 => event60_triple_prob_le (n := n) h1 h2 h3
  have h2 : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
        ∑ L3 ∈ Icc (L2 + 2) (n - 1),
          (6 : ℝ) / ((L1 : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ) * ((n - L2 : ℕ) : ℝ) *
            (L3 : ℝ) * ((n - L3 : ℕ) : ℝ)) =
      6 * ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
        ∑ L3 ∈ Icc (L2 + 2) (n - 1), g L1 * g L2 * g L3 := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by dsimp [g]; ring
  have h3 : (∑ L ∈ Icc 1 (n - 1), g L) ^ 3 ≤ 32 / (n : ℝ) ^ 2 := by
    rw [sum_partial_frac_harmonic n hn]
    have hH3 : (harmonic (n - 1) : ℝ) ^ 3 ≤ 4 * (n : ℝ) := by
      have := harmonic_cube_le_four (n - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at this
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [show (2 * (harmonic (n - 1) : ℝ) / (n : ℝ)) ^ 3 =
        8 * (harmonic (n - 1) : ℝ) ^ 3 / (n : ℝ) ^ 3 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  linarith

private lemma a399986_four_term_bound (n : ℕ) (hn : 2 ≤ n) :
    |(a399986 n : ℝ) / (n.factorial : ℝ) -
      (1 - 2 * (harmonic (n - 1) : ℝ) / (n : ℝ) +
        2 * ((harmonic (n - 1) : ℝ) / (n : ℝ)) ^ 2)| ≤
      52 / (n : ℝ) ^ 2 := by
  classical
  let E (i : ℕ) : Finset (Equiv.Perm (Fin n)) := event60 n i
  obtain ⟨hblo, hbhi⟩ := bonferroni_occ60 n
  set S1 : ℝ := ∑ i ∈ range (n - 1), ((E i).card : ℝ)
  set S2 : ℝ := ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1), ((E i ∩ E j).card : ℝ)
  set S3 : ℝ := ∑ i ∈ range (n - 1), ∑ j ∈ Ico (i + 1) (n - 1),
    ∑ k ∈ Ico (j + 1) (n - 1), ((E i ∩ E j ∩ E k).card : ℝ)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
  set H : ℝ := (harmonic (n - 1) : ℝ)
  have hchoose_fac : ∀ a b : ℕ, b ≤ a →
      (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
    intro a b hba
    have hpos : (0 : ℝ) < (b.factorial : ℝ) * ((a - b).factorial : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    rw [eq_div_iff (ne_of_gt hpos)]
    have h := Nat.choose_mul_factorial_mul_factorial hba
    rw [mul_assoc] at h; exact_mod_cast h
  have hfac_split : ∀ k : ℕ, 1 ≤ k →
      (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    intro k hk; cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
  let e1 : ℝ := ∑ L ∈ Icc 1 (n - 1),
    (((L - 1).factorial * (n - L - 1).factorial : ℕ) : ℝ) / (n.factorial : ℝ)
  have hS1_eq : S1 / (n.factorial : ℝ) = 2 * H / (n : ℝ) - e1 := by
    have hshift : S1 = ∑ L ∈ Icc 1 (n - 1), ((E (L - 1)).card : ℝ) :=
      sum_bij (fun i _ => i + 1)
        (fun i hi => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
        (fun _ _ _ _ h => Nat.succ.inj h)
        (fun L hL => ⟨L - 1, mem_range.mpr (by have := mem_Icc.mp hL; omega),
          by have := mem_Icc.mp hL; omega⟩)
        (fun _ _ => rfl)
    rw [hshift, sum_div', ← sum_partial_frac_harmonic n hn, ← sum_sub_distrib]
    refine sum_congr rfl fun L hL => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hL
    rw [event60_single_card h1 h2, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (Nat.choose_pos (by omega)), Nat.cast_one]
    have hmain : (n.choose L : ℝ) * ((L - 1).factorial : ℝ) * ((n - L - 1).factorial : ℝ) /
        (n.factorial : ℝ) = 1 / ((L : ℝ) * ((n - L : ℕ) : ℝ)) := by
      rw [hchoose_fac n L (by omega), hfac_split L h1, hfac_split (n - L) (by omega)]
      have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
      have hR0 : ((n - L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L ≠ 0 by omega)
      have hf1 : ((L - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hf2 : ((n - L - 1).factorial : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp [hfac_ne, hL0, hR0, hf1, hf2]
    rw [Nat.cast_mul, ← hmain]; ring
  have he1_nn : 0 ≤ e1 := sum_nonneg fun _ _ => by positivity
  have he1_le : e1 ≤ 4 / (n : ℝ) ^ 2 := sum_e1_le n hn
  have hS2_shift : S2 / (n.factorial : ℝ) =
      ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
        ((E (L1 - 1) ∩ E (L2 - 1)).card : ℝ) / (n.factorial : ℝ) := by
    rw [sum_div']
    refine sum_bij (fun i _ => i + 1)
      (fun i hi => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun L1 h => ⟨L1 - 1, mem_range.mpr (by have := mem_Icc.mp h; omega),
        by have := mem_Icc.mp h; omega⟩)
      (fun i _ => ?_)
    rw [sum_div']; simp only [Nat.add_sub_cancel]
    have htrim : ∑ j ∈ Ico (i + 1) (n - 1), ((E i ∩ E j).card : ℝ) / (n.factorial : ℝ) =
        ∑ j ∈ Ico (i + 2) (n - 1), ((E i ∩ E j).card : ℝ) / (n.factorial : ℝ) := by
      symm; refine sum_subset (Ico_subset_Ico_left (by omega)) fun j hj hnot => ?_
      have hje : j = i + 1 := by have := mem_Ico.mp hj; rw [mem_Ico] at hnot; omega
      rw [hje, event60_adj_empty]; simp
    rw [htrim]
    exact sum_bij (fun j _ => j + 1)
      (fun j hj => by have := mem_Ico.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun L2 h => ⟨L2 - 1, by have := mem_Icc.mp h; exact mem_Ico.mpr ⟨by omega, by omega⟩,
        by have := mem_Icc.mp h; omega⟩)
      (fun _ _ => rfl)
  have hhockey : ∀ a k : ℕ, ∑ j ∈ range a, ((k + j).choose k : ℝ) =
      ((k + a).choose (k + 1) : ℝ) := by
    intro a k; induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ, ih, show k + (a + 1) = (k + a) + 1 by omega,
        Nat.choose_succ_succ]; push_cast; ring
  have hpair_term : ∀ L1 ∈ Icc 1 (n - 1), ∀ L2 ∈ Icc (L1 + 2) (n - 1),
      let t0 : ℝ := 1 / ((L1 : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ) * ((n - L2 : ℕ) : ℝ))
      let p : ℝ := ((E (L1 - 1) ∩ E (L2 - 1)).card : ℝ) / (n.factorial : ℝ)
      t0 - 1 / ((L1 : ℝ) * ((L2 - L1 - 1 : ℕ) : ℝ) * (L2 : ℝ) *
        ((n - L2 : ℕ) : ℝ) * (n.choose L2 : ℝ)) ≤ p ∧
      p ≤ t0 + 1 / (((L2 - L1 - 1 : ℕ) : ℝ) * (L1 : ℝ) * ((n - L1 : ℕ) : ℝ) *
        (L2 : ℝ) * ((n - L2 : ℕ) : ℝ)) := by
    intro L1 hL1 L2 hL2 t0 p
    obtain ⟨h1a, h1b⟩ := mem_Icc.mp hL1
    obtain ⟨h2a, h2b⟩ := mem_Icc.mp hL2
    set M := L2 - L1; set R2 := n - L2
    have hcard : p = (((L1 - 1).factorial : ℝ) * ((M - 2).factorial : ℝ) *
          ((R2 - 1).factorial : ℝ) / (n.factorial : ℝ)) *
        ((∑ u ∈ Icc 1 L1, ((n - u).choose R2 : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ)) -
         (∑ u ∈ Icc 1 L1, ((L2 - u - 1).choose (M - 2) : ℝ))) := by
      dsimp only [p]; rw [event60_pair_card h1a h2a h2b]; push_cast
      have hsub_eq : ∑ u ∈ Icc 1 L1,
            (((n - u).choose R2 - 1 : ℕ) : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ) =
          (∑ u ∈ Icc 1 L1, ((n - u).choose R2 : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ)) -
          (∑ u ∈ Icc 1 L1, ((L2 - u - 1).choose (M - 2) : ℝ)) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun u hu => ?_
        rw [Nat.cast_sub (Nat.choose_pos (by have := mem_Icc.mp hu; omega)), Nat.cast_one]; ring
      rw [hsub_eq]; ring
    have hmain_id : ∀ u ∈ Icc 1 L1,
        ((M - 2).factorial : ℝ) * ((R2 - 1).factorial : ℝ) *
          (((n - u).choose R2 : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ)) =
        (((n - L1 - 1).factorial : ℝ) / ((R2 : ℝ) * ((L2 - u : ℕ) : ℝ))) *
          ((n - u).choose (n - L1 - 1) : ℝ) := by
      intro u hu; have := mem_Icc.mp hu
      rw [hchoose_fac (n - u) R2 (by omega), hchoose_fac (L2 - u - 1) (M - 2) (by omega),
        hchoose_fac (n - u) (n - L1 - 1) (by omega),
        show n - u - R2 = L2 - u by omega,
        show L2 - u - 1 - (M - 2) = L1 - u + 1 by omega,
        show n - u - (n - L1 - 1) = L1 - u + 1 by omega,
        hfac_split R2 (by omega), hfac_split (L2 - u) (by omega)]
      have z1 : ((M - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z2 : ((R2 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z3 : ((L1 - u + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z4 : ((L2 - u - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z5 : ((n - L1 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have z6 : (R2 : ℝ) ≠ 0 := by exact_mod_cast (show R2 ≠ 0 by omega)
      have z7 : ((L2 - u : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show L2 - u ≠ 0 by omega)
      field_simp [z1, z2, z3, z4, z5, z6, z7]
    have hrg : range (L1 + 1) = insert 0 (Icc 1 L1) := by ext x; simp [mem_Icc]; omega
    have hsum_bin : ∑ u ∈ Icc 1 L1, ((n - u).choose (n - L1 - 1) : ℝ) =
        (n.choose (n - L1) : ℝ) - 1 := by
      have hh := hhockey (L1 + 1) (n - L1 - 1)
      rw [show n - L1 - 1 + (L1 + 1) = n by omega, show n - L1 - 1 + 1 = n - L1 by omega,
        hrg, sum_insert (by simp), add_zero, Nat.choose_self, Nat.cast_one] at hh
      have hbij : ∑ u ∈ Icc 1 L1, ((n - u).choose (n - L1 - 1) : ℝ) =
          ∑ j ∈ Icc 1 L1, ((n - L1 - 1 + j).choose (n - L1 - 1) : ℝ) :=
        sum_bij (fun u _ => L1 + 1 - u)
          (fun u hu => by have := mem_Icc.mp hu; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj => ⟨L1 + 1 - j,
            by have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩,
            by have := mem_Icc.mp hj; omega⟩)
          (fun u hu => by
            have := mem_Icc.mp hu; rw [show n - L1 - 1 + (L1 + 1 - u) = n - u by omega])
      linarith
    have hsum_err : ∑ u ∈ Icc 1 L1, ((L2 - u - 1).choose (M - 2) : ℝ) ≤
        ((L2 - 1).choose (M - 1) : ℝ) := by
      have hh := hhockey (L1 + 1) (M - 2)
      rw [show M - 2 + (L1 + 1) = L2 - 1 by omega, show M - 2 + 1 = M - 1 by omega,
        hrg, sum_insert (by simp), add_zero, Nat.choose_self, Nat.cast_one] at hh
      have hbij : ∑ u ∈ Icc 1 L1, ((L2 - u - 1).choose (M - 2) : ℝ) =
          ∑ j ∈ Icc 1 L1, ((M - 2 + j).choose (M - 2) : ℝ) :=
        sum_bij (fun u _ => L1 + 1 - u)
          (fun u hu => by have := mem_Icc.mp hu; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj => ⟨L1 + 1 - j,
            by have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩,
            by have := mem_Icc.mp hj; omega⟩)
          (fun u hu => by
            have := mem_Icc.mp hu; rw [show M - 2 + (L1 + 1 - u) = L2 - u - 1 by omega])
      linarith
    have hcoeff_t0 : ((L1 - 1).factorial : ℝ) * ((n - L1 - 1).factorial : ℝ) *
        (n.choose (n - L1) : ℝ) / ((n.factorial : ℝ) * (L2 : ℝ) * (R2 : ℝ)) = t0 := by
      dsimp only [t0, R2]
      rw [hchoose_fac n (n - L1) (by omega), show n - (n - L1) = L1 by omega,
        hfac_split L1 h1a, hfac_split (n - L1) (by omega)]
      have a : (L1 : ℝ) ≠ 0 := by exact_mod_cast (show L1 ≠ 0 by omega)
      have b : ((n - L1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L1 ≠ 0 by omega)
      have c : (L2 : ℝ) ≠ 0 := by exact_mod_cast (show L2 ≠ 0 by omega)
      have d : (R2 : ℝ) ≠ 0 := by exact_mod_cast (show R2 ≠ 0 by omega)
      have f1 : ((L1 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f2 : ((n - L1 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp [hfac_ne, a, b, c, d, f1, f2]
    have hmain_rw : ((L1 - 1).factorial : ℝ) * ((M - 2).factorial : ℝ) *
          ((R2 - 1).factorial : ℝ) / (n.factorial : ℝ) *
          (∑ u ∈ Icc 1 L1, ((n - u).choose R2 : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ)) =
        (((L1 - 1).factorial : ℝ) * ((n - L1 - 1).factorial : ℝ) /
          ((n.factorial : ℝ) * (R2 : ℝ))) *
          (∑ u ∈ Icc 1 L1, ((n - u).choose (n - L1 - 1) : ℝ) / ((L2 - u : ℕ) : ℝ)) := by
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun u hu => ?_
      calc ((L1 - 1).factorial : ℝ) * ((M - 2).factorial : ℝ) * ((R2 - 1).factorial : ℝ) /
            (n.factorial : ℝ) * (((n - u).choose R2 : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ))
          = ((L1 - 1).factorial : ℝ) / (n.factorial : ℝ) *
            (((M - 2).factorial : ℝ) * ((R2 - 1).factorial : ℝ) *
              (((n - u).choose R2 : ℝ) * ((L2 - u - 1).choose (M - 2) : ℝ))) := by ring
        _ = _ := by rw [hmain_id u hu]; ring
    have herr_id : ((L1 - 1).factorial : ℝ) * ((M - 2).factorial : ℝ) *
        ((R2 - 1).factorial : ℝ) / (n.factorial : ℝ) * ((L2 - 1).choose (M - 1) : ℝ) =
        1 / ((L1 : ℝ) * ((M - 1 : ℕ) : ℝ) * (L2 : ℝ) * (R2 : ℝ) * (n.choose L2 : ℝ)) := by
      rw [hchoose_fac (L2 - 1) (M - 1) (by omega), show L2 - 1 - (M - 1) = L1 by omega,
        hchoose_fac n L2 (by omega), hfac_split L1 h1a, hfac_split (M - 1) (by omega),
        hfac_split L2 (by omega), hfac_split R2 (by omega)]
      have a : (L1 : ℝ) ≠ 0 := by exact_mod_cast (show L1 ≠ 0 by omega)
      have b : ((M - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show M - 1 ≠ 0 by omega)
      have c : (L2 : ℝ) ≠ 0 := by exact_mod_cast (show L2 ≠ 0 by omega)
      have d : (R2 : ℝ) ≠ 0 := by exact_mod_cast (show R2 ≠ 0 by omega)
      have f1 : ((L1 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f2 : ((M - 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f3 : ((R2 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have f4 : ((L2 - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp [hfac_ne, a, b, c, d, f1, f2, f3, f4]
      exact congrArg (fun k : ℕ => (k.factorial : ℝ)) (by omega)
    constructor
    · have hlo_sum : (n.choose (n - L1) : ℝ) / (L2 : ℝ) ≤
          ∑ u ∈ Icc 1 L1, ((n - u).choose (n - L1 - 1) : ℝ) / ((L2 - u : ℕ) : ℝ) := by
        refine le_trans ?_ (sum_le_sum fun u hu => div_le_div_of_nonneg_left
          (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < L2 - u by have := mem_Icc.mp hu; omega))
          (by exact_mod_cast (show L2 - u ≤ L2 - 1 by have := mem_Icc.mp hu; omega) :
            ((L2 - u : ℕ) : ℝ) ≤ ((L2 - 1 : ℕ) : ℝ)))
        rw [← sum_div', hsum_bin,
          div_le_div_iff₀ (by exact_mod_cast (show 0 < L2 by omega))
            (by exact_mod_cast (show 0 < L2 - 1 by omega) : (0 : ℝ) < ((L2 - 1 : ℕ) : ℝ)),
          Nat.cast_sub (by omega : 1 ≤ L2), Nat.cast_one]
        have hn_ch : n ≤ n.choose L1 := by
          by_cases h11 : L1 = 1
          · rw [h11, Nat.choose_one_right]
          · have h2c : 2 * n.choose 2 = n * (n - 1) := by
              rw [Nat.choose_two_right, mul_comm,
                Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
            have := choose_two_le_mid (n := n) (L := L1) (by omega) (by omega)
            nlinarith
        have hch_ge : (L2 : ℝ) ≤ (n.choose (n - L1) : ℝ) := by
          rw [Nat.choose_symm (by omega : L1 ≤ n)]
          exact_mod_cast (show L2 ≤ n.choose L1 by omega)
        nlinarith
      rw [hcard, mul_sub, hmain_rw]
      have h1 := mul_le_mul_of_nonneg_left hlo_sum
        (show (0 : ℝ) ≤ ((L1 - 1).factorial : ℝ) * ((n - L1 - 1).factorial : ℝ) /
          ((n.factorial : ℝ) * (R2 : ℝ)) by positivity)
      have h1e : (((L1 - 1).factorial : ℝ) * ((n - L1 - 1).factorial : ℝ) /
          ((n.factorial : ℝ) * (R2 : ℝ))) * ((n.choose (n - L1) : ℝ) / (L2 : ℝ)) = t0 := by
        rw [← hcoeff_t0]; ring
      have h2 := mul_le_mul_of_nonneg_left hsum_err
        (show (0 : ℝ) ≤ ((L1 - 1).factorial : ℝ) * ((M - 2).factorial : ℝ) *
          ((R2 - 1).factorial : ℝ) / (n.factorial : ℝ) by positivity)
      rw [herr_id] at h2; linarith
    · have hpas := pascal_weighted_single (M := M) (K := n - L1 - 1) (by omega) (by omega) L1
      have hrew : ∑ u ∈ Icc 1 L1,
            ((L1 + (n - L1 - 1) + 1 - u).choose (n - L1 - 1) : ℝ) /
              ((L1 + M - u : ℕ) : ℝ) =
          ∑ u ∈ Icc 1 L1, ((n - u).choose (n - L1 - 1) : ℝ) / ((L2 - u : ℕ) : ℝ) :=
        sum_congr rfl fun u _ => by
          rw [show L1 + (n - L1 - 1) + 1 - u = n - u by omega, show L1 + M = L2 by omega]
      rw [hrew, show L1 + (n - L1 - 1) + 1 = n by omega,
        show n - L1 - 1 + 1 = n - L1 by omega, show L1 + M = L2 by omega] at hpas
      have hup_sum : ∑ u ∈ Icc 1 L1,
            ((n - u).choose (n - L1 - 1) : ℝ) / ((L2 - u : ℕ) : ℝ) ≤
          ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) * ((n.choose (n - L1) : ℝ) / (L2 : ℝ)) := by
        rw [show ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) * ((n.choose (n - L1) : ℝ) / (L2 : ℝ)) =
          (M : ℝ) * (n.choose (n - L1) : ℝ) / (((M - 1 : ℕ) : ℝ) * (L2 : ℝ)) by ring,
          le_div_iff₀ (by exact_mod_cast (Nat.mul_pos (show 0 < M - 1 by omega)
            (show 0 < L2 by omega)))]
        linarith [hpas]
      have hdrop : p ≤ (((L1 - 1).factorial : ℝ) * ((n - L1 - 1).factorial : ℝ) /
          ((n.factorial : ℝ) * (R2 : ℝ))) *
          (∑ u ∈ Icc 1 L1, ((n - u).choose (n - L1 - 1) : ℝ) / ((L2 - u : ℕ) : ℝ)) := by
        rw [hcard, mul_sub, hmain_rw]
        linarith [mul_nonneg (show (0 : ℝ) ≤ ((L1 - 1).factorial : ℝ) * ((M - 2).factorial : ℝ) *
          ((R2 - 1).factorial : ℝ) / (n.factorial : ℝ) by positivity)
          (sum_nonneg fun (u : ℕ) (_ : u ∈ Icc 1 L1) =>
            Nat.cast_nonneg ((L2 - u - 1).choose (M - 2)))]
      refine le_trans hdrop (le_trans (mul_le_mul_of_nonneg_left hup_sum (by positivity))
        (le_of_eq ?_))
      have hsplitM : (M : ℝ) / ((M - 1 : ℕ) : ℝ) = 1 + 1 / ((M - 1 : ℕ) : ℝ) := by
        have hm0 : ((M - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show M - 1 ≠ 0 by omega)
        have hMc : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
        field_simp [hm0]; linarith
      have heq_t : (((L1 - 1).factorial : ℝ) * ((n - L1 - 1).factorial : ℝ) /
          ((n.factorial : ℝ) * (R2 : ℝ))) *
          (((M : ℝ) / ((M - 1 : ℕ) : ℝ)) * ((n.choose (n - L1) : ℝ) / (L2 : ℝ))) =
          ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) * t0 := by rw [← hcoeff_t0]; ring
      rw [heq_t, hsplitM]; dsimp only [t0, M, R2]; ring
  set T : ℝ := ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
    (1 : ℝ) / ((L1 : ℝ) * ((n - L1 : ℕ) : ℝ) * (L2 : ℝ) * ((n - L2 : ℕ) : ℝ))
  have hS2_up : S2 / (n.factorial : ℝ) ≤ T + 36 / (n : ℝ) ^ 2 := by
    rw [hS2_shift]
    have h := sum_le_sum fun L1 hL1 => sum_le_sum fun L2 hL2 => (hpair_term L1 hL1 L2 hL2).2
    simp only [sum_add_distrib] at h
    linarith [cross_sum_le n hn]
  have herr_lo : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
      (1 : ℝ) / ((L1 : ℝ) * ((L2 - L1 - 1 : ℕ) : ℝ) * (L2 : ℝ) *
        ((n - L2 : ℕ) : ℝ) * (n.choose L2 : ℝ)) ≤ 8 / (n : ℝ) ^ 2 := by
    have hswap : ∑ L1 ∈ Icc 1 (n - 1), ∑ L2 ∈ Icc (L1 + 2) (n - 1),
          (1 : ℝ) / ((L1 : ℝ) * ((L2 - L1 - 1 : ℕ) : ℝ) * (L2 : ℝ) *
            ((n - L2 : ℕ) : ℝ) * (n.choose L2 : ℝ)) =
        ∑ L2 ∈ Icc 3 (n - 1),
          (1 / ((L2 : ℝ) * ((n - L2 : ℕ) : ℝ) * (n.choose L2 : ℝ))) *
            ∑ L1 ∈ Icc 1 (L2 - 2), (1 : ℝ) / ((L1 : ℝ) * ((L2 - 1 - L1 : ℕ) : ℝ)) := by
      simp only [mul_sum]; rw [sum_sigma', sum_sigma']
      refine sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => by
          obtain ⟨a, b⟩ := mem_sigma.mp hp; have := mem_Icc.mp a; have := mem_Icc.mp b
          exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
        (fun _ _ _ _ h => Sigma.ext (congrArg (fun q : Σ _ : ℕ, ℕ => q.2) h)
          (heq_of_eq (congrArg Sigma.fst h)))
        (fun q hq => by
          obtain ⟨a, b⟩ := mem_sigma.mp hq; have := mem_Icc.mp a; have := mem_Icc.mp b
          exact ⟨⟨q.2, q.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
            mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, rfl⟩)
        (fun p _ => by dsimp; rw [show p.2 - p.1 - 1 = p.2 - 1 - p.1 by omega]; ring)
    rw [hswap]
    have hinner : ∀ L2 ∈ Icc 3 (n - 1),
        ∑ L1 ∈ Icc 1 (L2 - 2), (1 : ℝ) / ((L1 : ℝ) * ((L2 - 1 - L1 : ℕ) : ℝ)) ≤ 2 := by
      intro L2 hL2; have := mem_Icc.mp hL2
      have hpf := sum_partial_frac_harmonic (L2 - 1) (by omega)
      rw [show L2 - 1 - 1 = L2 - 2 by omega] at hpf; rw [hpf]
      have hHle : (harmonic (L2 - 2) : ℝ) ≤ ((L2 - 1 : ℕ) : ℝ) := by
        rw [harmonic_eq_sum_Icc']
        refine le_trans (sum_le_sum fun k hk => by
          simpa only [one_div] using
            inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp hk).1 : (1 : ℝ) ≤ k)) ?_
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        exact_mod_cast (show L2 - 2 + 1 - 1 ≤ L2 - 1 by omega)
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < L2 - 1 by omega))]; linarith
    have he1_alt : e1 = ∑ L ∈ Icc 1 (n - 1),
        (1 : ℝ) / ((L : ℝ) * ((n - L : ℕ) : ℝ) * (n.choose L : ℝ)) :=
      sum_congr rfl fun L hL => by
        obtain ⟨a, b⟩ := mem_Icc.mp hL
        rw [hchoose_fac n L (by omega), hfac_split L a, hfac_split (n - L) (by omega)]
        have x1 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
        have x2 : ((n - L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - L ≠ 0 by omega)
        have f1 : ((L - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have f2 : ((n - L - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        push_cast; field_simp [hfac_ne, x1, x2, f1, f2]
    have hsub3 : ∑ L2 ∈ Icc 3 (n - 1),
        (1 : ℝ) / ((L2 : ℝ) * ((n - L2 : ℕ) : ℝ) * (n.choose L2 : ℝ)) ≤ e1 := by
      rw [he1_alt]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by norm_num))
        fun _ _ _ => by positivity
    have hle2 := le_trans (sum_le_sum fun L2 hL2 =>
      mul_le_mul_of_nonneg_left (hinner L2 hL2)
        (show (0 : ℝ) ≤ 1 / ((L2 : ℝ) * ((n - L2 : ℕ) : ℝ) * (n.choose L2 : ℝ)) by positivity))
      (le_of_eq (by rw [← sum_mul, mul_comm]))
    exact le_trans hle2 (le_trans
      (mul_le_mul_of_nonneg_left (le_trans hsub3 he1_le) (by norm_num))
      (le_of_eq (by ring)))
  have hS2_lo : T - 8 / (n : ℝ) ^ 2 ≤ S2 / (n.factorial : ℝ) := by
    rw [hS2_shift]
    have h := sum_le_sum fun L1 hL1 => sum_le_sum fun L2 hL2 => (hpair_term L1 hL1 L2 hL2).1
    simp only [sum_sub_distrib] at h; linarith
  have hT_lo : 2 * (H / (n : ℝ)) ^ 2 - 12 / (n : ℝ) ^ 2 ≤ T :=
    (uncoupled_pair_sum_bounds n hn).1
  have hT_hi : T ≤ 2 * (H / (n : ℝ)) ^ 2 := (uncoupled_pair_sum_bounds n hn).2
  have hS3_le : S3 / (n.factorial : ℝ) ≤ 32 / (n : ℝ) ^ 2 := third_moment_prob_le n hn
  have hup : (a399986 n : ℝ) / (n.factorial : ℝ) ≤
      1 - S1 / (n.factorial : ℝ) + S2 / (n.factorial : ℝ) := by
    have h := div_le_div_of_nonneg_right hbhi (le_of_lt hfac_pos)
    rw [add_div, sub_div, div_self hfac_ne] at h; exact h
  have hlo : 1 - S1 / (n.factorial : ℝ) + S2 / (n.factorial : ℝ) -
      S3 / (n.factorial : ℝ) ≤ (a399986 n : ℝ) / (n.factorial : ℝ) := by
    have h := div_le_div_of_nonneg_right hblo (le_of_lt hfac_pos)
    rw [sub_div, add_div, sub_div, div_self hfac_ne] at h; exact h
  rw [abs_le]
  refine ⟨by linarith [show (12 : ℝ) / (n : ℝ) ^ 2 + 8 / (n : ℝ) ^ 2 + 32 / (n : ℝ) ^ 2 =
      52 / (n : ℝ) ^ 2 by ring], ?_⟩
  have h40_52 : (40 : ℝ) / (n : ℝ) ^ 2 ≤ 52 / (n : ℝ) ^ 2 := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (by norm_num : (40 : ℝ) ≤ 52)
      (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity)
  linarith [show (4 : ℝ) / (n : ℝ) ^ 2 + 36 / (n : ℝ) ^ 2 = 40 / (n : ℝ) ^ 2 by ring]

private lemma exp_neg_quad_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) ∧
      (1 - x + x ^ 2 / 2) - Real.exp (-x) ≤ x ^ 3 / 6 := by
  have hf1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have hmono_nn : ∀ (f f' : ℝ → ℝ), f 0 = 0 →
      (∀ t : ℝ, HasDerivAt f (f' t) t) → (∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
    intro f f' hf0 hder hnn t ht
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hder s).continuousAt.continuousWithinAt)
        (fun s _ => (hder s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hder s).deriv]; exact hnn s (interior_subset hs))
    rw [← hf0]; exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := fun t => by
    exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have hf2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    hmono_nn (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (fun t => Real.exp (-t) - (1 - t)) (by simp)
      (fun t => by
        have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2)
          exact hp.congr_deriv (by ring)
        exact (h2.sub (hexp_d t)).congr_deriv (by ring)) hf1
  have hf3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    hmono_nn (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by simp)
      (fun t => by
        have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
            (-1 + t - t ^ 2 / 2) t := by
          have hp := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
          exact hp.congr_deriv (by ring)
        exact ((hexp_d t).sub h2).congr_deriv (by ring)) hf2
  exact ⟨hf2 x hx, by linarith [hf3 x hx]⟩

/-- Order-optimal four-term harmonic and Poisson-exponential asymptotic expansion of
`a399986 n / n!` with explicit zero-log-loss `O(1 / n^2)` remainder for all `n >= 2`, together
with all five extracted asymptotic limits identifying `1`, `2`, `2 * gamma`, `2`, and
`4 * gamma`. -/
theorem a399986_asymptotic_expansion :
    (∀ n : ℕ, 2 ≤ n →
      |(a399986 n : ℝ) / (n.factorial : ℝ) -
        (1 - 2 * (harmonic (n - 1) : ℝ) / (n : ℝ) +
          2 * ((harmonic (n - 1) : ℝ) / (n : ℝ)) ^ 2)| ≤ 64 / (n : ℝ) ^ 2 ∧
      |(a399986 n : ℝ) / (n.factorial : ℝ) -
        Real.exp (-2 * (harmonic (n - 1) : ℝ) / (n : ℝ))| ≤ 64 / (n : ℝ) ^ 2) ∧
    Tendsto (fun n : ℕ => (a399986 n : ℝ) / (n.factorial : ℝ)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ =>
      ((n : ℝ) / Real.log (n : ℝ)) * (1 - (a399986 n : ℝ) / (n.factorial : ℝ)))
      atTop (nhds 2) ∧
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (1 - (a399986 n : ℝ) / (n.factorial : ℝ)) - 2 * Real.log (n : ℝ))
      atTop (nhds (2 * Real.eulerMascheroniConstant)) ∧
    Tendsto (fun n : ℕ =>
      ((n : ℝ) / Real.log (n : ℝ)) ^ 2 *
        ((a399986 n : ℝ) / (n.factorial : ℝ) - 1 + 2 * (harmonic (n - 1) : ℝ) / (n : ℝ)))
      atTop (nhds 2) ∧
    Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ 2 / Real.log (n : ℝ)) *
        ((a399986 n : ℝ) / (n.factorial : ℝ) - 1 + 2 * (harmonic (n - 1) : ℝ) / (n : ℝ) -
          2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2))
      atTop (nhds (4 * Real.eulerMascheroniConstant)) := by
  have herr : ∀ n : ℕ, 2 ≤ n →
      |(a399986 n : ℝ) / (n.factorial : ℝ) -
        (1 - 2 * (harmonic (n - 1) : ℝ) / (n : ℝ) +
          2 * ((harmonic (n - 1) : ℝ) / (n : ℝ)) ^ 2)| ≤ 64 / (n : ℝ) ^ 2 := fun n hn =>
    le_trans (a399986_four_term_bound n hn) (by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (by norm_num : (52 : ℝ) ≤ 64)
        (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity))
  have hexp_all : ∀ n : ℕ, 2 ≤ n →
      |(a399986 n : ℝ) / (n.factorial : ℝ) -
        Real.exp (-2 * (harmonic (n - 1) : ℝ) / (n : ℝ))| ≤ 64 / (n : ℝ) ^ 2 := by
    intro n hn
    set H : ℝ := (harmonic (n - 1) : ℝ)
    set x : ℝ := 2 * H / (n : ℝ)
    have hH0 : 0 ≤ H := harmonic_nonneg' (n - 1)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨hd0, hd1⟩ := exp_neg_quad_bound (show 0 ≤ x by positivity)
    rw [show 1 - x + x ^ 2 / 2 = 1 - 2 * H / (n : ℝ) + 2 * (H / (n : ℝ)) ^ 2 by
      dsimp [x]; ring, show -x = -2 * H / (n : ℝ) by dsimp [x]; ring] at hd0 hd1
    have hx3 : x ^ 3 / 6 ≤ 6 / (n : ℝ) ^ 2 := by
      have hH3 : H ^ 3 ≤ 4 * (n : ℝ) := by
        have := harmonic_cube_le_four (n - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at this
      rw [show x ^ 3 / 6 = (4 / 3) * H ^ 3 / (n : ℝ) ^ 3 by dsimp [x]; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    have h52 := abs_le.mp (a399986_four_term_bound n hn)
    have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have hc1 : (52 : ℝ) / (n : ℝ) ^ 2 ≤ 64 / (n : ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (by norm_num : (52 : ℝ) ≤ 64) hnn
    have hc2 : (52 : ℝ) / (n : ℝ) ^ 2 + 6 / (n : ℝ) ^ 2 ≤ 64 / (n : ℝ) ^ 2 := by
      rw [show (52 : ℝ) / (n : ℝ) ^ 2 + 6 / (n : ℝ) ^ 2 = 58 / (n : ℝ) ^ 2 by ring]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (by norm_num : (58 : ℝ) ≤ 64) hnn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set γ : ℝ := Real.eulerMascheroniConstant
  have hinv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hharm_sub : Tendsto (fun n : ℕ => (harmonic (n - 1) : ℝ) - Real.log (n : ℝ))
      atTop (nhds γ) := by
    have h1 := Real.tendsto_harmonic_sub_log.comp (tendsto_sub_atTop_nat 1)
    have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have h0 := tendsto_const_nhds (x := (1 : ℝ)).sub hinv_nat
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn0]
    have hlog_r : Tendsto (fun n : ℕ => Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)))
        atTop (nhds 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
      rwa [Real.log_one] at h
    have hsum := h1.add hlog_r
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ha : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
    have hb : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [Function.comp]; rw [Real.log_div ha hb]; ring
  have hharm_div_log : Tendsto (fun n : ℕ => (harmonic (n - 1) : ℝ) / Real.log (n : ℝ))
      atTop (nhds 1) := by
    have h0 := (hharm_sub.mul hinv_log).add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [mul_zero, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlp : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    field_simp [hlp]; ring
  have hharm_div_n : Tendsto (fun n : ℕ => (harmonic (n - 1) : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
    have hsq0 : Tendsto (fun n : ℕ => Real.sqrt ((1 : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hinv_nat
      rwa [Real.sqrt_zero] at h
    refine squeeze_zero_norm' ?_ hsq0
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hH0 : (0 : ℝ) ≤ (harmonic (n - 1) : ℝ) := harmonic_nonneg' _
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hH2 : (harmonic (n - 1) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have := harmonic_sq_le_succ (n - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at this
    rw [Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (by positivity :
      (0 : ℝ) ≤ (harmonic (n - 1) : ℝ) / (n : ℝ))]
    exact Real.sqrt_le_sqrt (by rw [div_pow, div_le_div_iff₀ (by positivity) hnp]; nlinarith)
  have hharm_sq_div_n : Tendsto (fun n : ℕ => (harmonic (n - 1) : ℝ) ^ 2 / (n : ℝ))
      atTop (nhds 0) := by
    have hlog2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      exact h.congr fun n => by dsimp [Function.comp]; ring
    have hp := (hharm_div_log.pow 2).mul hlog2
    simp only [one_pow, mul_zero] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlp : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    field_simp [hlp]
  let err (n : ℕ) : ℝ := (a399986 n : ℝ) / (n.factorial : ℝ) -
    (1 - 2 * (harmonic (n - 1) : ℝ) / (n : ℝ) +
      2 * ((harmonic (n - 1) : ℝ) / (n : ℝ)) ^ 2)
  have hlim1 : Tendsto (fun n : ℕ => (a399986 n : ℝ) / (n.factorial : ℝ)) atTop (nhds 1) := by
    have he0 : Tendsto err atTop (nhds 0) := by
      have hb := (hinv_nat.pow 2).const_mul 64
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.norm_eq_abs]
      convert herr n hn using 1; ring
    have hm := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hharm_div_n.const_mul 2)).add
      ((hharm_div_n.pow 2).const_mul 2)).add he0
    rw [show (1 : ℝ) - 2 * 0 + 2 * 0 ^ 2 + 0 = 1 by norm_num] at hm
    exact hm.congr fun n => by dsimp [err]; ring
  have hlim2 : Tendsto (fun n : ℕ =>
      ((n : ℝ) / Real.log (n : ℝ)) * (1 - (a399986 n : ℝ) / (n.factorial : ℝ)))
      atTop (nhds 2) := by
    have he2 : Tendsto (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) * err n) atTop (nhds 0) := by
      have hb := (hinv_nat.mul hinv_log).const_mul 64
      simp only [mul_zero] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left (herr n (by omega)) (by positivity))
        (le_of_eq (by field_simp [ne_of_gt hnp, ne_of_gt hlp]))
    have hm := ((hharm_div_log.const_mul 2).sub
      ((hharm_div_log.const_mul 2).mul hharm_div_n)).sub he2
    rw [show (2 : ℝ) * 1 - 2 * 1 * 0 - 0 = 2 by norm_num] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hlp : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    dsimp [err]; field_simp [hnp, hlp]; ring
  have hlim3 : Tendsto (fun n : ℕ =>
      (n : ℝ) * (1 - (a399986 n : ℝ) / (n.factorial : ℝ)) - 2 * Real.log (n : ℝ))
      atTop (nhds (2 * γ)) := by
    have he3 : Tendsto (fun n : ℕ => (n : ℝ) * err n) atTop (nhds 0) := by
      have hb := hinv_nat.const_mul 64; simp only [mul_zero] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hnp]
      exact le_trans (mul_le_mul_of_nonneg_left (herr n hn) (le_of_lt hnp))
        (le_of_eq (by field_simp [ne_of_gt hnp]))
    have hm := ((hharm_sub.const_mul 2).sub (hharm_sq_div_n.const_mul 2)).sub he3
    rw [show 2 * γ - 2 * 0 - 0 = 2 * γ by ring] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [err]; field_simp [hnp]; ring
  have hlim4 : Tendsto (fun n : ℕ =>
      ((n : ℝ) / Real.log (n : ℝ)) ^ 2 *
        ((a399986 n : ℝ) / (n.factorial : ℝ) - 1 + 2 * (harmonic (n - 1) : ℝ) / (n : ℝ)))
      atTop (nhds 2) := by
    have he4 : Tendsto (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ 2 * err n)
        atTop (nhds 0) := by
      have hb := (hinv_log.pow 2).const_mul 64
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact le_trans (mul_le_mul_of_nonneg_left (herr n (by omega)) (sq_nonneg _))
        (le_of_eq (by field_simp [ne_of_gt hnp, ne_of_gt hlp]))
    have hm := ((hharm_div_log.pow 2).const_mul 2).add he4
    rw [show (2 : ℝ) * 1 ^ 2 + 0 = 2 by norm_num] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hlp : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    dsimp [err]; field_simp [hnp, hlp]; ring
  have hlim5 : Tendsto (fun n : ℕ =>
      ((n : ℝ) ^ 2 / Real.log (n : ℝ)) *
        ((a399986 n : ℝ) / (n.factorial : ℝ) - 1 + 2 * (harmonic (n - 1) : ℝ) / (n : ℝ) -
          2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2))
      atTop (nhds (4 * γ)) := by
    have he5 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log (n : ℝ)) * err n)
        atTop (nhds 0) := by
      have hb := hinv_log.const_mul 64; simp only [mul_zero] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left (herr n (by omega)) (by positivity))
        (le_of_eq (by field_simp [ne_of_gt hnp, ne_of_gt hlp]))
    have hm := ((hharm_sub.const_mul 2).mul
      (hharm_div_log.add (tendsto_const_nhds (x := (1 : ℝ))))).add he5
    rw [show 2 * γ * (1 + 1) + 0 = 4 * γ by ring] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hlp : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    dsimp [err]; field_simp [hnp, hlp]; ring
  exact ⟨fun n hn => ⟨herr n hn, hexp_all n hn⟩, hlim1, hlim2, hlim3, hlim4, hlim5⟩

end

end OeisA399986
