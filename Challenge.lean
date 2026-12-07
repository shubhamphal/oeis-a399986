module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

set_option maxSynthPendingDepth 3

/-!
# Challenge Declarations for OEIS A399986

Standalone public definitions and target theorem statements for the formalization of OEIS
sequence A399986 (distinct `3`-inversion sets in symmetric groups and Wilf-equivalence with
short mesh patterns Nr. 59 and Nr. 60).
-/

namespace OeisA399986

open Filter Finset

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
  sorry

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
  sorry

/-- Theorem 3 (Sara Billey's OEIS A399986 conjecture; Billey, Chau, and Liu, arXiv:2610.31795,
Section 5, Problem (a) for `k = 3`): for every `n >= 0`, the number of distinct `3`-inversion
sets in the symmetric group on `n` elements equals the number of permutations avoiding the
length-`2` mesh pattern Nr. 59 and the number avoiding Nr. 60 in Table 12 of Hilmarsson,
Jonsdottir, Sigurdardottir, Vidarsdottir, and Ulfarsson (2015). -/
theorem oeis_a399986 :
    ∀ n : ℕ, a399986 n = meshAvoidCount meshPattern59 n ∧
      a399986 n = meshAvoidCount meshPattern60 n := by
  sorry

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
  sorry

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
  sorry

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
          invKSet k v = I → inv2Set v ⊆ inv2Set u → v = u)) := by
  sorry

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
  sorry

end OeisA399986
