import Mathlib

/-!
# Compactness and uniqueness for backward recurrences

This file isolates the analytic step used by the Bosma--Dekking--Steiner
recurrence.  The maps and trapping sets are abstract: an arithmetic file only
has to prove compactness of the traps, continuity of the backward maps, and the
existence of every finite backward tail.
-/

namespace BDS

open Filter Set Topology

/-- A sequence is trapped by `J` and solves the backward recurrence induced by
`T` at every index. -/
def TrappedSolution (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ) (s : ℕ → ℝ) : Prop :=
  (∀ n, s n ∈ J n) ∧ ∀ n, s n = T n (s (n + 1))

/-- Compact finite-tail principle for a backward recurrence.

The finite witness at depth `N` only has to lie in the traps through coordinate
`N` and satisfy the recurrence strictly before `N`.  Coordinates after `N` are
irrelevant.  The proof pads them with arbitrary points of the compact traps,
then uses Tychonoff compactness and the finite-intersection property. -/
theorem exists_trappedSolution_of_finite_backward_tails
    (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ)
    (hJcompact : ∀ n, IsCompact (J n))
    (hTcontinuous : ∀ n, Continuous (T n))
    (hfinite : ∀ N, ∃ x : ℕ → ℝ,
      (∀ n, n ≤ N → x n ∈ J n) ∧
      ∀ n, n < N → x n = T n (x (n + 1))) :
    ∃ s, TrappedSolution J T s := by
  let K : Set (ℕ → ℝ) := {x | ∀ n, x n ∈ J n}
  let C : ℕ → Set (ℕ → ℝ) := fun n =>
    {x | x n = T n (x (n + 1))}
  have hJnonempty : ∀ n, (J n).Nonempty := by
    intro n
    rcases hfinite n with ⟨x, hx, _⟩
    exact ⟨x n, hx n le_rfl⟩
  choose d hd using hJnonempty
  have hKcompact : IsCompact K := by
    simpa [K] using isCompact_pi_infinite hJcompact
  have hCclosed : ∀ n, IsClosed (C n) := by
    intro n
    exact isClosed_eq (continuous_apply n)
      ((hTcontinuous n).comp (continuous_apply (n + 1)))
  have hfiniteIntersection : ∀ u : Finset ℕ,
      (K ∩ ⋂ n ∈ u, C n).Nonempty := by
    intro u
    let N := u.sup id + 1
    rcases hfinite N with ⟨x, hxJ, hxT⟩
    let y : ℕ → ℝ := fun n => if n ≤ N then x n else d n
    have hyJ : y ∈ K := by
      intro n
      by_cases hn : n ≤ N
      · simpa [y, hn] using hxJ n hn
      · simpa [y, hn] using hd n
    refine ⟨y, hyJ, ?_⟩
    simp only [mem_iInter]
    intro n hn
    have hnSup : n ≤ u.sup id := by
      simpa using (Finset.le_sup (f := id) hn)
    have hnN : n < N := by
      exact hnSup.trans_lt (Nat.lt_succ_self _)
    have hnLeN : n ≤ N := hnN.le
    have hnSuccLeN : n + 1 ≤ N := by
      simpa [N] using Nat.succ_le_succ hnSup
    change y n = T n (y (n + 1))
    simpa [y, hnLeN, hnSuccLeN] using hxT n hnN
  rcases hKcompact.inter_iInter_nonempty C hCclosed hfiniteIntersection with
    ⟨s, hsK, hsC⟩
  refine ⟨s, hsK, ?_⟩
  intro n
  exact mem_iInter.mp hsC n

/-- Interval-specialized finite-tail existence.  A positive lower endpoint
makes every coordinate of the resulting solution positive. -/
theorem exists_positive_trappedSolution_in_Icc_of_finite_backward_tails
    (lower upper : ℕ → ℝ) (T : ℕ → ℝ → ℝ)
    (hlower : ∀ n, 0 < lower n)
    (hTcontinuous : ∀ n, Continuous (T n))
    (hfinite : ∀ N, ∃ x : ℕ → ℝ,
      (∀ n, n ≤ N → x n ∈ Icc (lower n) (upper n)) ∧
      ∀ n, n < N → x n = T n (x (n + 1))) :
    ∃ s, TrappedSolution (fun n => Icc (lower n) (upper n)) T s ∧
      ∀ n, 0 < s n := by
  rcases exists_trappedSolution_of_finite_backward_tails
      (J := fun n => Icc (lower n) (upper n)) (T := T)
      (fun _ => isCompact_Icc) hTcontinuous hfinite with ⟨s, hs⟩
  refine ⟨s, hs, ?_⟩
  intro n
  exact (hlower n).trans_le (hs.1 n).1

/-- A trapped solution lies in the interior traps whenever one recurrence step
maps the next closed trap into that interior. -/
theorem TrappedSolution.mem_interior_of_mapsTo
    {J : ℕ → Set ℝ} {T : ℕ → ℝ → ℝ} {s : ℕ → ℝ}
    (hs : TrappedSolution J T s)
    (hinterior : ∀ n, MapsTo (T n) (J (n + 1)) (interior (J n))) :
    ∀ n, s n ∈ interior (J n) := by
  intro n
  rw [hs.2 n]
  exact hinterior n (hs.1 (n + 1))

/-- Uniform contraction makes a trapped solution unique.  The traps only need
a common diameter bound; no completeness assumption is needed because both
solutions are already given. -/
theorem trappedSolution_unique_of_uniform_contraction
    (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ) (q D : ℝ)
    (hq : 0 ≤ q) (hq_one : q < 1)
    (hdiam : ∀ n ⦃x y : ℝ⦄, x ∈ J n → y ∈ J n → dist x y ≤ D)
    (hcontract : ∀ n ⦃x y : ℝ⦄, x ∈ J (n + 1) → y ∈ J (n + 1) →
      dist (T n x) (T n y) ≤ q * dist x y)
    ⦃s t : ℕ → ℝ⦄ (hs : TrappedSolution J T s)
    (ht : TrappedSolution J T t) : s = t := by
  funext n
  have hpow : ∀ m n, dist (s n) (t n) ≤ q ^ m * D := by
    intro m
    induction m with
    | zero =>
        intro i
        simpa using hdiam i (hs.1 i) (ht.1 i)
    | succ m ihm =>
        intro i
        calc
          dist (s i) (t i) = dist (T i (s (i + 1))) (T i (t (i + 1))) := by
            rw [hs.2 i, ht.2 i]
          _ ≤ q * dist (s (i + 1)) (t (i + 1)) :=
            hcontract i (hs.1 (i + 1)) (ht.1 (i + 1))
          _ ≤ q * (q ^ m * D) := mul_le_mul_of_nonneg_left (ihm (i + 1)) hq
          _ = q ^ (m + 1) * D := by ring
  have hlimit : Tendsto (fun m : ℕ => q ^ m * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq_one).mul_const D
  have hzero : dist (s n) (t n) = 0 := by
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlimit
        (fun m => hpow m n)
    · exact dist_nonneg
  exact dist_eq_zero.mp hzero

/-- Existence and uniqueness packaged together for downstream recurrence files. -/
theorem existsUnique_trappedSolution_of_finite_tails_and_contraction
    (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ) (q D : ℝ)
    (hJcompact : ∀ n, IsCompact (J n))
    (hTcontinuous : ∀ n, Continuous (T n))
    (hfinite : ∀ N, ∃ x : ℕ → ℝ,
      (∀ n, n ≤ N → x n ∈ J n) ∧
      ∀ n, n < N → x n = T n (x (n + 1)))
    (hq : 0 ≤ q) (hq_one : q < 1)
    (hdiam : ∀ n ⦃x y : ℝ⦄, x ∈ J n → y ∈ J n → dist x y ≤ D)
    (hcontract : ∀ n ⦃x y : ℝ⦄, x ∈ J (n + 1) → y ∈ J (n + 1) →
      dist (T n x) (T n y) ≤ q * dist x y) :
    ∃! s, TrappedSolution J T s := by
  rcases exists_trappedSolution_of_finite_backward_tails J T hJcompact
      hTcontinuous hfinite with ⟨s, hs⟩
  refine ⟨s, hs, ?_⟩
  intro t ht
  exact trappedSolution_unique_of_uniform_contraction J T q D hq hq_one
    hdiam hcontract ht hs

end BDS
