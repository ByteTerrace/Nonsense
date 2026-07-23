import BDS.Trapping
import BDS.FiniteTail
import BDS.Recurrence

/-!
# Existence of the trapped BDS solution

The recurrence map contains division and is not continuous at zero.  To use the
compact finite-tail theorem without making a false global-continuity claim, we
compose its denominator with a continuous positive cutoff.  The cutoff is the
lower endpoint of the next trapping interval, so the extended map agrees with
the original recurrence on every point that enters the construction.
-/

namespace BDS.Existence

open Set
open BDS
open BDS.Trapping

noncomputable section

/-- The positive-index traps, reindexed by `ℕ`: coordinate `n` represents the
original BDS index `n + 1`. -/
def positiveJ (k : ℝ) (n : ℕ) : Set ℝ := J k (n + 1)

/-- The positive-index recurrence under the same reindexing. -/
def positiveT (k : ℝ) (n : ℕ) (y : ℝ) : ℝ := T k (n + 1) y

/-- A globally continuous extension of `positiveT`.  On the next trap the
maximum is its first argument, so this agrees exactly with `positiveT`. -/
def positiveTContinuous (k : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  T k (n + 1) (max y (x k (n + 2)))

theorem positiveJ_nonempty {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    (positiveJ k n).Nonempty := by
  have hx := x_pos hk n
  have hC := C_pos hk
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨x k (n + 1), ?_⟩
  rw [positiveJ, J]
  exact ⟨le_rfl, le_add_of_nonneg_right (le_of_lt (div_pos hC hn))⟩

theorem positiveTContinuous_continuous {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    Continuous (positiveTContinuous k n) := by
  have hx : 0 < x k (n + 2) := by
    simpa [Nat.add_assoc] using x_pos hk (n + 1)
  have hmax : Continuous (fun y : ℝ => max y (x k (n + 2))) :=
    continuous_id.max continuous_const
  have hne : ∀ y : ℝ, max y (x k (n + 2)) ≠ 0 := by
    intro y
    exact ne_of_gt (hx.trans_le (le_max_right y (x k (n + 2))))
  simpa only [positiveTContinuous, T] using
    (continuous_const.add (continuous_const.div hmax hne))

theorem positiveTContinuous_eq_positiveT_of_mem {k : ℝ} (n : ℕ) {y : ℝ}
    (hy : y ∈ positiveJ k (n + 1)) :
    positiveTContinuous k n y = positiveT k n y := by
  have hxy : x k (n + 2) ≤ y := by
    simpa [positiveJ, J, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy.1
  rw [positiveTContinuous, positiveT, max_eq_left hxy]

theorem positiveTContinuous_mapsTo {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    MapsTo (positiveTContinuous k n) (positiveJ k (n + 1)) (positiveJ k n) := by
  intro y hy
  rw [positiveTContinuous_eq_positiveT_of_mem n hy]
  have hstrict := T_mapsTo_J_strictInterior hk (n := n + 1) (by omega) hy
  rw [positiveJ, J]
  exact ⟨hstrict.1.le, hstrict.2.le⟩

theorem exists_shifted_positive_trapped_bds {k : ℝ} (hk : 1 ≤ k) :
    ∃ u : ℕ → ℝ,
      (∀ n, u n ∈ Set.Ioo (x k (n + 1))
        (x k (n + 1) + C k / ((n + 1 : ℕ) : ℝ))) ∧
      (∀ n, u n = positiveT k n (u (n + 1))) ∧
      ∀ n, 0 < u n := by
  have hfinite : ∀ N, ∃ u : ℕ → ℝ,
      (∀ n, n ≤ N → u n ∈ positiveJ k n) ∧
      ∀ n, n < N → u n = positiveTContinuous k n (u (n + 1)) :=
    exists_initial_finite_backward_tails_of_mapsTo
      (positiveJ k) (positiveTContinuous k)
      (positiveJ_nonempty hk) (positiveTContinuous_mapsTo hk)
  rcases exists_trappedSolution_of_finite_backward_tails
      (positiveJ k) (positiveTContinuous k)
      (fun n => by rw [positiveJ, J]; exact isCompact_Icc)
      (positiveTContinuous_continuous hk) hfinite with ⟨u, huJ, huT⟩
  have hrec : ∀ n, u n = positiveT k n (u (n + 1)) := by
    intro n
    rw [huT n, positiveTContinuous_eq_positiveT_of_mem n (huJ (n + 1))]
  have hstrict : ∀ n, u n ∈ Set.Ioo (x k (n + 1))
      (x k (n + 1) + C k / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    rw [hrec n]
    exact T_mapsTo_J_strictInterior hk (n := n + 1) (by omega) (huJ (n + 1))
  refine ⟨u, hstrict, hrec, ?_⟩
  intro n
  exact (x_pos hk n).trans (hstrict n).1

/-- Existence in the source indexing.  Index zero is intentionally left
irrelevant; all statements begin at the positive BDS index `n`. -/
theorem exists_positive_trapped_bds {k : ℝ} (hk : 1 ≤ k) :
    ∃ s : ℕ → ℝ,
      (∀ n, 1 ≤ n → s n = T k n (s (n + 1))) ∧
      (∀ n, 1 ≤ n → s n ∈ Set.Ioo (x k n) (x k n + C k / n)) ∧
      ∀ n, 1 ≤ n → 0 < s n := by
  rcases exists_shifted_positive_trapped_bds hk with ⟨u, huJ, huT, hupos⟩
  let s : ℕ → ℝ := fun n => u (n - 1)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro n hn
    simpa [s, positiveT, Nat.sub_add_cancel hn] using huT (n - 1)
  · intro n hn
    simpa [s, Nat.sub_add_cancel hn] using huJ (n - 1)
  · intro n hn
    simpa [s, Nat.sub_add_cancel hn] using hupos (n - 1)

end

end BDS.Existence
