import BDS.Arithmetic
import BDS.Existence
import BDS.Floor
import BDS.Uniqueness

/-!
# The Bosma--Dekking--Steiner metallic-mean conjecture

The theorem below uses the source indexing: `n` begins at one and index zero
is irrelevant.  It proves the published floor formula for every positive
solution of the BDS recurrence, for every integer metallic parameter `k ≥ 1`.
-/

namespace BDS

open Trapping

noncomputable section

/-- Bosma--Dekking--Steiner Conjecture 20, for all metallic parameters. -/
theorem bds_conjecture {k : ℕ} (hk : 1 ≤ k) {s : ℕ → ℝ}
    (hsrec : ∀ n, 1 ≤ n →
      s n = T (k : ℝ) n (s (n + 1)))
    (hspos : ∀ n, 1 ≤ n → 0 < s n) :
    ∀ n, 1 ≤ n →
      ⌊s n⌋ =
        ⌊alpha (k : ℝ) * n -
          (1 + alpha (k : ℝ)) /
            Real.sqrt ((k : ℝ) ^ 2 + 4)⌋ := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Existence.exists_positive_trapped_bds hkR with
    ⟨r, hrrec, hrtrap, _hrpos⟩
  have hsr := Uniqueness.positive_bds_solution_unique
    hkR hsrec hspos hrrec hrtrap
  intro n hn
  have hrFloor : ⌊r n⌋ = ⌊x (k : ℝ) n⌋ := by
    apply floor_eq_of_mem_trap_of_integer_gap
    · exact (hrtrap n hn).1
    · exact (hrtrap n hn).2
    · intro m hm
      exact Arithmetic.integer_gap hk hn m hm
  rw [hsr n hn, hrFloor]
  congr 1
  simp only [x, beta, lambda]
  ring

end

end BDS
