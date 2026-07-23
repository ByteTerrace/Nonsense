import Mathlib

/-!
# The final floor step for the BDS conjecture

This file isolates the order-theoretic part of the argument.  If `y` lies
strictly above `x`, while every integer above `x` lies strictly above `y`,
then `x` and `y` have the same floor.
-/

namespace BDS

theorem floor_eq_of_lt_of_integer_gap {x y : ℝ}
    (hxy : x < y)
    (hgap : ∀ m : ℤ, x < (m : ℝ) → y < (m : ℝ)) :
    ⌊y⌋ = ⌊x⌋ := by
  apply Int.floor_eq_iff.mpr
  constructor
  · exact (Int.floor_le x).trans hxy.le
  · by_contra hnot
    have hm_le : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ y := by
      simpa using (le_of_not_gt hnot)
    have hx_m : x < ((⌊x⌋ + 1 : ℤ) : ℝ) := by
      norm_num
    exact (not_lt_of_ge hm_le) (hgap (⌊x⌋ + 1) hx_m)

/-- The form used by the BDS proof: `y` is in a right-hand trap of width `w`,
and every integer above `x` is farther away than that width. -/
theorem floor_eq_of_mem_trap_of_integer_gap {x y w : ℝ}
    (hxy : x < y)
    (hyw : y < x + w)
    (hgap : ∀ m : ℤ, x < (m : ℝ) → w < (m : ℝ) - x) :
    ⌊y⌋ = ⌊x⌋ := by
  apply floor_eq_of_lt_of_integer_gap hxy
  intro m hxm
  linarith [hyw, hgap m hxm]

end BDS
