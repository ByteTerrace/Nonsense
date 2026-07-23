import BDS.Trapping
import BDS.Existence

/-!
# Uniqueness of the positive BDS recurrence solution

An arbitrary positive solution need not be known a priori to lie in the
trapping intervals.  We compare it with the trapped solution constructed in
`Existence`.  The exact reciprocal difference contracts by a fixed factor
`1 / (k * alpha k) < 1`, while both terminal values grow at most linearly.
-/

namespace BDS.Uniqueness

open Filter Set Topology
open BDS.Trapping
open BDS.Existence

noncomputable section

/-- Positivity and the recurrence one index farther out give the denominator
lower bound used in the comparison contraction. -/
theorem positive_solution_succ_gt_k_mul
    {k : ℝ} (hk : 1 ≤ k) {s : ℕ → ℝ}
    (hrec : ∀ n, 1 ≤ n → s n = T k n (s (n + 1)))
    (hpos : ∀ n, 1 ≤ n → 0 < s n) (j : ℕ) (hj : 1 ≤ j) :
    k * (j : ℝ) < s (j + 1) := by
  have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hden : 0 < s (j + 2) := hpos (j + 2) (by omega)
  have hfrac : 0 < ((j + 1 : ℕ) : ℝ) ^ 2 / s (j + 2) :=
    div_pos (sq_pos_of_pos hj1pos) hden
  have hbase : k * (j : ℝ) ≤ k * ((j + 1 : ℕ) : ℝ) - 1 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    nlinarith
  rw [hrec (j + 1) (by omega), T]
  exact hbase.trans_lt (lt_add_of_pos_right _ hfrac)

/-- Every positive recurrence solution has a uniform linear upper bound. -/
theorem positive_solution_lt_linear
    {k : ℝ} (hk : 1 ≤ k) {s : ℕ → ℝ}
    (hrec : ∀ n, 1 ≤ n → s n = T k n (s (n + 1)))
    (hpos : ∀ n, 1 ≤ n → 0 < s n) (n : ℕ) (hn : 1 ≤ n) :
    s n < (k + 1) * (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hsnextPos : 0 < s (n + 1) := hpos (n + 1) (by omega)
  have hsnextK : k * (n : ℝ) < s (n + 1) :=
    positive_solution_succ_gt_k_mul hk hrec hpos n hn
  have hn_le_kn : (n : ℝ) ≤ k * (n : ℝ) := by nlinarith
  have hn_lt_next : (n : ℝ) < s (n + 1) := hn_le_kn.trans_lt hsnextK
  have hdiv : (n : ℝ) ^ 2 / s (n + 1) < (n : ℝ) := by
    apply (div_lt_iff₀ hsnextPos).2
    nlinarith [mul_lt_mul_of_pos_left hn_lt_next hnpos]
  rw [hrec n hn, T]
  nlinarith

/-- The strict lower trapping bound implies positivity at every positive
index. -/
theorem trapped_solution_pos
    {k : ℝ} (hk : 1 ≤ k) {r : ℕ → ℝ}
    (hrtrap : ∀ n, 1 ≤ n →
      r n ∈ Ioo (x k n) (x k n + C k / n))
    (n : ℕ) (hn : 1 ≤ n) : 0 < r n := by
  have hx : 0 < x k n := by
    simpa [Nat.sub_add_cancel hn] using x_pos hk (n - 1)
  exact hx.trans (hrtrap n hn).1

/-- One backward recurrence step contracts the difference between an arbitrary
positive solution and a trapped solution. -/
theorem comparison_step
    {k : ℝ} (hk : 1 ≤ k) {s r : ℕ → ℝ}
    (hsrec : ∀ n, 1 ≤ n → s n = T k n (s (n + 1)))
    (hspos : ∀ n, 1 ≤ n → 0 < s n)
    (hrrec : ∀ n, 1 ≤ n → r n = T k n (r (n + 1)))
    (hrtrap : ∀ n, 1 ≤ n →
      r n ∈ Ioo (x k n) (x k n + C k / n))
    (j : ℕ) (hj : 1 ≤ j) :
    dist (s j) (r j) ≤
      (1 / (k * alpha k)) * dist (s (j + 1)) (r (j + 1)) := by
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hapos : 0 < alpha k := alpha_pos hk
  have hcpos : 0 < c k := c_pos hk
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hsnextPos : 0 < s (j + 1) := hspos (j + 1) (by omega)
  have hrnextPos : 0 < r (j + 1) :=
    trapped_solution_pos hk hrtrap (j + 1) (by omega)
  have hsLower : k * (j : ℝ) < s (j + 1) :=
    positive_solution_succ_gt_k_mul hk hsrec hspos j hj
  have hrLower : alpha k * (j : ℝ) < r (j + 1) := by
    have hx := (hrtrap (j + 1) (by omega)).1
    rw [x_succ] at hx
    linarith
  have hprod :
      (k * (j : ℝ)) * (alpha k * (j : ℝ)) <
        s (j + 1) * r (j + 1) := by
    calc
      (k * (j : ℝ)) * (alpha k * (j : ℝ)) <
          s (j + 1) * (alpha k * (j : ℝ)) :=
        mul_lt_mul_of_pos_right hsLower (by positivity)
      _ < s (j + 1) * r (j + 1) :=
        mul_lt_mul_of_pos_left hrLower hsnextPos
  have hprod' :
      (j : ℝ) ^ 2 * (k * alpha k) < s (j + 1) * r (j + 1) := by
    calc
      (j : ℝ) ^ 2 * (k * alpha k) =
          (k * (j : ℝ)) * (alpha k * (j : ℝ)) := by ring
      _ < s (j + 1) * r (j + 1) := hprod
  have hfactorNonneg :
      0 ≤ (j : ℝ) ^ 2 / (s (j + 1) * r (j + 1)) := by positivity
  have hfactor :
      (j : ℝ) ^ 2 / (s (j + 1) * r (j + 1)) <
        1 / (k * alpha k) := by
    apply (div_lt_div_iff₀ (mul_pos hsnextPos hrnextPos)
      (mul_pos hkpos hapos)).2
    simpa only [one_mul] using hprod'
  have hdiff :
      s j - r j =
        ((j : ℝ) ^ 2 / (s (j + 1) * r (j + 1))) *
          (r (j + 1) - s (j + 1)) := by
    rw [hsrec j hj, hrrec j hj, T, T]
    field_simp [hsnextPos.ne', hrnextPos.ne']
    ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_mul,
    abs_of_nonneg hfactorNonneg, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right hfactor.le (abs_nonneg _)

/-- Every positive solution agrees, at every positive index, with any trapped
solution furnished by `Existence`. -/
theorem positive_bds_solution_unique
    {k : ℝ} (hk : 1 ≤ k) {s r : ℕ → ℝ}
    (hsrec : ∀ n, 1 ≤ n → s n = T k n (s (n + 1)))
    (hspos : ∀ n, 1 ≤ n → 0 < s n)
    (hrrec : ∀ n, 1 ≤ n → r n = T k n (r (n + 1)))
    (hrtrap : ∀ n, 1 ≤ n →
      r n ∈ Ioo (x k n) (x k n + C k / n)) :
    ∀ n, 1 ≤ n → s n = r n := by
  intro n hn
  let rho : ℝ := 1 / (k * alpha k)
  let A : ℝ := 2 * (k + 1)
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hapos : 0 < alpha k := alpha_pos hk
  have hka : 1 < k * alpha k := by
    have haone := alpha_gt_one hk
    nlinarith [mul_lt_mul_of_pos_left haone hkpos]
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    positivity
  have hrhoOne : rho < 1 := by
    dsimp [rho]
    exact (div_lt_one (mul_pos hkpos hapos)).2 hka
  have hrpos : ∀ j, 1 ≤ j → 0 < r j := fun j hj =>
    trapped_solution_pos hk hrtrap j hj
  have hstep : ∀ j, 1 ≤ j →
      dist (s j) (r j) ≤ rho * dist (s (j + 1)) (r (j + 1)) := by
    intro j hj
    exact comparison_step hk hsrec hspos hrrec hrtrap j hj
  have hterminal : ∀ j, 1 ≤ j → dist (s j) (r j) ≤ A * (j : ℝ) := by
    intro j hj
    have hsUpper := positive_solution_lt_linear hk hsrec hspos j hj
    have hrUpper := positive_solution_lt_linear hk hrrec hrpos j hj
    rw [Real.dist_eq]
    calc
      |s j - r j| ≤ |s j| + |r j| := abs_sub _ _
      _ = s j + r j := by rw [abs_of_pos (hspos j hj), abs_of_pos (hrpos j hj)]
      _ ≤ A * (j : ℝ) := by
        dsimp [A]
        linarith
  have hiterate : ∀ m,
      dist (s n) (r n) ≤ rho ^ m * dist (s (n + m)) (r (n + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        calc
          dist (s n) (r n) ≤ rho ^ m * dist (s (n + m)) (r (n + m)) := ihm
          _ ≤ rho ^ m * (rho * dist (s (n + m + 1)) (r (n + m + 1))) :=
            mul_le_mul_of_nonneg_left (hstep (n + m) (by omega))
              (pow_nonneg hrho _)
          _ = rho ^ (m + 1) * dist (s (n + (m + 1))) (r (n + (m + 1))) := by
            simp only [pow_succ, mul_assoc, Nat.add_assoc]
  have hbound : ∀ m,
      dist (s n) (r n) ≤ rho ^ m * (A * ((n + m : ℕ) : ℝ)) := by
    intro m
    calc
      dist (s n) (r n) ≤
          rho ^ m * dist (s (n + m)) (r (n + m)) := hiterate m
      _ ≤ rho ^ m * (A * ((n + m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hterminal (n + m) (by omega))
          (pow_nonneg hrho _)
  have hpowLimit : Tendsto (fun m : ℕ => rho ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrho hrhoOne
  have hlinearLimit : Tendsto
      (fun m : ℕ => rho ^ m * (A * ((n + m : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hself := tendsto_self_mul_const_pow_of_lt_one hrho hrhoOne
    have hsum : Tendsto
        (fun m : ℕ => rho ^ m * (A * (n : ℝ)) +
          ((m : ℝ) * rho ^ m) * A) atTop
          (𝓝 (0 * (A * (n : ℝ)) + 0 * A)) :=
      (hpowLimit.mul_const (A * (n : ℝ))).add (hself.mul_const A)
    have hfun :
        (fun m : ℕ => rho ^ m * (A * ((n + m : ℕ) : ℝ))) =
          (fun m : ℕ => rho ^ m * (A * (n : ℝ)) +
            ((m : ℝ) * rho ^ m) * A) := by
      funext m
      push_cast
      ring
    rw [hfun]
    simpa only [zero_mul, zero_add] using hsum
  have hzero : dist (s n) (r n) = 0 := by
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlinearLimit hbound
    · exact dist_nonneg
  exact dist_eq_zero.mp hzero

/-- Consequently any two positive solutions of the BDS recurrence agree on
all positive indices.  The value at index zero is deliberately unconstrained. -/
theorem positive_bds_solutions_agree
    {k : ℝ} (hk : 1 ≤ k) {s t : ℕ → ℝ}
    (hsrec : ∀ n, 1 ≤ n → s n = T k n (s (n + 1)))
    (hspos : ∀ n, 1 ≤ n → 0 < s n)
    (htrec : ∀ n, 1 ≤ n → t n = T k n (t (n + 1)))
    (htpos : ∀ n, 1 ≤ n → 0 < t n) :
    ∀ n, 1 ≤ n → s n = t n := by
  rcases exists_positive_trapped_bds hk with ⟨r, hrrec, hrtrap, _⟩
  have hsr := positive_bds_solution_unique hk hsrec hspos hrrec hrtrap
  have htr := positive_bds_solution_unique hk htrec htpos hrrec hrtrap
  intro n hn
  exact (hsr n hn).trans (htr n hn).symm

end

end BDS.Uniqueness
