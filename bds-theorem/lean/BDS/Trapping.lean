import Mathlib

/-!
# Interval trapping for the Bosma--Dekking--Steiner recurrence

This file isolates the analytic/algebraic part of the proposed proof.  For the
metallic parameter `k`, it defines the affine approximation `x`, the error
constant `C`, and the backward recurrence `T`.  The main theorem states that
`T n` sends the closed error interval at `n + 1` into the strict interior of
the error interval at `n`.
-/

namespace BDS.Trapping

noncomputable section

def lambda (k : ℝ) : ℝ := Real.sqrt (k ^ 2 + 4)

def alpha (k : ℝ) : ℝ := (k + lambda k) / 2

def beta (k : ℝ) : ℝ := -(1 + alpha k) / lambda k

def c (k : ℝ) : ℝ := alpha k + beta k

def C (k : ℝ) : ℝ := c k ^ 2 / alpha k ^ 3

def x (k : ℝ) (n : ℕ) : ℝ := alpha k * n + beta k

def T (k : ℝ) (n : ℕ) (y : ℝ) : ℝ := k * n - 1 + n ^ 2 / y

def J (k : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (x k n) (x k n + C k / n)

theorem lambda_sq (k : ℝ) : lambda k ^ 2 = k ^ 2 + 4 := by
  rw [lambda, Real.sq_sqrt]
  nlinarith [sq_nonneg k]

theorem lambda_pos (k : ℝ) : 0 < lambda k := by
  rw [lambda]
  exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg k])

theorem alpha_quadratic (k : ℝ) : alpha k ^ 2 = k * alpha k + 1 := by
  rw [alpha]
  nlinarith [lambda_sq k]

theorem lambda_eq (k : ℝ) : lambda k = 2 * alpha k - k := by
  rw [alpha]
  ring

theorem alpha_pos {k : ℝ} (hk : 1 ≤ k) : 0 < alpha k := by
  have hl := lambda_pos k
  rw [alpha]
  positivity

theorem alpha_gt_one {k : ℝ} (hk : 1 ≤ k) : 1 < alpha k := by
  have hl_sq := lambda_sq k
  have hl := lambda_pos k
  have hkl : k < lambda k := by nlinarith
  rw [alpha]
  linarith

theorem k_sub_alpha {k : ℝ} (hk : 1 ≤ k) :
    k - alpha k = -(1 / alpha k) := by
  have ha := alpha_pos hk
  have hq := alpha_quadratic k
  field_simp
  nlinarith

theorem c_mul_lambda {k : ℝ} (hk : 1 ≤ k) :
    c k * lambda k = alpha k * (alpha k - 1) := by
  have hl := lambda_pos k
  have hq := alpha_quadratic k
  have hle := lambda_eq k
  rw [c, beta]
  field_simp
  nlinarith

theorem c_pos {k : ℝ} (hk : 1 ≤ k) : 0 < c k := by
  have hl := lambda_pos k
  have ha := alpha_gt_one hk
  have hc := c_mul_lambda hk
  nlinarith [mul_pos (show 0 < alpha k by linarith) (sub_pos.mpr ha)]

theorem C_pos {k : ℝ} (hk : 1 ≤ k) : 0 < C k := by
  have hc := c_pos hk
  have ha := alpha_pos hk
  rw [C]
  positivity

theorem c_lt_alpha {k : ℝ} (hk : 1 ≤ k) : c k < alpha k := by
  have hl := lambda_pos k
  have ha := alpha_gt_one hk
  have hc := c_mul_lambda hk
  have hla : alpha k < lambda k := by
    rw [lambda_eq]
    have hka : k < alpha k := by
      rw [alpha]
      have hkl : k < lambda k := by
        have hs := lambda_sq k
        have hp := lambda_pos k
        nlinarith
      linarith
    linarith
  have hm : alpha k * (alpha k - 1) < alpha k * lambda k :=
    mul_lt_mul_of_pos_left (by linarith) (alpha_pos hk)
  rw [← hc] at hm
  by_contra h
  have hca : alpha k ≤ c k := le_of_not_gt h
  have hmul : alpha k * lambda k ≤ c k * lambda k :=
    mul_le_mul_of_nonneg_right hca (le_of_lt hl)
  linarith

theorem lambda_mul_alpha (k : ℝ) :
    lambda k * alpha k = alpha k ^ 2 + 1 := by
  have hq := alpha_quadratic k
  rw [lambda_eq]
  nlinarith

theorem alpha_sub_c_sub_one {k : ℝ} (hk : 1 ≤ k) :
    alpha k - c k - 1 = c k / alpha k ^ 2 := by
  have ha := alpha_pos hk
  have hl := lambda_pos k
  have hc := c_mul_lambda hk
  have hla := lambda_mul_alpha k
  have hc' := congrArg (fun z : ℝ => z * alpha k) hc
  dsimp only at hc'
  rw [mul_assoc, hla] at hc'
  field_simp
  nlinarith [hc']

theorem x_succ (k : ℝ) (n : ℕ) :
    x k (n + 1) = alpha k * n + c k := by
  simp only [x, c, Nat.cast_add, Nat.cast_one]
  ring

theorem x_pos {k : ℝ} (hk : 1 ≤ k) (n : ℕ) : 0 < x k (n + 1) := by
  rw [x_succ]
  have ha := alpha_pos hk
  have hc := c_pos hk
  positivity

theorem drift_sub_x {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    k * n - 1 - x k n = -(n : ℝ) / alpha k + c k / alpha k ^ 2 := by
  have hb : beta k = c k - alpha k := by
    rw [c]
    ring
  rw [x, hb]
  calc
    k * (n : ℝ) - 1 - (alpha k * n + (c k - alpha k)) =
        (k - alpha k) * n + (alpha k - c k - 1) := by ring
    _ = -(n : ℝ) / alpha k + c k / alpha k ^ 2 := by
      rw [k_sub_alpha hk, alpha_sub_c_sub_one hk]
      ring

theorem left_endpoint_numerator {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    (k * n - 1 - x k n) * x k (n + 1) + n ^ 2 =
      c k ^ 2 / alpha k ^ 2 := by
  rw [drift_sub_x hk, x_succ]
  have ha := alpha_pos hk
  field_simp
  ring

theorem T_left_endpoint_sub_x {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    T k n (x k (n + 1)) - x k n =
      C k / ((n : ℝ) + c k / alpha k) := by
  have hx := x_pos hk n
  have ha := alpha_pos hk
  calc
    T k n (x k (n + 1)) - x k n =
        ((k * n - 1 - x k n) * x k (n + 1) + n ^ 2) /
          x k (n + 1) := by
            rw [T]
            field_simp
            ring
    _ = (c k ^ 2 / alpha k ^ 2) / x k (n + 1) := by
          rw [left_endpoint_numerator hk]
    _ = C k / ((n : ℝ) + c k / alpha k) := by
          rw [x_succ, C]
          field_simp

theorem T_left_endpoint_mem_interior {k : ℝ} (hk : 1 ≤ k)
    {n : ℕ} (hn : 1 ≤ n) :
    T k n (x k (n + 1)) ∈
      Set.Ioo (x k n) (x k n + C k / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have ha := alpha_pos hk
  have hc := c_pos hk
  have hC := C_pos hk
  have hden : 0 < (n : ℝ) + c k / alpha k := by positivity
  rw [Set.mem_Ioo, ← sub_pos, ← sub_lt_iff_lt_add', T_left_endpoint_sub_x hk]
  constructor
  · positivity
  · apply (div_lt_div_iff₀ hden hn0).2
    nlinarith [div_pos hc ha]

theorem alpha_cube_gap_pos {k : ℝ} (hk : 1 ≤ k) :
    0 < alpha k ^ 3 - alpha k := by
  have ha := alpha_gt_one hk
  have hp : 0 < alpha k * (alpha k - 1) * (alpha k + 1) := by positivity
  nlinarith

theorem upper_endpoint_numerator_pos {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    0 < (k * n - 1 - x k n) *
          (x k (n + 1) + C k / (n + 1)) + n ^ 2 := by
  have ha := alpha_pos hk
  have hc := c_pos hk
  have hgap := alpha_cube_gap_pos hk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hmain : 0 < alpha k ^ 3 * ((n : ℝ) + 1) - alpha k * n + c k := by
    have hmul : 0 ≤ (n : ℝ) * (alpha k ^ 3 - alpha k) :=
      mul_nonneg hn0 (le_of_lt hgap)
    have hcubep : 0 < alpha k ^ 3 := by positivity
    nlinarith
  rw [drift_sub_x hk, x_succ, C]
  field_simp
  nlinarith [sq_pos_of_pos hc]

theorem T_antitone_of_pos (k : ℝ) (n : ℕ) {y z : ℝ}
    (hy : 0 < y) (hyz : y ≤ z) : T k n z ≤ T k n y := by
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hdiv : (n : ℝ) ^ 2 / z ≤ (n : ℝ) ^ 2 / y := by
    apply (div_le_div_iff₀ hz hy).2
    nlinarith
  rw [T, T]
  linarith

theorem T_right_endpoint_gt_x {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    x k n < T k n (x k (n + 1) + C k / (n + 1)) := by
  have hx := x_pos hk n
  have hC := C_pos hk
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hb : 0 < x k (n + 1) + C k / (n + 1) := by positivity
  have hnum := upper_endpoint_numerator_pos hk n
  rw [← sub_pos]
  calc
    T k n (x k (n + 1) + C k / (n + 1)) - x k n =
        ((k * n - 1 - x k n) *
            (x k (n + 1) + C k / (n + 1)) + n ^ 2) /
          (x k (n + 1) + C k / (n + 1)) := by
            rw [T]
            field_simp
            ring
    _ > 0 := div_pos hnum hb

/-- The BDS backward recurrence maps the closed error interval at `n + 1`
strictly inside the error interval at every positive index `n`. -/
theorem T_mapsTo_J_strictInterior {k : ℝ} (hk : 1 ≤ k)
    {n : ℕ} (hn : 1 ≤ n) :
    Set.MapsTo (T k n) (J k (n + 1))
      (Set.Ioo (x k n) (x k n + C k / n)) := by
  intro y hy
  rcases hy with ⟨hleft, hright⟩
  have hx := x_pos hk n
  have hC := C_pos hk
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hypos : 0 < y := lt_of_lt_of_le hx hleft
  have hbpos : 0 < x k (n + 1) + C k / (n + 1) := by positivity
  have hleftT :
      T k n y ≤ T k n (x k (n + 1)) :=
    T_antitone_of_pos k n hx hleft
  have hright' : y ≤ x k (n + 1) + C k / ((n : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hright
  have hrightT :
      T k n (x k (n + 1) + C k / (n + 1)) ≤ T k n y :=
    T_antitone_of_pos k n hypos hright'
  have hleftEndpoint := T_left_endpoint_mem_interior hk hn
  have hrightEndpoint := T_right_endpoint_gt_x hk n
  exact ⟨lt_of_lt_of_le hrightEndpoint hrightT,
    lt_of_le_of_lt hleftT hleftEndpoint.2⟩

end

end BDS.Trapping
