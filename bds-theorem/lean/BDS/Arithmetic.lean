import BDS.Trapping

/-!
# Integer separation for the BDS affine approximation

The analytic constants are imported from `BDS.Trapping`.  This file contains
only the integral norm calculation and the resulting gap to the next integer.
-/

namespace BDS.Arithmetic

open Trapping

noncomputable section

def Kz (k : ℕ) : ℤ := k ^ 2 + 4

def qz (k n : ℕ) : ℤ := Kz k * n - k - 2

def tz (k : ℕ) (m : ℤ) : ℤ := Kz k * m - k + 2

def Fz (k n : ℕ) (m : ℤ) : ℤ :=
  Kz k * (m ^ 2 - (k : ℤ) * m * n - n ^ 2 + m + n) - k

theorem Kz_cast (k : ℕ) :
    (Kz k : ℝ) = (k : ℝ) ^ 2 + 4 := by
  norm_num [Kz, Nat.cast_add, Nat.cast_pow]

theorem norm_int_identity (k n : ℕ) (m : ℤ) :
    tz k m ^ 2 - (k : ℤ) * tz k m * qz k n - qz k n ^ 2 =
      Kz k * Fz k n m := by
  simp only [tz, qz, Fz, Kz]
  ring

theorem Kz_gt_k {k : ℕ} (hk : 1 ≤ k) : (k : ℤ) < Kz k := by
  rw [Kz]
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith [sq_nonneg ((k : ℤ) - 1)]

theorem Fz_congruence_gap {k n : ℕ} {m : ℤ} (hk : 1 ≤ k)
    (hF : 0 < Fz k n m) : Kz k - k ≤ Fz k n m := by
  let A : ℤ := m ^ 2 - (k : ℤ) * m * n - n ^ 2 + m + n
  have hK : 0 < Kz k := lt_trans (by exact_mod_cast hk) (Kz_gt_k hk)
  have hdef : Fz k n m = Kz k * A - k := by rfl
  have hA : 1 ≤ A := by
    by_contra h
    have hA0 : A ≤ 0 := by omega
    have hKA : Kz k * A ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK) hA0
    rw [hdef] at hF
    have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
    omega
  rw [hdef]
  have hmul : 0 ≤ Kz k * (A - 1) :=
    mul_nonneg (le_of_lt hK) (sub_nonneg.mpr hA)
  nlinarith

theorem qz_cast (k n : ℕ) :
    (qz k n : ℝ) = ((k : ℝ) ^ 2 + 4) * n - k - 2 := by
  rw [qz]
  push_cast
  rw [Kz_cast]

theorem tz_cast (k : ℕ) (m : ℤ) :
    (tz k m : ℝ) = ((k : ℝ) ^ 2 + 4) * m - k + 2 := by
  rw [tz]
  push_cast
  rw [Kz_cast]

theorem neg_K_mul_beta {k : ℝ} (hk : 1 ≤ k) :
    -(k ^ 2 + 4) * beta k = (k + 2) * alpha k - k + 2 := by
  have hl := lambda_pos k
  have hs := lambda_sq k
  have hq := alpha_quadratic k
  have hle := lambda_eq k
  rw [beta]
  field_simp
  nlinarith

theorem K_mul_gap_eq (k n : ℕ) (m : ℤ) (hk : 1 ≤ k) :
    ((k : ℝ) ^ 2 + 4) * ((m : ℝ) - x (k : ℝ) n) =
      (tz k m : ℝ) - (qz k n : ℝ) * alpha (k : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := neg_K_mul_beta hkR
  rw [x, qz_cast, tz_cast]
  nlinarith

theorem norm_real_identity (k n : ℕ) (m : ℤ) :
    ((tz k m : ℝ) - (qz k n : ℝ) * alpha (k : ℝ)) *
        ((tz k m : ℝ) - (qz k n : ℝ) * ((k : ℝ) - alpha (k : ℝ))) =
      (Kz k : ℝ) * (Fz k n m : ℝ) := by
  have hq := alpha_quadratic (k : ℝ)
  have hprod : alpha (k : ℝ) * ((k : ℝ) - alpha (k : ℝ)) = -1 := by
    nlinarith
  have hz := norm_int_identity k n m
  have hzR := congrArg (fun z : ℤ => (z : ℝ)) hz
  push_cast at hzR
  calc
    ((tz k m : ℝ) - (qz k n : ℝ) * alpha (k : ℝ)) *
        ((tz k m : ℝ) - (qz k n : ℝ) * ((k : ℝ) - alpha (k : ℝ))) =
        (tz k m : ℝ) ^ 2 - (k : ℝ) * (tz k m : ℝ) * (qz k n : ℝ) +
          (qz k n : ℝ) ^ 2 *
            (alpha (k : ℝ) * ((k : ℝ) - alpha (k : ℝ))) := by ring
    _ = (tz k m : ℝ) ^ 2 - (k : ℝ) * (tz k m : ℝ) * (qz k n : ℝ) -
          (qz k n : ℝ) ^ 2 := by rw [hprod]; ring
    _ = (Kz k : ℝ) * (Fz k n m : ℝ) := hzR

theorem qz_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < qz k n := by
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hnz : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hK : 0 ≤ Kz k := le_of_lt (lt_trans (by exact_mod_cast hk) (Kz_gt_k hk))
  have hprod : 0 ≤ Kz k * ((n : ℤ) - 1) :=
    mul_nonneg hK (sub_nonneg.mpr hnz)
  have hbase : 0 < (k : ℤ) ^ 2 - k + 2 := by
    nlinarith [sq_nonneg ((k : ℤ) - 1)]
  have hsplit :
      qz k n = Kz k * ((n : ℤ) - 1) + ((k : ℤ) ^ 2 - k + 2) := by
    simp only [qz, Kz]
    ring
  rw [hsplit]
  positivity

/-- The field-norm identity expressed as the increasing quadratic polynomial
in the positive distance `m - x_n`. -/
theorem norm_gap_equation {k n : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ((k : ℝ) ^ 2 + 4) * ((m : ℝ) - x (k : ℝ) n) ^ 2 +
        (qz k n : ℝ) * lambda (k : ℝ) * ((m : ℝ) - x (k : ℝ) n) =
      (Fz k n m : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK := K_mul_gap_eq k n m hk
  have hnorm := norm_real_identity k n m
  have hl := lambda_pos (k : ℝ)
  have hKpos : 0 < (k : ℝ) ^ 2 + 4 := by nlinarith [sq_nonneg (k : ℝ)]
  have hconj :
      (tz k m : ℝ) - (qz k n : ℝ) * ((k : ℝ) - alpha (k : ℝ)) =
        ((k : ℝ) ^ 2 + 4) * ((m : ℝ) - x (k : ℝ) n) +
          (qz k n : ℝ) * lambda (k : ℝ) := by
    calc
      (tz k m : ℝ) - (qz k n : ℝ) * ((k : ℝ) - alpha (k : ℝ)) =
          ((tz k m : ℝ) - (qz k n : ℝ) * alpha (k : ℝ)) +
            (qz k n : ℝ) * (2 * alpha (k : ℝ) - (k : ℝ)) := by ring
      _ = ((k : ℝ) ^ 2 + 4) * ((m : ℝ) - x (k : ℝ) n) +
            (qz k n : ℝ) * lambda (k : ℝ) := by
          rw [hK, ← lambda_eq]
  rw [← hK, hconj, Kz_cast] at hnorm
  have hfact :
      ((k : ℝ) ^ 2 + 4) *
          (((k : ℝ) ^ 2 + 4) * ((m : ℝ) - x (k : ℝ) n) ^ 2 +
            (qz k n : ℝ) * lambda (k : ℝ) * ((m : ℝ) - x (k : ℝ) n)) =
        ((k : ℝ) ^ 2 + 4) * (Fz k n m : ℝ) := by
    nlinarith
  exact (mul_left_cancel₀ (ne_of_gt hKpos) hfact)

theorem lambda_mul_C_lt_one {k : ℝ} (hk : 1 ≤ k) :
    lambda k * C k < 1 := by
  have ha := alpha_pos hk
  have hl := lambda_pos k
  have hc := c_mul_lambda hk
  have hca := congrArg (fun z : ℝ => z ^ 2) hc
  have hform :
      lambda k * C k =
        (alpha k - 1) ^ 2 / (alpha k * lambda k) := by
    rw [C]
    field_simp
    nlinarith [hca]
  rw [hform]
  apply (div_lt_one (mul_pos ha hl)).2
  have hla := lambda_mul_alpha k
  nlinarith

theorem polynomial_C_div_n_lt_KlambdaC {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((k : ℝ) ^ 2 + 4) * (C (k : ℝ) / n) ^ 2 +
        (qz k n : ℝ) * lambda (k : ℝ) * (C (k : ℝ) / n) <
      ((k : ℝ) ^ 2 + 4) * lambda (k : ℝ) * C (k : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnR
  have ha := alpha_pos hkR
  have hl := lambda_pos (k : ℝ)
  have hC := C_pos hkR
  have hs := lambda_sq (k : ℝ)
  have hlC := lambda_mul_C_lt_one hkR
  have hlarge :
      lambda (k : ℝ) * C (k : ℝ) < ((k : ℝ) + 2) * (n : ℝ) := by
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hlarge hl
  have haux0 :
      ((k : ℝ) ^ 2 + 4) * C (k : ℝ) <
        ((k : ℝ) + 2) * lambda (k : ℝ) * (n : ℝ) := by
    calc
      ((k : ℝ) ^ 2 + 4) * C (k : ℝ) =
          lambda (k : ℝ) * (lambda (k : ℝ) * C (k : ℝ)) := by
            rw [← hs]
            ring
      _ < lambda (k : ℝ) * (((k : ℝ) + 2) * (n : ℝ)) := hmul
      _ = ((k : ℝ) + 2) * lambda (k : ℝ) * (n : ℝ) := by ring
  have haux :
      ((k : ℝ) ^ 2 + 4) * C (k : ℝ) / n <
        ((k : ℝ) + 2) * lambda (k : ℝ) := by
    apply (div_lt_iff₀ hnpos).2
    nlinarith
  have heq :
      ((k : ℝ) ^ 2 + 4) * lambda (k : ℝ) * C (k : ℝ) -
          (((k : ℝ) ^ 2 + 4) * (C (k : ℝ) / n) ^ 2 +
            (qz k n : ℝ) * lambda (k : ℝ) * (C (k : ℝ) / n)) =
        (C (k : ℝ) / n) *
          (((k : ℝ) + 2) * lambda (k : ℝ) -
            ((k : ℝ) ^ 2 + 4) * C (k : ℝ) / n) := by
    rw [qz_cast]
    field_simp
    ring
  have hrhs :
      0 < (C (k : ℝ) / n) *
          (((k : ℝ) + 2) * lambda (k : ℝ) -
            ((k : ℝ) ^ 2 + 4) * C (k : ℝ) / n) := by
    positivity
  linarith

theorem K_lambda_C_lt_gap {k : ℝ} (hk : 1 ≤ k) :
    (k ^ 2 + 4) * lambda k * C k < k ^ 2 + 4 - k := by
  have ha := alpha_pos hk
  have hl := lambda_pos k
  have hs := lambda_sq k
  have hq := alpha_quadratic k
  have hle := lambda_eq k
  have hc := c_mul_lambda hk
  have hca := congrArg (fun z : ℝ => z ^ 2) hc
  have hform :
      (k ^ 2 + 4) * lambda k * C k =
        lambda k * (alpha k - 1) ^ 2 / alpha k := by
    rw [C]
    field_simp
    nlinarith [hca]
  rw [hform]
  have hid :
      (k ^ 2 + 4 - k) -
          lambda k * (alpha k - 1) ^ 2 / alpha k =
        alpha k + 3 / alpha k := by
    field_simp
    nlinarith
  have hrhs : 0 < alpha k + 3 / alpha k := by positivity
  linarith

/-- Every integer strictly above the BDS affine approximation is farther away
than the full trapping-interval width.  This is the arithmetic separation
needed to turn interval trapping into equality of floors. -/
theorem integer_gap {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (m : ℤ)
    (hm : x (k : ℝ) n < (m : ℝ)) :
    C (k : ℝ) / n < (m : ℝ) - x (k : ℝ) n := by
  let g : ℝ := (m : ℝ) - x (k : ℝ) n
  let r : ℝ := C (k : ℝ) / n
  let A : ℝ := (k : ℝ) ^ 2 + 4
  let B : ℝ := (qz k n : ℝ) * lambda (k : ℝ)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnR
  have hg : 0 < g := by
    dsimp only [g]
    exact sub_pos.mpr hm
  have hr : 0 < r := by
    dsimp only [r]
    exact div_pos (C_pos hkR) hnpos
  have hA : 0 < A := by
    dsimp only [A]
    nlinarith [sq_nonneg (k : ℝ)]
  have hqz : 0 < qz k n := qz_pos hk hn
  have hqzR : (0 : ℝ) < qz k n := by exact_mod_cast hqz
  have hB : 0 < B := by
    dsimp only [B]
    exact mul_pos hqzR (lambda_pos (k : ℝ))
  have hnorm : A * g ^ 2 + B * g = (Fz k n m : ℝ) := by
    simpa only [A, B, g] using norm_gap_equation hk m
  have hFreal : (0 : ℝ) < (Fz k n m : ℝ) := by
    rw [← hnorm]
    positivity
  have hFz : 0 < Fz k n m := by exact_mod_cast hFreal
  have hgapZ := Fz_congruence_gap (n := n) (m := m) hk hFz
  have hgapR :
      (Kz k : ℝ) - (k : ℝ) ≤ (Fz k n m : ℝ) := by
    exact_mod_cast hgapZ
  rw [Kz_cast] at hgapR
  have hPr_lt_KlambdaC :
      A * r ^ 2 + B * r <
        ((k : ℝ) ^ 2 + 4) * lambda (k : ℝ) * C (k : ℝ) := by
    simpa only [A, B, r] using polynomial_C_div_n_lt_KlambdaC hk hn
  have hKlambdaC_lt_gap := K_lambda_C_lt_gap hkR
  have hPr_lt_gap :
      A * r ^ 2 + B * r < (k : ℝ) ^ 2 + 4 - (k : ℝ) :=
    lt_trans hPr_lt_KlambdaC hKlambdaC_lt_gap
  have hPr_lt_Pg : A * r ^ 2 + B * r < A * g ^ 2 + B * g := by
    rw [hnorm]
    exact lt_of_lt_of_le hPr_lt_gap hgapR
  by_contra h
  have hgr : g ≤ r := le_of_not_gt h
  have hsq : g ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt hg) (sub_nonneg.mpr hgr)]
  have hquad : A * g ^ 2 ≤ A * r ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hA)
  have hlin : B * g ≤ B * r :=
    mul_le_mul_of_nonneg_left hgr (le_of_lt hB)
  linarith

end

end BDS.Arithmetic
