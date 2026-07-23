import Mathlib

/-!
# Finite backward tails

An elementary finite-choice lemma used to feed the compactness theorem in
`BDS.Recurrence`.  It is stated with an offset so induction can peel off the
leftmost recurrence equation.
-/

namespace BDS

open Set

def FiniteBackwardChain (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ)
    (a length : ℕ) (u : ℕ → ℝ) : Prop :=
  (∀ i, i ≤ length → u i ∈ J (a + i)) ∧
    ∀ i, i < length → u i = T (a + i) (u (i + 1))

theorem exists_finiteBackwardChain_of_mapsTo
    (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ)
    (hJ : ∀ n, (J n).Nonempty)
    (hmap : ∀ n, MapsTo (T n) (J (n + 1)) (J n)) :
    ∀ a length, ∃ u, FiniteBackwardChain J T a length u := by
  intro a length
  induction length generalizing a with
  | zero =>
      rcases hJ a with ⟨z, hz⟩
      refine ⟨fun _ => z, ?_⟩
      constructor
      · intro i hi
        have : i = 0 := Nat.eq_zero_of_le_zero hi
        subst i
        simpa using hz
      · intro i hi
        omega
  | succ length ih =>
      rcases ih (a + 1) with ⟨v, hvJ, hvT⟩
      let u : ℕ → ℝ
        | 0 => T a (v 0)
        | i + 1 => v i
      refine ⟨u, ?_⟩
      constructor
      · intro i hi
        cases i with
        | zero =>
            change T a (v 0) ∈ J a
            apply hmap a
            simpa using hvJ 0 (Nat.zero_le length)
        | succ i =>
            change v i ∈ J (a + (i + 1))
            have hi' : i ≤ length := Nat.succ_le_succ_iff.mp hi
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hvJ i hi'
      · intro i hi
        cases i with
        | zero => simp [u]
        | succ i =>
            change v i = T (a + (i + 1)) (v (i + 1))
            have hi' : i < length := Nat.succ_lt_succ_iff.mp hi
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hvT i hi'

theorem exists_initial_finite_backward_tails_of_mapsTo
    (J : ℕ → Set ℝ) (T : ℕ → ℝ → ℝ)
    (hJ : ∀ n, (J n).Nonempty)
    (hmap : ∀ n, MapsTo (T n) (J (n + 1)) (J n)) :
    ∀ N, ∃ x : ℕ → ℝ,
      (∀ n, n ≤ N → x n ∈ J n) ∧
      ∀ n, n < N → x n = T n (x (n + 1)) := by
  intro N
  rcases exists_finiteBackwardChain_of_mapsTo J T hJ hmap 0 N with ⟨x, hx⟩
  refine ⟨x, ?_, ?_⟩
  · intro n hn
    simpa using hx.1 n hn
  · intro n hn
    simpa using hx.2 n hn

end BDS
