# BDS formalization (Lean 4)

A Lean 4 formalization of the Bosma–Dekking–Steiner metallic-mean conjecture,
checked against mathlib. The top result is `bds_conjecture` in
[`BDS/Theorem.lean`](BDS/Theorem.lean):

```lean
theorem bds_conjecture {k : ℕ} (hk : 1 ≤ k) {s : ℕ → ℝ}
    (hsrec : ∀ n, 1 ≤ n → s n = T (k : ℝ) n (s (n + 1)))
    (hspos : ∀ n, 1 ≤ n → 0 < s n) :
    ∀ n, 1 ≤ n →
      ⌊s n⌋ = ⌊alpha (k : ℝ) * n - (1 + alpha (k : ℝ)) / Real.sqrt ((k : ℝ) ^ 2 + 4)⌋
```

It carries **no `sorry`, no `admit`, and no custom axioms** — the file is checked
end to end by the Lean kernel.

## Requirements

- [elan](https://github.com/leanprover/elan) (the Lean toolchain manager). The
  pinned toolchain is `leanprover/lean4:v4.30.0` (see `lean-toolchain`); elan
  installs it automatically.
- mathlib at `v4.30.0`, pinned in `lake-manifest.json`.

## Build

```bash
lake exe cache get   # download the prebuilt mathlib cache (large; do this first)
lake build           # build the BDS formalization
```

`lake exe cache get` pulls mathlib's compiled `.olean` cache so you don't compile
mathlib from source — it is a sizeable download. `lake build` then checks the BDS
files on top of it.

## Module map

The proof is `BDS.lean` (which imports `BDS.Theorem`) over these
modules:

| Module | Role |
|---|---|
| `BDS/Recurrence.lean` | Compactness and uniqueness for backward recurrences. |
| `BDS/FiniteTail.lean` | Finite backward tails. |
| `BDS/Trapping.lean` | Interval trapping for the BDS recurrence. |
| `BDS/Existence.lean` | Existence of the trapped BDS solution. |
| `BDS/Uniqueness.lean` | Uniqueness of the positive BDS recurrence solution. |
| `BDS/Arithmetic.lean` | Integer separation for the affine approximation (the quadratic-norm argument). |
| `BDS/Floor.lean` | The final floor step. |
| `BDS/Theorem.lean` | The assembled theorem, `bds_conjecture`. |
