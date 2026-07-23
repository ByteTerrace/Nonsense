# The Bosma–Dekking–Steiner theorem

A self-contained package for one result: the **Bosma–Dekking–Steiner metallic-mean
conjecture** — Conjecture 20 of Fokkink and Joshi, left open in the closing
paragraph of Bosma, Dekking, and Steiner's 2018 paper *A Remarkable Integer
Sequence Related to π and √2*.

Fix an integer `k ≥ 1` and let `α = (k + √(k²+4)) / 2` be the *k*-th metallic mean
(the golden ratio is `k = 1`). Consider the backward recurrence

```
sₙ = k·n − 1 + n² / sₙ₊₁        (n ≥ 1)
```

an infinite continued-fraction-like tower with a unique positive solution. The
theorem is that its floor is the floor of a straight line:

```
⌊sₙ⌋ = ⌊ α·n − (1 + α) / √(k²+4) ⌋      for all k ≥ 1 and n ≥ 1.
```

## What's here

| Folder | What it is |
|---|---|
| [`website/`](website/) | The write-up — a single, fully self-contained HTML file (fonts, math, and interactive figures all inline; no network needed). Open it in any browser. |
| [`csharp/`](csharp/) | The .NET toolkit the result came out of, plus an exact finite cross-check you can run. See [`csharp/README.md`](csharp/README.md). |
| [`lean/`](lean/) | The Lean 4 formalization, checked against mathlib. The top theorem is `bds_conjecture`. See [`lean/README.md`](lean/README.md). |
| [`goal-session.md`](goal-session.md) | The receipts — the exported transcript of the `/goal` session that went hunting through open problems and ended with "We solved one." Its closing exchange documents how the `/goal` directive line was recovered into the export after the fact. |

## Status

- The proof is formalized in Lean 4 and checked by the Lean kernel.
- The completed proof contains **no `sorry`, no `admit`, and no custom axioms**.
- The C# `csharp/` demo independently re-checks the floor identity in exact
  arbitrary-width integer / quadratic-surd arithmetic — no floating point — for
  `k = 1..32`, `n = 1..512`, and at 256-bit `k` / 320-bit `n`.
- What still wants human eyes is the *statement*: that the Lean theorem
  `bds_conjecture` says what Conjecture 20 says on paper. The kernel checks the
  proof; it cannot check the translation.
