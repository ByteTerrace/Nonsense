# BDS toolkit (C#)

The `Bds` toolkit: the deterministic, integer-only maths the Bosma–Dekking–Steiner
result came out of, plus an exact cross-check of the theorem you can run. Everything
is arbitrary-width or fixed-point integer arithmetic — no floating point anywhere the
answer depends on it. No external package dependencies; only the .NET base class
library.

## Requirements

- .NET 10 SDK.

## Run the cross-check

```bash
dotnet run -c Release
```

`Program.cs` evaluates the conjectured floor identity two independent ways — the
public evaluator versus exact rational continuants and exact `Q(√(k²+4))` surd
inequalities — for `k = 1..32`, `n = 1..512`, then again at 256-bit `k` and
320-bit `n`. It prints a per-`k` line and a final `ALL EXACT BDS CROSS-CHECKS
PASSED`, or throws on the first mismatch.

## Use it as a library

Every type is `public` in namespace `Bds`; reference the project (or drop the
`src/*.cs` files into your own) and call in.

| Type | What it does |
|---|---|
| `MetallicPolynomialContinuedFraction` | The BDS evaluator: `TailFloor(k, n)` returns `⌊sₙ⌋` exactly, in constant time, by inverting the quadratic — it never builds the tail or rounds a metallic mean. |
| `LayerSequence` | A layered index space whose layer boundaries are the generalized figurate numbers; answers "which layer is index *n* in?" by inverting the quadratic in pure integer arithmetic. |
| `ModularTransform` | Exact 2×2 integer matrices of determinant one (the modular group): the moves `S` and `T`, composition, the adjugate inverse, cusp maps, and Gauss reduction of binary quadratic forms. |
| `QuadraticInflation` | The inflation lens of a quadratic irrational — the integer matrix and period underneath a metallic mean. |
| `MetallicQuasicrystal` / `QuadraticQuasicrystal` | The metallic family of aperiodic inflation tilings (golden = `k=1`, silver = `k=2`, …), with fixed-point vertex coordinates. |
| `QuadraticSurd`, `ContinuedFraction`, `QuadraticQuasicrystalIndex` | Supporting exact quadratic-surd and continued-fraction machinery. |
