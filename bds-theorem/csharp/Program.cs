
// Exact finite cross-check of the Bosma-Dekking-Steiner floor identity (see ../README.md).
// This is deliberately independent of FixedQ4816: every conjectured floor is
// evaluated with BigInteger arithmetic in Q(sqrt(k^2+4)), and the continued
// fraction is evaluated through exact rational convergents.

using System.Numerics;
using Bds;

const int MaximumMetallicIndex = 32;
const int MaximumTailIndex = 512;
const int TruncationDepth = 2_048;

for (var k = 1; (k <= MaximumMetallicIndex); ++k) {
    var discriminant = checked(((long)k * k) + 4L);
    var inflation = QuadraticInflation.FromQuadraticIrrational(
        p: k,
        q: 1L,
        d: discriminant,
        r: 2L
    );

    if ((inflation.A != k) || (inflation.B != 1L) || (inflation.C != 1L) ||
        (inflation.D != 0L) || (inflation.PeriodLength != 1) ||
        (inflation.Trace != k) || (inflation.Determinant != -1L) ||
        (inflation.Discriminant != discriminant)) {
        throw new InvalidOperationException($"metallic lens mismatch at k={k}: {inflation}");
    }

    var shallow = TruncatedTailFloors(
        k: k,
        depth: TruncationDepth,
        maximumTailIndex: MaximumTailIndex
    );
    var deep = TruncatedTailFloors(
        k: k,
        depth: (TruncationDepth + 1),
        maximumTailIndex: MaximumTailIndex
    );

    for (var n = 1; (n <= MaximumTailIndex); ++n) {
        var expected = BeattyFloor(k: k, n: n);
        var actual = MetallicPolynomialContinuedFraction.TailFloor(metallicIndex: k, tailIndex: n);
        var arbitraryWidthActual = MetallicPolynomialContinuedFraction.TailFloor(
            metallicIndex: new BigInteger(value: k),
            tailIndex: new BigInteger(value: n)
        );

        if ((actual != expected) || (arbitraryWidthActual != expected)) {
            throw new InvalidOperationException(
                $"public BDS evaluator mismatch at k={k}, n={n}: expected {expected}, " +
                $"int {actual}, BigInteger {arbitraryWidthActual}"
            );
        }

        // Positive generalized continued fractions have alternating convergents;
        // consecutive truncation depths bracket the infinite tail. If both exact
        // rational endpoints have this floor, so does the bracketed tail.
        if ((shallow[n] != expected) || (deep[n] != expected)) {
            throw new InvalidOperationException(
                $"BDS floor mismatch at k={k}, n={n}: expected {expected}, " +
                $"depth {TruncationDepth} gave {shallow[n]}, " +
                $"depth {TruncationDepth + 1} gave {deep[n]}"
            );
        }
    }

    Console.WriteLine($"k={k,2}: exact lens, public evaluator, and n=1..{MaximumTailIndex} floor certificates passed");
}

// Exercise the theorem's unbounded domain well beyond every fixed-width intermediate. This oracle checks the defining
// floor inequalities directly in Q(sqrt(k^2+4)); it does not approximate the root or repeat the evaluator's root-floor
// adjustment algorithm.
var hugeK = ((BigInteger.One << 256) + 0xBD5);
var hugeN = ((BigInteger.One << 320) + 0x20260720);
var hugeFloor = MetallicPolynomialContinuedFraction.TailFloor(metallicIndex: hugeK, tailIndex: hugeN);

if (!IsBeattyFloor(k: hugeK, n: hugeN, candidate: hugeFloor)) {
    throw new InvalidOperationException("arbitrary-width public BDS evaluator failed its exact surd inequalities");
}

Console.WriteLine("arbitrary-width public evaluator: 256-bit k / 320-bit n exact surd inequalities passed");

Console.WriteLine(
    $"ALL EXACT BDS CROSS-CHECKS PASSED " +
    $"(k=1..{MaximumMetallicIndex}, n=1..{MaximumTailIndex})"
);

static BigInteger[] TruncatedTailFloors(int k, int depth, int maximumTailIndex) {
    ArgumentOutOfRangeException.ThrowIfLessThanOrEqual(depth, maximumTailIndex);

    var floors = new BigInteger[maximumTailIndex + 1];
    var numerator = new BigInteger(checked((k * depth) - 1));
    var denominator = BigInteger.One;

    for (var n = (depth - 1); (n >= 1); --n) {
        var previousNumerator = numerator;
        var linear = new BigInteger(checked((k * n) - 1));
        var square = new BigInteger(n) * n;

        numerator = ((linear * numerator) + (square * denominator));
        denominator = previousNumerator;

        // Reduction is not mathematically necessary, but keeps the exact
        // continuants compact enough that this checker remains quick to rerun.
        var divisor = BigInteger.GreatestCommonDivisor(numerator, denominator);
        numerator /= divisor;
        denominator /= divisor;

        if (n <= maximumTailIndex) {
            floors[n] = (numerator / denominator);
        }
    }

    return floors;
}

static BigInteger BeattyFloor(int k, int n) {
    // x_n = alpha*n - (1+alpha)/sqrt(k^2+4)
    //     = (A + B*sqrt(K)) / (2K),
    // where alpha=(k+sqrt(K))/2, K=k^2+4, and B=Kn-k-2.
    var bigK = new BigInteger(k);
    var bigN = new BigInteger(n);
    var K = ((bigK * bigK) + 4);
    var B = ((K * bigN) - k - 2);
    var A = ((B * k) + (2 * (k - 2)));
    var denominator = (2 * K);
    var radicand = (B * B * K);
    var rootFloor = SquareRoot(radicand);
    var candidate = FloorDivide((A + rootFloor), denominator);

    // sqrt(radicand)-floor(sqrt(radicand)) is below one, so at most one
    // boundary can be crossed. Test it without approximating the root.
    var nextThreshold = ((candidate + 1) * denominator) - A;
    if ((nextThreshold <= 0) || ((nextThreshold * nextThreshold) < radicand)) {
        candidate += 1;
    }

    return candidate;
}

static bool IsBeattyFloor(BigInteger k, BigInteger n, BigInteger candidate) {
    var K = ((k * k) + 4);
    var B = ((K * n) - k - 2);
    var A = ((B * k) + (2 * (k - 2)));
    var denominator = (2 * K);
    var radicand = ((B * B) * K);
    var lowerThreshold = ((candidate * denominator) - A);
    var upperThreshold = (((candidate + 1) * denominator) - A);
    var satisfiesLower = ((lowerThreshold <= 0) || ((lowerThreshold * lowerThreshold) < radicand));
    var satisfiesUpper = ((upperThreshold > 0) && (radicand < (upperThreshold * upperThreshold)));

    return (satisfiesLower && satisfiesUpper);
}

static BigInteger FloorDivide(BigInteger numerator, BigInteger denominator) {
    var quotient = BigInteger.DivRem(numerator, denominator, out var remainder);

    if ((remainder.Sign < 0) != (denominator.Sign < 0)) {
        quotient -= 1;
    }

    return quotient;
}

static BigInteger SquareRoot(BigInteger value) {
    if (value.Sign < 0) {
        throw new ArgumentOutOfRangeException(nameof(value));
    }
    if (value.IsZero) {
        return BigInteger.Zero;
    }

    var estimate = (BigInteger.One << checked((int)((value.GetBitLength() + 1L) / 2L)));

    while (true) {
        var next = ((estimate + (value / estimate)) >> 1);
        if (next >= estimate) {
            return estimate;
        }

        estimate = next;
    }
}
