# /// script
# requires-python = ">=3.12"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Run with `uv run verify_level5.py`. Exhaust all of Section 9's grid.

Exact integer polynomials identify coincident branch values, including those
shared across different radical orders. Exact finite quotient rings give two
Frobenius actions; Arb encloses both the analytic continuation and the resulting
character calculation. The enclosures check evaluation, not algebraicity.
"""

from itertools import combinations, product
from math import factorial, gcd

from flint import acb, arb, ctx, fmpz, fmpz_poly, nmod_poly


A, E, H = 700002, 37, 2**14
RAY = A**2 + E**2
R = 29235612600  # s = sqrt(3) modulo the first prime of the ray; see verify_cubic.gp
OMEGA = (-1 - R * A * pow(E, -1, RAY)) * pow(2, -1, RAY) % RAY
GRID = 8**5
DEN = 3 * A**2 - E**2
SCALE = GRID * DEN**5


def inputs(m):
    """Signed monomial indices in the order (i,j) -> 1+i*m+j."""
    positions = range(1, 6 * m + 1)
    yield ()
    for i in positions:
        for s in (-i, i):
            yield (s,)
            yield (s, s)
    for i, j in combinations(positions, 2):
        yield from product((-i, i), (-j, j))


def base_prime(residue):
    """Principal primes (a+b*s) acting nontrivially on the cubic quotient."""
    for t in range(10000, 20000):
        a, b = (-t, 1) if residue == 1 else (1, -t)
        p = abs(a * a - 3 * b * b)
        if p % 60 != residue % 60 or not fmpz(p).is_prime():
            continue
        label = pow((a + b * R) * pow(a - b * R, -1, RAY), (RAY - 1) // 3, RAY)
        if label == 1:
            continue
        s = (-a * pow(b, -1, p)) % p
        assert s * s % p == 3 and SCALE % p and p > 50
        x = 2 * H * E * pow(A * s + E, -1, p) % p
        return p, x, label
    raise ArithmeticError("no principal witness in the interval")


def monomials(m, v, powers, unity, modulus):
    basis = [unity**(v * j % m) % modulus for j in range(m)]
    table = {}
    for i, xi in enumerate(powers):
        for j, tj in enumerate(basis):
            pos = 1 + i * m + j
            table[pos] = xi * tj % modulus
            table[-pos] = -table[pos]
    return table


def branch_table(m, units):
    # Use one denominator and the power basis of Q(zeta_60) for every m.
    t = fmpz_poly([0, 1])
    phi = fmpz_poly.cyclotomic(60)
    s = (t**5 + t**55) % phi
    assert s * s % phi == 3
    num = 2 * H * E * (A * s - E)
    powers = [(num**i * DEN**(5-i)) % phi for i in range(6)]
    return [monomials(m, v, powers, t**(60//m), phi) for v in units]


def labels(m, units, p, x):
    """Check every frequency against the monomial found at p^{-1} mod m."""
    phi = nmod_poly(fmpz_poly.cyclotomic(m).coeffs(), p)
    t = nmod_poly([0, 1], p)
    one = nmod_poly([1], p)
    roots = [t**j % phi for j in range(m)]
    powers = [x**i * pow(GRID, -1, p) % p for i in range(6)]
    tables = [monomials(m, v, powers, t, phi) for v in units]
    carries = [[p * (a * pow(v, -1, m) % m) // m for v in units] for a in range(m)]
    for term in inputs(m):
        values = [sum((table[i] for i in term), one) for table in tables]
        assert all(b.gcd(phi).is_one() for b in values), ("bad reduction", p, term)
        # R_a^p/R_{pa} = product b_v ^ floor(p [a/v]_m / m).
        ratios = [one]
        for row in carries[1:]:
            acc = one
            for b, power in zip(values, row, strict=True):
                acc = acc * b.pow_mod(power, phi) % phi
            ratios.append(acc)
        j = roots.index(ratios[pow(p, -1, m)])
        assert all(ratio == roots[p*a*j % m] for a, ratio in enumerate(ratios))
        yield j


def dictionary(primes):
    entries = []
    for m in range(2, 6):
        units = [v for v in range(1, m) if gcd(v, m) == 1]
        inverses = tuple(pow(v, -1, m) for v in units)
        tables = branch_table(m, units)
        shifts = [labels(m, units, p, x) for p, x, _ in primes]
        count = 0
        for term, *actions in zip(inputs(m), *shifts, strict=True):
            keys = tuple(tuple(int(c) for c in sum((t[i] for i in term), fmpz_poly([])).coeffs())
                         for t in tables)
            if m == 3 and term == (5, 5):  # P = XT/16384
                for j, (_, _, target) in zip(actions, primes, strict=True):
                    assert pow(OMEGA, j, RAY) == target and j != 0
            entries.append((m, inverses, keys, actions))
            count += 1
        assert count == 1 + 2*(6*m)*(6*m+1)
    assert len(entries) == 4060
    return entries


def windings(entries, index):
    # For each m the keys form disjoint conjugacy orbits, up to repeats.
    # Choose one representative, then impose all orders on each shared key.
    conditions = {}
    for m, inverses, keys, actions in entries:
        pivot = min(keys)
        coeff = sum(u for u, key in zip(inverses, keys, strict=True) if key == pivot) % m
        if not coeff:
            assert actions[index] == 0
            continue
        value = actions[index] * pow(coeff, -1, m) % m
        conditions.setdefault(pivot, set()).add((m, value))
    turns = {key: next(z for z in range(60) if all(z % m == j for m, j in constraints))
             for key, constraints in conditions.items()}
    assert turns.get((), 0) == 0
    for m, inverses, keys, actions in entries:
        actual = sum(u * turns.get(key, 0) for u, key in zip(inverses, keys, strict=True))
        assert actual % m == actions[index]
    return turns


def log_table(entries, tau):
    z60 = (tau / 60).exp()
    table = {}
    for _, _, keys, _ in entries:
        for key in keys:
            if key not in table:
                value = acb(0)
                for coefficient in reversed(key):
                    value = value * z60 + coefficient
                delta = value / SCALE
                assert delta.abs_upper() < arb(1) / 12500
                table[key] = (1 + delta).log()
    return table


def mean5(entries, logs, phases=None, index=None):
    total = acb(0)
    for m, inverses, keys, actions in entries:
        block = acb(1)
        for a in range(1, m):
            exponent = sum((a*u % m)*logs[key] for u, key in zip(inverses, keys, strict=True))
            root = (exponent / m).exp()
            if phases is not None:
                root *= phases[m][a*actions[index] % m]
            block += root
        total += block / m
    return total / len(entries)


def value(q, sign, mean):
    # All grids before k=5 consist of zero inputs, so C=1 there.
    w = acb(1)
    f = 2 + q
    for k in range(2, 6):
        w *= (1 - q**(k-1)) * (1 - q**(1-k))
        b = mean**5 if k == 5 else 1
        f += w * (1 + sign) * b / factorial(2*k*k)
    assert (w - 25).abs_upper() < arb("1e-110")
    return f


def main():
    if not __debug__:
        raise RuntimeError("verification requires enabled assertions")
    ctx.dps = 140
    assert all(8**k < 100*k**3 for k in range(2,5)) and GRID // 12500 == 2
    primes = [base_prime(c) for c in (1, -1)]
    entries = dictionary(primes)
    tau = acb(0, 2*arb.pi())
    logs = log_table(entries, tau)
    phases = {m: [(tau*j/m).exp() for j in range(m)] for m in range(2,6)}
    initial = value(phases[5][1], acb(0,1), mean5(entries, logs))
    assert initial.rad() < arb("1e-110")
    print(f"{len(entries)} blocks; {len(logs)} distinct radicands (including 1)")
    print("F(x,zeta_5) =", initial.str(90))
    for idx, (p, _, _) in enumerate(primes):
        turns = windings(entries, idx)
        moved = {key: log + tau*turns.get(key, 0) for key, log in logs.items()}
        arg = phases[5][p % 5]
        sign = acb(0, 1 if p % 4 == 1 else -1)
        continued = value(arg, sign, mean5(entries, moved))
        predicted = value(arg, sign, mean5(entries, logs, phases, idx))
        assert continued.overlaps(predicted) and (continued-predicted).abs_upper() < arb("1e-110")
        distance = (initial - predicted).abs_lower()
        assert distance > 0
        print(f"p={p} ({p%60} mod 60): all shifts and windings agree; distance ≥ {distance.str(8)}")
    print("OK")


if __name__ == "__main__":
    main()
