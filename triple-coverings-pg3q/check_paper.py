# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Luiz Bizzio
"""Checks for version 2 of the note on the triple covering numbers C(q^3+q^2, q^2+q, 3) and C(q^3+q^2+q, q^2+q+1, 3).
Python 3.8 or later, standard library only, exact arithmetic.

  python check_paper.py                 both families: inequalities for 3 <= q <= 400, exhaustive local maxima for
                                        3 <= q <= 9, and the coverings from PG(3,q) for q = 3, 4, 5
  python check_paper.py --qmax 1000     a larger range for the inequalities

Family 1, C(q^3+q^2, q^2+q, 3) (Theorem 1.1 of the note):
  Part 1 checks every identity and inequality of its proof with fractions, for each q and each f.
  Part 2 maximizes, for small q, the local sums H (+ J) over all integer lists that obey the local rules of the proof, and checks
  that the closed-form bounds are at least these maxima (a check of the case analysis, not a proof).
  Part 3 builds the covering from PG(3,q) without the points of a line and checks that every triple is covered.
Family 2, C(q^3+q^2+q, q^2+q+1, 3) (Theorem 1.2 of the note):
  Part 4 checks every scalar identity and inequality of its proof with fractions, including the charge bounds for f = 1 over all
  admissible (m, epsilon, P).
  Part 5 maximizes, for small q, the quadratic moment of tight-pair lists exhaustively, and checks that the maximum for ordinary
  pairs is attained only by the multiset of the proof.
  Part 6 builds the covering from PG(3,q) without one point and checks that every triple is covered.
  Part 7 checks every scalar step of the proof for the nearby family k = q^2+q+2, v = qk+q+1 (Section 6 of the note).
  Part 8 checks the Schoenheim bound q H_t of the two t-dimensional analogues in the last open question.
The matrix facts (N invertible, N Delta = Phi N, the eigenvalue bounds) are proved in the note, not computed here.
"""
import argparse
import itertools
from fractions import Fraction as Fr
from math import comb as C


def ceil_div(a, b):
    return -(-a // b)


def phi(g):              # C(1+g, 2)
    return C(g + 1, 2)


# ---------------------------------------------------------------- family 1: C(q^3+q^2, q^2+q, 3)

def part1(q):
    """All identities and inequalities of the proof for one q. Returns the smallest doubled margin and where."""
    l, k = q + 1, q * (q + 1)
    v, r = q * k, k + 1
    b = q * r
    # the counting bounds and their consequences
    assert ceil_div(v - 2, k - 2) == l and ceil_div(l * (v - 1), k - 1) == r and b * k == v * r
    assert r * (k - 1) - l * (v - 1) == q                       # point budget
    assert l * (k - 2) - (v - 2) == q * (q - 1)                 # D_0
    assert l * (r - l) == v and b - l == v - 1                  # Lemma (b) of the cores
    M, F = C(v, 2), Fr(v * q, 2)
    assert F == b * C(k, 2) - l * M                              # sum of the pair excesses
    # the polynomial
    for s in range(0, 2 * k + 1):
        d = 6 * C(s, 3) - 4 * (q - 1) * C(s, 2) + q * (q - 1) * s
        assert d == s * (s - q) * (s - q - 1) and d >= 0 and (d == 0) == (s in (0, q, q + 1))
    L = 2 * (q - 1) * (M * C(l, 2) + l * F) - Fr(q * (q - 1) * v * C(r, 2), 2)
    A = (q - 1) * C(l, 2)
    B = A - (q - 1)
    assert B == Fr((q - 1) * (k - 2), 2) == (q - 2) * phi(q) + phi(q - 1) + phi(1)
    R = (L - B * M) / F
    assert R == Fr(q - 1, 2) * (k + 3 * l - Fr(2, q))
    worst = None
    for f in range(1, q + 1):
        D = q * (q - 1) + (k - 2) * f
        assert D == (l + f) * (k - 2) - (v - 2)
        U = B + (q - 1) * f * (f - 1) + R * f
        K = 2 * U - l * D
        assert K == f * (q * q - 3 + Fr(2, q) + 2 * (q - 1) * (f - 1)) - 2 * (q - 1)
        margins = {}
        if f == 1:
            margins["outside, a <= q-3"] = K - l * (q - 3)             # 2H <= l D_1 + l (q-3)
            margins["outside, a >= q-2"] = K - (q * D + 2 * (q - 1) * (q + 1) - l * D)
            assert q * D + 2 * (q - 1) * (q + 1) == l * D
            margins["inside"] = K - (2 * (A + k - 2 + B) - l * D)        # 2(H+J) <= 2(A+k-2+B) = l D_1
            assert 2 * (A + k - 2 + B) == l * D
            for h in range(0, q):                                        # the bound decreases in h
                assert q * (h + 1) - (q - 1) * C(h + 3, 2) < q * h - (q - 1) * C(h + 2, 2)
        else:
            margins["outside"] = K - (q + f) * (q - f)
            if f < q:
                bound2 = (f + 1) * D + (q - 1) * q * (q - f) + 2 * q * (q - f)
                assert bound2 == l * D - (q - f) * (f * (k - 2) - 2 * q)
                P = K + (q - f) * (f * (k - 2) - 2 * q) - 2 * B
                margins["inside"] = P
            else:
                margins["inside, two cores"] = K - 4 * B
                assert K - 4 * B == q * (q - 1) * (q - 3)
        for name, m in margins.items():
            if q == 3 and f == 3 and name == "inside, two cores":
                assert m == 0
            else:
                assert m > 0, (q, f, name, m)
            if worst is None or m < worst[0]:
                worst = (m, f, name)
    # the inside polynomial P(f) and its endpoint values
    if q >= 3:
        P2 = q * q * (q - 2) + q - 2 + Fr(4, q)
        assert P2 > 0 and q * (q - 1) * (q - 3) + 2 * B > 0
    # equality case q = 3
    if q == 3:
        assert k + 2 * q > l * (q + 1)
    return worst


def best(D, cap, cost, budget):
    """max sum phi(g) over lists of integers 0 <= g <= cap with sum D and sum cost(g) <= budget (any length)."""
    NEG = None
    T = [[NEG] * (budget + 1) for _ in range(D + 1)]
    T[0] = [0] * (budget + 1)
    for s in range(1, D + 1):
        for c in range(budget + 1):
            for g in range(1, min(cap, s) + 1):
                cg = cost(g)
                if cg <= c and T[s - g][c - cg] is not None:
                    val = T[s - g][c - cg] + phi(g)
                    if T[s][c] is None or val > T[s][c]:
                        T[s][c] = val
    return T[D][budget]


def capped(D, cap):
    return (D // cap) * phi(cap) + phi(D % cap)


def part2(q):
    """Exhaustive local maxima against the closed-form bounds of the paper."""
    l, k = q + 1, q * (q + 1)
    A = (q - 1) * C(l, 2)
    B = A - (q - 1)
    # tight pairs: full core and ordinary
    assert best(q * (q - 1), q, lambda g: 0, 0) == A
    assert best(q * (q - 1), q, lambda g: 1 if g == q else 0, q - 2) == B
    for f in range(1, q + 1):
        D = q * (q - 1) + (k - 2) * f
        exc = lambda g: max(0, g - q)
        if f == 1:
            out = max(best(D, q + 1, exc, q - 3) if q >= 3 else -1,
                      best(D, q + 1, lambda g: 1 if g >= q else 0, q - 1))
            assert 2 * out <= l * D + l * (q - 3) and (q < 3 or out <= l * D // 2 + (l * (q - 3)) // 2)
            ins = max(A + k - 2 + q * h + (q - 1) * (C(l, 2) - C(h + 2, 2)) for h in range(q))
            assert ins * 2 == l * D
        else:
            out = best(D, q + f, exc, q - f)
            assert 2 * out <= l * D + (q + f) * (q - f)
            if f < q:
                ins = None
                for S in itertools.combinations_with_replacement(range(q, q + f + 1), q - 1):
                    if sum(g - q for g in S) > q - f or D - sum(S) < 0:
                        continue
                    val = sum(phi(g) for g in S) + capped(D - sum(S), f) + B
                    ins = val if ins is None else max(ins, val)
                assert 2 * ins <= l * D - (q - f) * (f * (k - 2) - 2 * q) + 2 * B
            else:
                ins = capped(D, q) + 2 * B
                assert 2 * ins <= l * D + 4 * B
    return True


def gf(q):
    """Addition and multiplication tables of GF(q) for q in {2,3,4,5,7,8,9}."""
    primes = {2: None, 3: None, 5: None, 7: None}
    if q in primes:
        return [[(a + b) % q for b in range(q)] for a in range(q)], [[(a * b) % q for b in range(q)] for a in range(q)], 1
    p, n, poly = {4: (2, 2, (1, 1)), 8: (2, 3, (1, 1, 0)), 9: (3, 2, (2, 2))}[q]   # x^n = sum poly[i] x^i (monic irreducible)
    els = list(itertools.product(range(p), repeat=n))                                # coefficient vectors, low degree first

    def mul(a, b):
        prod = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                prod[i + j] = (prod[i + j] + x * y) % p
        for d in range(2 * n - 2, n - 1, -1):
            c = prod[d]
            prod[d] = 0
            for i in range(n):
                prod[d - n + i] = (prod[d - n + i] + c * poly[i]) % p
        return tuple(prod[:n])

    idx = {e: i for i, e in enumerate(els)}
    add = [[idx[tuple((x + y) % p for x, y in zip(a, b))] for b in els] for a in els]
    mlt = [[idx[mul(a, b)] for b in els] for a in els]
    one = idx[(1,) + (0,) * (n - 1)]
    assert idx[(0,) * n] == 0
    for a in range(1, q):                                      # every nonzero element has an inverse
        assert any(mlt[a][c] == one for c in range(q))
    return add, mlt, one


def part3(q, family):
    """Family 1: planes of PG(3,q) without the points of the line x0 = x1 = 0, padded to k = q^2+q points.
    Family 2: planes of PG(3,q) without the point (0:0:0:1), padded to k = q^2+q+1 points."""
    add, mlt, one = gf(q)

    def normalized(x):
        i = next(j for j, c in enumerate(x) if c)
        inv = next(t for t in range(1, q) if mlt[x[i]][t] == one)
        return tuple(mlt[c][inv] for c in x)

    pts = sorted({normalized(x) for x in itertools.product(range(q), repeat=4) if any(x)})
    assert len(pts) == q ** 3 + q ** 2 + q + 1

    def dot(a, x):
        s = 0
        for i in range(4):
            s = add[s][mlt[a[i]][x[i]]]
        return s

    if family == 1:
        removed = {x for x in pts if x[0] == 0 and x[1] == 0}  # the line x0 = x1 = 0
        assert len(removed) == q + 1
        k = q * (q + 1)
        sizes = (q * q, k)
    else:
        removed = {(0, 0, 0, one)}                             # one point; one is the index of 1 in GF(q)
        assert (0, 0, 0, one) in pts
        k = q * q + q + 1
        sizes = (k - 1, k)
    keep = [x for x in pts if x not in removed]
    label = {x: i for i, x in enumerate(keep, 1)}
    v = len(keep)
    assert v == (q ** 3 + q ** 2 if family == 1 else q ** 3 + q ** 2 + q)
    blocks = []
    for a in pts:                                             # planes = points of the dual space
        blk = {label[x] for x in keep if dot(a, x) == 0}
        assert len(blk) in sizes
        pad = [i for i in range(1, v + 1) if i not in blk][: k - len(blk)]
        blocks.append(sorted(blk | set(pad)))
    assert len(blocks) == q ** 3 + q ** 2 + q + 1 and all(len(x) == k for x in blocks)
    seen = bytearray(C(v, 3))

    def rank(t):                                              # colex rank of a 3-subset of {1..v}
        a, b_, c = t
        return C(a - 1, 1) + C(b_ - 1, 2) + C(c - 1, 3)

    for x in blocks:
        for t in itertools.combinations(x, 3):
            seen[rank(t)] = 1
    assert all(seen)
    return v, k, len(blocks)


# ---------------------------------------------------------------- family 2: C(q^3+q^2+q, q^2+q+1, 3)

def part4(q):
    """Scalar identities and inequalities of the proof of Theorem 1.2, for one q. Returns the smallest slack W - (d + j), f = 1."""
    n, k = q + 1, q * q + q + 1
    v = q * k
    M, F = C(v, 2), Fr(v * n, 2)
    c, W = C(n, 2), C(n + 1, 2)
    assert W == c + n
    # counting: pairs in >= n blocks, points in >= k blocks, so exactly v blocks of size k and r = k
    assert ceil_div(v - 2, k - 2) == n and v - 2 > q * (k - 2)
    assert n * (v - 1) == k * (k - 1) - n and ceil_div(n * (v - 1), k - 1) == k
    assert k * (k - 1) - n * (v - 1) == n                       # point budget: sum of f_xy over y is n
    assert v * C(k, 2) - n * M == F                             # sum of the deviations delta_ij is F
    assert k - n == q * q and q * q > n                         # N N^T = q^2 I + n J + E, and q^2 > n
    # the signed inequality: equality exactly at s = n, n+1
    for s in range(0, k + 1):
        val = (s - n) * (C(s, 2) - W)
        assert val >= 0 and (val == 0) == (s in (n, n + 1))
    # from n I - D >= 0 on the indicator of Q_p: f W - d_p >= (f-1) n^2 / 2
    for f in range(0, n + 1):
        assert f * W - Fr(n * (n + f), 2) == Fr((f - 1) * n * n, 2)
    # tight pairs
    assert n * (k - 2) - (v - 2) == q * (q - 1) + 1
    assert phi(q) == c
    assert (q - 1) * phi(q) + phi(1) - (q - 1) * c == 1         # full core: d_p = 1
    assert (q - 2) * c + phi(q - 1) + phi(2) - (q - 1) * c == 3 - q    # ordinary maximum
    assert (q - 2) * q + (q - 1) + 2 == q * (q - 1) + 1 and q * q > q * (q - 1) + 1
    # cores: a positive pair in S, and overlaps
    assert n * (k - n) == v - n + 1
    # two cores sharing blocks A, B: |A u B| = 2k - n - 1, and the forced sum of the deviations between the other
    # q-1 blocks of each core exceeds the spectral bound n (q-1)
    assert v - (2 * k - n - 1) == q * q * (q - 1)
    forced = (n - 1) * (q - 1) ** 2 + q * q * (q - 1) - n * (q - 1) ** 2
    assert forced == (q - 1) * (q * q - q + 1) and forced > n * (q - 1)
    # cores containing a positive pair: at most one if f <= 2, at most two if f >= 3
    assert 2 * n - 1 > n + 2 and 3 * n - 3 > 2 * n
    # charges for f >= 2, against f W - d_p >= (f-1) n^2 / 2
    assert c - 1 < Fr(n * n, 2)
    for f in range(3, n + 1):
        assert 2 * (c - 1) < Fr((f - 1) * n * n, 2)
    # f = 1 with a core: d + j = x + c/P with x = q(m-1) + eps, P >= C(m,2), and x^2 <= n(n^2-2) by Cauchy-Schwarz
    assert 4 * ((c + 2) ** 2 - n * (n * n - 2)) == n * n * (n - 3) ** 2 + 16
    # the two branches of the proof; c/P decreases in P, so for P >= n/2 the smallest such P is the worst case
    for P in range(1, n // 2 + 1):
        assert 1 + q * P + Fr(c, P) <= W
    assert 1 + q + c == W and (n % 2 or 1 + q * (n // 2) + Fr(2 * c, n) == W)
    assert c + 1 + Fr(c, (n + 1) // 2) <= c + 1 + Fr(2 * c, n) == W
    # all admissible (m, eps); for each, x + c/P is largest at the smallest admissible P = max(1, C(m,2))
    slack = None
    for m in range(2, n + 1):
        for eps in (0, 1):
            x = q * (m - 1) + eps
            if x * x > n * (n * n - 2):
                continue                                        # impossible by Cauchy-Schwarz
            assert x <= c + 1
            P = max(1, C(m, 2))
            if P > c:
                continue                                        # more positive pairs than pairs in S: impossible
            s = W - (x + Fr(c, P))
            assert s >= 0, (q, m, eps, P)
            slack = s if slack is None else min(slack, s)
    # equality case: M <= c F is false
    assert M - c * F == Fr(v * (q ** 3 + q - 2), 4) and M - c * F > 0
    # q = 3: two 3-subsets of the 4 blocks share at least 2 blocks, which then share 2 + 1 + 2 = 5 > n points
    if q == 3:
        for A3 in itertools.combinations(range(4), 3):
            for B3 in itertools.combinations(range(4), 3):
                assert len(set(A3) & set(B3)) >= 2
        assert 2 + 1 + 2 > n
    return slack


def part7(q):
    """The nearby family k = q^2+q+2, v = qk+q+1 (Section 6 of the note): every scalar step of its proof."""
    n, k = q + 1, q * q + q + 2
    v = q * k + q + 1
    M, F = C(v, 2), v
    c, W = C(n, 2), C(n + 1, 2)
    assert k - 2 == q * n and v - 2 == q * (k - 2) + 3 * q - 1 and 0 < 3 * q - 1 < k - 2
    assert ceil_div(v - 2, k - 2) == n
    assert n * (v - 1) == k * (k - 1) - 2 and ceil_div(n * (v - 1), k - 1) == k
    assert ceil_div(v * k, k) == v                              # L(v,k,3) = v
    assert n * (k - 2) - (v - 2) == (q - 1) ** 2 == q * (q - 2) + 1
    assert k - n == q * q + 1 and q * q + 1 > 2
    assert v * C(k, 2) - n * M == F                             # sum of the deviations is F = v
    for f in (1, 2):
        assert n + f < f * W
    assert W - 1 - n == Fr((n - 2) * (n + 1), 2) > 0
    assert (q - 2) * phi(q) + phi(1) - (q - 1) * c == 1 - c < 0  # tight pairs
    if q <= 40:                                                 # the convexity maximum, exhaustively
        assert best((q - 1) ** 2, q, lambda g: 0, 0) == (q - 2) * phi(q) + phi(1)
    return v, k


def schoenheim(v, k, t):
    x = 1
    for i in range(t - 1, -1, -1):
        x = ceil_div((v - i) * x, k - i)
    return x


def part8(q, t):
    """Last open question: the Schoenheim bound of both t-dimensional analogues is q H_t."""
    H = sum(q ** j for j in range(t))
    assert schoenheim(q * (H - 1), H - 1, t) == q * H
    assert schoenheim(q * H, H, t) == q * H
    return H


def partitions(total, cap, maxq, q):
    """All multisets of positive integers <= cap with the given total and at most maxq parts equal to q."""
    out = []

    def rec(rem, top, cur, nq):
        if rem == 0:
            out.append(tuple(cur))
            return
        for g in range(min(top, rem), 0, -1):
            if g == q and nq >= maxq:
                continue
            cur.append(g)
            rec(rem - g, g, cur, nq + (g == q))
            cur.pop()
    rec(total, cap, [], 0)
    return out


def part5(q):
    """Exhaustive maxima of sum C(1+g,2) for tight pairs of family 2."""
    c = C(q + 1, 2)
    D0 = q * (q - 1) + 1
    assert best(D0, q, lambda g: 0, 0) - (q - 1) * c == 1                            # any tight pair: d_p <= 1
    assert best(D0, q, lambda g: 1 if g == q else 0, q - 2) - (q - 1) * c == 3 - q   # ordinary pairs: d_p <= 3 - q
    if q <= 7:
        lists = partitions(D0, q, q - 2, q)
        top = max(sum(phi(g) for g in L) for L in lists)
        arg = [L for L in lists if sum(phi(g) for g in L) == top]
        assert top - (q - 1) * c == 3 - q and arg == [tuple([q] * (q - 2) + [q - 1, 2])], arg
    return True


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--qmax", type=int, default=400)
    ap.add_argument("--qmax-local", type=int, default=9)
    ap.add_argument("--coverings", default="3,4,5")
    a = ap.parse_args()
    print(f"check_paper.py --qmax {a.qmax} --qmax-local {a.qmax_local} --coverings {a.coverings}")
    print("Family 1: C(q^3+q^2, q^2+q, 3)")
    worst = []
    for q in range(3, a.qmax + 1):
        m, f, name = part1(q)
        worst.append((q, m, f, name))
    print(f"Part 1: all identities and inequalities hold for 3 <= q <= {a.qmax}.")
    for q, m, f, name in worst[:7]:
        print(f"  q = {q}: smallest doubled margin {m} (f = {f}, {name})")
    for q in range(3, a.qmax_local + 1):
        part2(q)
    print(f"Part 2: the closed-form bounds dominate the exhaustive local maxima for 3 <= q <= {a.qmax_local}.")
    for q in map(int, a.coverings.split(",")):
        v, k, n = part3(q, 1)
        print(f"Part 3: q = {q}: {n} blocks of size {k} cover all {C(v, 3)} triples of {v} points.")
    print("Family 2: C(q^3+q^2+q, q^2+q+1, 3)")
    slacks = []
    for q in range(3, a.qmax + 1):
        slacks.append((q, part4(q)))
    print(f"Part 4: all scalar identities and inequalities hold for 3 <= q <= {a.qmax}.")
    for q, s in slacks[:5]:
        print(f"  q = {q}: smallest slack W - (d + j) for an inside pair with f = 1: {s}")
    for q in range(3, a.qmax_local + 1):
        part5(q)
    print(f"Part 5: tight-pair maxima d <= 1 (core) and d <= 3 - q (ordinary) hold exhaustively for 3 <= q <= {a.qmax_local};"
          f" the ordinary maximum is attained only by q-2 copies of q, then q-1 and 2, for 3 <= q <= {min(7, a.qmax_local)}.")
    for q in map(int, a.coverings.split(",")):
        v, k, n = part3(q, 2)
        print(f"Part 6: q = {q}: {n} blocks of size {k} cover all {C(v, 3)} triples of {v} points.")
    for q in range(3, a.qmax + 1):
        part7(q)
    print(f"Part 7: nearby family k = q^2+q+2, v = qk+q+1: every scalar step holds for 3 <= q <= {a.qmax}"
          f" (exhaustive tight-pair maximum for q <= 40).")
    for t in range(3, 9):
        for q in range(2, 31):
            part8(q, t)
    print("Part 8: for 3 <= t <= 8 and 2 <= q <= 30 the Schoenheim bound of C(q(H_t-1), H_t-1, t) and of C(qH_t, H_t, t) is qH_t.")
    print("ALL CHECKS PASSED")
