#!/usr/bin/env python3
"""Finite calculations for the one-dimensional equivariant main conjecture.

Run with python3 -I -B verify.py. Only the standard library is used.
The checks use finite groups, integer arithmetic and truncated rings.
They do not evaluate global L-functions or establish the general theorems.
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb, gcd

if not __debug__:
    raise RuntimeError("checks require assertions")


def vp(x, p):
    """Valuation, with a sentinel above all finite bounds for zero."""
    if not x:
        return 10**6
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


def clean(x, m):
    return {i: v % m for i, v in x.items() if v % m}


def add(x, y, m, scale=1):
    z = x.copy()
    for g, b in y.items():
        z[g] = z.get(g, 0) + scale * b
    return clean(z, m)


def image(x, f, m):
    z = defaultdict(int)
    for g, b in x.items():
        z[f(g)] += b
    return clean(z, m)


class Basis:
    """Sparse column reduction over F_p, with a recorded solving matrix."""

    def __init__(self, p):
        self.p, self.rows = p, {}

    def reduce(self, x, y):
        while x:
            i = min(x)
            if i not in self.rows:
                break
            t = -x[i]
            a, b = self.rows[i]
            x = add(x, a, self.p, t)
            y = add(y, b, self.p, t)
        return x, y

    def put(self, x, label=0):
        a, b = self.reduce(x, {label: 1})
        if not a:
            return False
        k = min(a)
        c = pow(a[k], -1, self.p)
        self.rows[k] = (add({}, a, self.p, c), add({}, b, self.p, c))
        return True

    def solve(self, x):
        a, b = self.reduce(x, {})
        assert not a
        return add({}, b, self.p, -1)

    def rank(self):
        return len(self.rows)


class Layer:
    """Coordinates (q,central digit,T-degree). q is an integer in P/<c>.
    Full group algebra over Z/p^9, T^2=0. No division by p in that ring.
    """

    def __init__(self, p, r, t, extra=False, carry=False):
        self.p, self.r, self.t = p, r, t
        self.extra = extra
        self.mod = p**9
        self.one = {(0, 0, 0): 1}
        self.pi = {(0, 0, 0): -1, (0, 1, 0): 1}
        if not extra:
            self.name = "H%d/t%d" % (r, t)
            N, B = p ** (t - 1), p ** (r - 1)
            self.N, self.size = N, N * B
            powers = [pow(1 + p, b, p * N) for b in range(B)]

            def op(g, h):
                b, a = divmod(g, N)
                d, c = divmod(h, N)
                z, x = divmod(a + powers[b] * c, N)
                return x + N * ((b + d) % B), z % p

            self.gens = [1, N]
        else:
            self.name = "E%d/%s" % (r, "p2" if carry else "p")
            self.N, self.size = p**r, p ** (2 * r)
            coords = [tuple(g // (p**i) % p for i in range(2 * r)) for g in range(self.size)]

            def op(g, h):
                x, y = coords[g], coords[h]
                k = sum(((a + b) % p) * p**j for j, (a, b) in enumerate(zip(x, y)))
                z = sum(x[i + r] * y[i] for i in range(r))
                if carry:
                    z += (x[0] + y[0]) // p
                return k, z % p

            self.gens = [p**i for i in range(2 * r)]
        self.Q = range(self.size)
        if self.size <= 100:
            table = [[op(i, j) for j in self.Q] for i in self.Q]
            self.op = lambda i, j: table[i][j]
        else:
            self.op = op
        self.ip = {0: self.one, 1: self.pi}
        for n in range(2, 8):
            self.ip[n] = self.mul(self.ip[n - 1], self.pi)
        self.invs = {}
        self.cls, self.partner, self.tree = {}, {}, []
        # BFS of conjugacy classes by generators.
        for i in self.Q:
            if i in self.cls:
                continue
            self.cls[i] = i
            orbit = [i]
            for g in orbit:
                for u in self.gens:
                    h, z = self.ad(u, g)
                    if h not in self.cls:
                        self.cls[h] = i
                        orbit.append(h)
                        self.tree.append((u, g, h))
        # Search in full centralizer for p=3. At larger p use both cyclic axes.
        test = (
            self.Q
            if self.size <= 100
            else (list(range(self.N)) + list(range(self.N, self.size, self.N)))
        )
        for i in sorted(set(self.cls.values())):
            for u in test:
                if self.ad(u, i) == (i, 1):
                    self.partner[i] = u
                    break
        self.split = set(self.cls.values()) - set(self.partner)
        expect = {0} if extra else set(range(0, self.size, self.N**2))
        assert self.split == expect
        assert all(self.power(g, p**r)[0] == 0 for g in self.Q)

    def power(self, x, n):
        g = z = h = 0
        while n:
            if n & 1:
                g, d = self.op(g, x)
                z += h + d
            x, d = self.op(x, x)
            h = 2 * h + d
            n //= 2
        return g, z % self.p

    def ad(self, u, g):
        if u not in self.invs:
            self.invs[u] = self.power(u, self.p ** max(2, self.r) - 1)
        v, a = self.invs[u]
        h, b = self.op(u, g)
        j, d = self.op(h, v)
        return j, (a + b + d) % self.p

    def mul(self, x, y):
        z = defaultdict(int)
        for (i, a, l), b in x.items():
            for (j, c, m), d in y.items():
                if l + m < 2:
                    k, e = self.op(i, j)
                    z[k, (a + c + e) % self.p, l + m] += b * d
        return clean(z, self.mod)

    def plus(self, x, y, c=1):
        return add(x, y, self.mod, c)

    def conj(self, u, x):
        z = {}
        for (g, a, l), b in x.items():
            j, c = self.ad(u, g)
            z[j, (a + c) % self.p, l] = b
        return z

    def inverse(self, x):
        # Inverse by doubling the geometric interval, no field assumptions.
        y, z = self.one, self.plus(self.one, x, -1)
        for _ in range(24):
            if not z:
                assert self.mul(y, x) == self.one
                return y
            y = self.plus(y, self.mul(y, z))
            z = self.mul(z, z)
        raise AssertionError("nonunit or insufficient geometric length")

    def comm(self, u, v):
        delta = self.plus(self.conj(u, v), v, -1)
        return self.plus(self.one, self.mul(delta, self.inverse(v)))

    def digit(self, delta, n):
        # Reduce to D=Z_p[zeta_p][[T]]^Q. To divide by zeta-1,
        # first subtract the constant vector with equal average, then
        # take partial sums. Track a lost p-adic digit each time.
        out, p = {}, self.p
        groups = defaultdict(lambda: [0] * p)
        for (g, j, l), b in delta.items():
            groups[g, l][j] = b
        for k, row in groups.items():
            m = self.mod
            for _ in range(n):
                assert sum(row) % p == 0
                mean = sum(row) // p
                m //= p
                a = 0
                y = []
                for b in row:
                    a = (a + mean - b) % m
                    y.append(a)
                assert not a
                assert all((y[j - 1] - y[j] + mean - row[j]) % m == 0 for j in range(p))
                row = y
            assert m >= p
            if sum(row) % p:
                out[k] = sum(row) % p
        return out

    def classvec(self, x):
        return image(x, lambda g: (self.cls[g[0]], g[1]), self.p)

    def first(self, a):
        b = self.classvec(a)
        f = image(
            {k: v for k, v in b.items() if k[1] == 0},
            lambda h: (self.cls[self.power(h[0], self.p)[0]], 0),
            self.p,
        )
        return add(b, f, self.p, -1)

    def adic(self, n, g, l=0, t=1):
        return self.mul(self.ip[n], {(g, 0, l): t})

    def columns(self):
        # Verify the higher commutator columns multiplied on the right by its inner unit.
        # This avoids computing thousands of unnecessary geometric inverses.
        p, count = self.p, 0
        for n in (2, 3, 4):
            span = Basis(p)
            for g, u in self.partner.items():
                v = self.plus(self.one, self.adic(n - 1, g))
                num = self.plus(self.conj(u, v), v, -1)
                assert num == self.adic(n, g)
                col = self.digit(num, n)
                assert col == {(g, 0): 1}
                assert span.put(col)
                count += 1
            for u, g, h in self.tree:
                v = self.plus(self.one, self.adic(n, g))
                num = self.plus(self.conj(u, v), v, -1)
                col = self.digit(num, n)
                assert col == {(g, 0): p - 1, (h, 0): 1}
                assert span.put(col)
                count += 1
            assert span.rank() == self.size - len(self.split)
        return count

    def bridge(self):
        # Genuine orbit-sum unit. Check its first column on the
        # component with orbit length p in the first t=3 quotient.
        p, N = self.p, self.N
        if self.extra or self.t < 3:
            return None
        v = self.one.copy()
        for j in range(p):
            v[pow(1 + p, j, p * N) % N, pow(1 + p, j, p * N) // N, 0] = 1
        num = self.plus(self.conj(N, v), v, -1)
        j = ((pow(1 + p, p, p * N) - 1) // N) % p
        assert j and self.digit(num, 1) == {(1, 0): j}
        # Verify the actual quotient-ring inverse on the cyclic support.
        z = self.comm(N, v)
        b = self.first(self.digit(self.plus(z, self.one, -1), 1))
        assert sum(t for (g, l), t in b.items() if g % p) % p == j
        assert not any(g in self.split for g, l in b)
        return N, v

    def lifting(self):
        # Exhaust the first-coefficient linear span for the small models.
        p = self.p
        data, span = [], Basis(p)

        def insert(u, v):
            z = self.comm(u, v)
            assert image(z, lambda k: (k[0], k[2]), self.mod) == {(0, 0): 1}
            a = self.digit(self.plus(z, self.one, -1), 1)
            b = self.first(a)
            assert all(g not in self.split for g, l in b)
            assert sum(v for (g, l), v in b.items() if l == 0) % p == 0
            if span.put(a, len(data)):
                data.append(z)

        # First, the ordinary conjugation differences, and the constant c.
        for u, g, _ in self.tree:
            insert(u, self.plus(self.one, self.adic(1, g)))
        u = next(iter(self.partner.values()))
        a = next(g for g in self.Q if self.ad(u, g) == (g, 1))
        insert(u, self.adic(0, a))
        # Differences for equal grades. A spanning forest avoids duplicates.
        comp = {g: g for g in self.partner}

        def join(g, h):
            x, y = comp[self.cls[g]], comp[self.cls[h]]
            if x == y:
                return False
            for a in comp:
                if comp[a] == y:
                    comp[a] = x
            return True

        for u in self.Q:
            active = defaultdict(list)
            for g in self.Q:
                j, d = self.ad(u, g)
                if j == g and d:
                    active[d].append(g)
            for grade, elements in active.items():
                g = elements[0]
                for h in elements[1:]:
                    if not join(g, h):
                        continue
                    z = self.plus(self.adic(0, g), self.adic(0, h), -1)
                    x = z
                    for l in range(1, self.size + 1):
                        if not image(x, lambda k: k[0], p):
                            break
                        if l % p:
                            insert(u, self.plus(self.one, x))
                        x = self.mul(x, z)
            if active:
                g = active[min(active)][0]
                if join(g, self.power(g, 2)[0]):
                    z = self.plus(self.adic(0, g), self.one, -1)
                    x = z
                    for l in range(1, self.size + 1):
                        if not image(x, lambda k: k[0], p):
                            break
                        if l % p:
                            insert(u, self.plus(self.one, x))
                        x = self.mul(x, z)
        before = span.rank()
        bridge = self.bridge()
        if bridge:
            insert(*bridge)
        first_rank = self.size - len(self.split)
        assert before == first_rank
        assert span.rank() == first_rank
        # T-linear correction slots. Frobenius kills T in F_p[T]/T^2.
        higher = Basis(p)
        slots = []
        for l in (0, 1):
            for g, u in self.partner.items():
                if l:
                    insert(u, self.plus(self.one, self.adic(0, g, l)))
                higher.put({(g, l): 1}, len(slots))
                slots.append((u, g, l, 1))
            for u, g, h in self.tree:
                if l:
                    insert(u, self.plus(self.one, self.adic(1, g, l)))
                higher.put({(h, l): 1, (g, l): p - 1}, len(slots))
                slots.append((u, g, l, 0))
        assert span.rank() == higher.rank() == 2 * first_rank
        # A product defined independently of the solved coefficients.
        # Include non-linear, T-dependent, deep and noncommuting inputs.
        target = self.one
        indices = sorted({0, first_rank - 1, first_rank // 2, first_rank, len(data) - 1})
        for i in indices[::-1]:
            target = self.mul(target, data[i])
        g, u = next(iter(self.partner.items()))
        v = self.plus(self.one, self.adic(1, g, 0, 2))
        v = self.plus(v, self.adic(2, g, 1, 1))
        target = self.mul(target, self.comm(u, v))
        for n in range(2, 6):
            u, g, l, off = slots[(n * 13 + 2) % len(slots)]
            target = self.mul(
                target,
                self.comm(
                    u, self.plus(self.one, self.adic(n - off, g, l, n - 1 if n != 4 else 1))
                ),
            )

        # Solve the first digit, then update the same fixed inner slots.
        def error(goal, approx):
            return self.plus(self.mul(goal, self.inverse(approx)), self.one, -1)

        d1 = self.digit(self.plus(target, self.one, -1), 1)
        top = self.one
        for i, z in sorted(span.solve(d1).items()):
            for _ in range(z):
                top = self.mul(top, data[i])
        rem = self.mul(target, self.inverse(top))
        inner, approx, used = {}, self.one, []
        for n in range(2, 6):
            dn = self.digit(error(rem, approx), n)
            assert all(g not in self.split for g, l in self.classvec(dn))
            sol = higher.solve(dn)
            used.append(len(sol))
            for i, z in sorted(sol.items()):
                u, g, l, off = slots[i]
                v = self.plus(self.one, self.adic(n - off, g, l, z))
                inner[i] = self.mul(inner.get(i, self.one), v)
            approx = self.one
            for i in sorted(inner):
                approx = self.mul(approx, self.comm(slots[i][0], inner[i]))
            assert self.digit(error(rem, approx), n) == {}
        assert sum(used) and not self.digit(error(target, self.mul(approx, top)), 5)
        matrix_det(self, target)
        return before, span.rank(), used


class Cyclo:
    """Z[x]/Phi_{p^a}(x), optionally modulo p^k; T^2=0."""

    def __init__(self, p, a, mod=0):
        self.ord = p**a
        self.step, self.mod = self.ord // p, mod
        self.deg = self.ord - self.step
        self.one = {(0, 0): 1}

    def red(self, data):
        out = defaultdict(int)
        for (i, l), b in data.items():
            i %= self.ord
            if i < self.deg:
                out[i, l] += b
            else:
                for j in range(i - self.step, -1, -self.step):
                    out[j, l] -= b
        if self.mod:
            return clean(out, self.mod)
        return {k: v for k, v in out.items() if v}

    def plus(self, x, y, s=1):
        z = x.copy()
        for k, b in y.items():
            z[k] = z.get(k, 0) + s * b
        return self.red(z)

    def root(self, a, coef=1, l=0):
        return self.red({(a, l): coef})

    def mul(self, x, y):
        z = defaultdict(int)
        for (i, l), b in x.items():
            for (j, m), c in y.items():
                if m + l < 2:
                    z[i + j, m + l] += b * c
        return self.red(z)

    def power(self, x, n):
        z = self.one
        while n:
            if n & 1:
                z = self.mul(z, x)
            n //= 2
            if n:
                x = self.mul(x, x)
        return z

    def det(self, cols):
        # Exterior product, iterated in prescribed column order.
        state = {0: self.one}
        for col in cols:
            nxt = {}
            for mask, coeff in state.items():
                for i, x in col.items():
                    if mask >> i & 1 or not x:
                        continue
                    k = mask | (1 << i)
                    sign = (-1) ** bin(mask >> (i + 1)).count("1")
                    term = self.mul(coeff, x)
                    nxt[k] = self.plus(nxt.get(k, {}), term, sign)
            state = {k: v for k, v in nxt.items() if v}
        return state.get((1 << len(cols)) - 1, {})


def matrix_det(m, target):
    """Evaluate full group-ring targets in the primitive matrix blocks."""
    p, n = m.p, m.N
    c = Cyclo(p, 2 if m.extra else m.t, p**5)

    def entry(g, b, j, tau):
        if not m.extra:
            y, x = divmod(g, n)
            k, i = divmod(j + y, n)
            return i, x * pow(1 + p, -i, c.ord) + b * n + k * tau
        # Y translates positions; X is diagonal with negative phase.
        # The carry model adds a primitive p^2-root to X_1.
        q = [g // (p**i) % p for i in range(2 * m.r)]
        pos = [(j // (p**i) + q[i + m.r]) % p for i in range(m.r)]
        i = sum(t * p**a for a, t in enumerate(pos))
        z = b - sum(x * y for x, y in zip(q, pos))
        return i, p * z + (q[0] if m.name.endswith("/p2") else 0)

    for tau in range(0, c.ord, c.ord // len(m.split)):
        for g, h in product(m.gens, repeat=2):
            k, b = m.op(g, h)
            for j in range(n):
                i, x = entry(h, 0, j, tau)
                a, y = entry(g, 0, i, tau)
                e, z = entry(k, b, j, tau)
                assert a == e and (x + y - z) % c.ord == 0
        cols = []
        for j in range(n):
            col = defaultdict(dict)
            for (g, b, l), coef in target.items():
                i, exp = entry(g, b, j, tau)
                col[i] = c.plus(col[i], c.root(exp, coef, l))
            cols.append(col)
        assert c.det(cols) == c.one


def primitive(m):
    """Actual orbit character sums, sparse determinants and leading digits."""
    p, t, n = m.p, m.t, m.N
    c = Cyclo(p, t)
    roots = [pow(1 + p, -j, c.ord) for j in range(n)]
    assert len(set(roots)) == n and set(roots) == set(range(1, c.ord, p))
    for a in range(c.ord):
        tr = {}
        for i in roots:
            tr = c.plus(tr, c.root(a * i))
        assert tr == (c.root(a, n) if a % n == 0 else {})
    z = c.root(n)
    pi = c.plus(z, c.one, -1)
    # Diagonal h and cyclic s with wrap scalar tau.
    for tau in range(0, c.ord, c.ord // len(m.split)):

        def det(a, b, d):
            cols = []
            for j, w in enumerate(roots):
                diag = c.plus(a, c.mul(b, c.root(w)))
                shift = c.mul(d, c.root(tau if j + 1 == n else 0))
                cols.append({j: diag, (j + 1) % n: shift})
            ans = c.det(cols)
            expected = c.plus(c.power(a, n), c.mul(c.power(b, n), z))
            expected = c.plus(expected, c.mul(c.power(d, n), c.root(tau)))
            assert ans == expected
            return ans

        assert det(c.root(0, 2), c.one, c.one)
        for l in (1, 2, 3):
            pl = c.power(pi, l)
            for a, b, s in [(1, 0, 0), (2, 1, -3), (0, 1, -1), (3, -1, 4)]:
                val = det(c.plus(c.one, pl, a), c.plus({}, pl, b), c.plus({}, pl, s))
                diff = c.plus(val, c.one, -1)
                # Divide in the exact Z[zeta_p] basis by N*pi^l.
                assert all(i % n == 0 and v % n == 0 for (i, _), v in diff.items())
                row = [diff.get((j * n, 0), 0) // n for j in range(p)]
                for _ in range(l):
                    assert sum(row) % p == 0
                    z0, mean, other = 0, sum(row) // p, []
                    for y in row:
                        z0 += mean - y
                        other.append(z0)
                    row = other
                # Full trace digit: coefficient at g=1 minus all g^p=1
                # in the reduced quotient, with the tau weight retained
                # integrally before reduction. For n=p both terms survive.
                expect = a
                if l == 1:
                    expect -= a + (b + s if n == p else 0)
                assert (sum(row) - expect) % p == 0


def wedderburn(p, r):
    # Enumerate Galois orbits on linear and primitive labels.
    B = p ** (r - 1)
    units = [u for u in range(1, B) if u % p]
    total = count = blocks = 0
    for t in range(1, r + 1):
        n, tail = p ** (t - 1), p ** (r - t)
        pairs = set(product(range(int(t > 1), p), range(tail)))
        count += len(pairs)
        while pairs:
            i, j = min(pairs)
            orbit = {(i * u % p, j * u % tail) for u in units}
            assert orbit <= pairs
            order = max(p if i else 1, tail // gcd(j, tail))
            assert len(orbit) == (order - order // p if order > 1 else 1)
            total += n * n * len(orbit)
            pairs -= orbit
            blocks += 1
    assert total == p ** (2 * r - 1)
    # Conjugacy count by independent generator search on full H_r.
    M = p**r
    seen, classes = set(), []
    for y, x in product(range(B), range(M)):
        if (x, y) in seen:
            continue
        orbit, seen0 = [x], {x}
        for z in orbit:
            for w in (z * (1 + p) % M, (z + 1 - pow(1 + p, y, M)) % M):
                if w not in seen0:
                    orbit.append(w)
                    seen0.add(w)
        j = min(vp(y, p), r - 1)
        assert len(orbit) == p ** (r - min(j, vp(x, p)) - 1)
        seen.update((z, y) for z in orbit)
        classes.append((y, orbit))
    assert len(classes) == count and len(seen) == total

    # Rows from coset labels on all slices. Rescale by class sizes.
    def rank(tests):
        rows = defaultdict(dict)
        for idx, (y, orbit) in enumerate(classes):
            for a, b in tests:
                if y % p**b:
                    continue
                for z in orbit:
                    if z % p**a == 0:
                        row = rows[a, b, y, z % p ** (a + b + 1)]
                        row[idx] = row.get(idx, 0) + 1
        basis = Basis(1000003)
        for k, v in rows.items():
            basis.put(v)
        return basis.rank()

    chain = [(0, j) for j in range(r)]
    assert rank(chain) == rank([(0, 0), (1, 1)]) == count
    for j in range(r):
        assert rank(chain[:j] + chain[j + 1 :]) < count
    assert rank([(0, 0), (0, r - 1)]) == count if r == 2 else (rank([(0, 0), (0, r - 1)]) < count)
    return total, count, blocks


def arbitrary_subgroups(p, r):
    """Enumerate every normal and nonnormal J and test all index witnesses.
    The rational row reductions are on slices with at most r*(p-1)+1 rows
    after transposition. No modular rank shortcut on a negative test.
    """
    n, M = r - 1, p**r

    def rank(rows):
        table = {}
        for v in rows:
            x = dict(v)
            while x:
                j = min(x)
                if j not in table:
                    table[j] = x
                    break
                row = table[j]
                t = x[j]
                x = {
                    i: row[j] * x.get(i, 0) - t * row.get(i, 0)
                    for i in x.keys() | row.keys()
                    if row[j] * x.get(i, 0) != t * row.get(i, 0)
                }
        return len(table)

    def labels(a, b, u, j):
        if j < b:
            return []
        if j == n:
            x = 0
        else:
            x = u * ((1 + p) ** (p**j) - 1) // ((1 + p) ** (p**b) - 1) % M
        rows = defaultdict(lambda: defaultdict(int))
        for v in range(x % p**a, M, p**a):
            h = min(j + 1, vp(v, p))
            key = (h, (v // p**h) % p) if h <= j else (h, 0)
            rows[v % p ** (a + b + 1)][key] += 1
        return list(rows.values())

    top = [labels(0, 0, 0, j) for j in range(r)]
    witness, good = [set() for _ in range(r)], []
    number = 0
    for a, b in product(range(r + 1), range(n + 1)):
        for u in range(p**a):
            if vp(u, p) + n - b < a:
                continue
            number += 1
            ok = True
            for j in range(r):
                rows = top[j] + labels(a, b, u, j)
                ok &= rank(rows) == 1 + (j + 1) * (p - 1)
                # Sum the irreducible characters with one primitive scalar
                # over all s^N-weights, taking inner products on J.
                # Only the axis h^(p^max(a,j)) remains, hence a cyclic
                # character sum, tested over all extendable h weights.
                k = max(a, j)
                order = p ** min(r - a, b + 1)
                for t in range(order):
                    z = 0
                    for scalar in range(1, p):
                        equal = (scalar * p ** (k - j) * order - t * p ** (k - a) * p) % (
                            p * order
                        ) == 0
                        if equal:
                            dim = p**n * p ** (r - k)
                            assert dim % p ** (r + n - a - b) == 0
                            z += scalar * (dim // p ** (r + n - a - b))
                    if z % p:
                        witness[j].add(a + b)
            if ok:
                good.append((a, b, u))
    assert witness == [{j} for j in range(r)]
    if r == 3:
        assert good == [(1, 1, 0)]
    else:
        assert len(good) == p + 2 and (0, 1, 0) in good
    print(
        "  subgroups",
        number,
        "full-rank partners of ab",
        len(good),
        "rational witness indices",
        [p ** min(x) for x in witness],
    )


def subgroup_bounds():
    # Test the endpoint count by a DP even allowing every abstract
    # normal interval and one exceptional double payment per start.
    best = [0]
    for i in range(1, 12):
        upper = max(
            a + b + 1 for b in range(best[-1] + 1) for a in range(b + 2) if b < best[-1] or a <= b
        )
        if i > 1:
            upper = max(upper, 2 * best[-2] + 2)
        best.append(upper)
        assert upper == 2**i - 1
    # Actual rank loss if one only uses a single cyclic derivative.
    for p in (3, 5, 7):
        basis = Basis(p)

        # Test generators 1+(x-1)^k of the principal units.
        def mul(x, y):
            z = defaultdict(int)
            for i, a in x.items():
                for j, b in y.items():
                    z[(i + j) % p] += a * b
            return clean(z, p)

        s = {0: p - 1, 1: 1}
        t = {0: 1}
        for i in range(1, p):
            t = mul(t, s)
            inv = v = add({0: 1}, t, p)
            for _ in range(p - 2):
                inv = mul(inv, v)
            assert mul(v, inv) == {0: 1}
            a = mul({j: j * b for j, b in v.items()}, inv)
            a.pop(0, None)
            assert sum(a.values()) % p == 0
            basis.put(a)
        assert basis.rank() == p - 2
        # p times the identity on a sum-zero integral basis.
        assert all(p * x != 0 and p * x % p == 0 for x in range(1, p))
    print("subgroups: normal height bounds", best[1:7], "cyclic derivative ranks 1 3 5")


def group_det(cols, orders):
    """Signed determinant in Z[product C_m], using coset transition labels."""
    zero = tuple(0 for _ in orders)
    d = {(0, zero): 1}
    for col in cols:
        new = defaultdict(int)
        for (mask, lab), v in d.items():
            for i, g, c in col:
                if not mask >> i & 1:
                    idx = mask | (1 << i)
                    h = tuple((x + y) % a for x, y, a in zip(lab, g, orders))
                    new[idx, h] += (-1) ** bin(mask >> (i + 1)).count("1") * v * c
        d = {k: v for k, v in new.items() if v}
    return {g: v for (mask, g), v in d.items()}


def cyclic_norm(p, a, b, x):
    cols = []
    for i in range(p):
        col = []
        for (h, s, t), v in x.items():
            q, j = divmod(i + s, p)
            col.append((j, (h, q, t), v))
        cols.append(col)
    y = group_det(cols, (a, b // p, p))
    frob = image(x, lambda g: (g[0] * p % a, g[1] % (b // p), 0), p)
    assert clean(y, p) == frob
    return y


def base_change():
    total = 0
    for p, e, d in product((3, 5, 7), (1, 2), (1, 2)):
        m, a = e + d - 1, p**e
        b = p**m
        for i in (1, 2):
            one = {(0, 0, 0): 1}
            x = dict(one)
            terms = [((1, 1, 0), i), ((2, 0, 1), -1), ((1, 2, 2), 1)]
            if m == 3 and p > 3:
                terms = terms[:1]
            for g, v in terms:
                x[g] = x.get(g, 0) + v
                h = (0,) + g[1:]
                x[h] = x.get(h, 0) - v
            B = b
            for j in range(1, m + 1):
                x = cyclic_norm(p, a, B, x)
                B //= p
                if j >= e:
                    assert clean(x, p ** (j - e + 1)) == one
                total += 1
        # Central witness initially invisible one digit below the trace.
        if e == 1:
            v = [1] + [0] * (p - 1)
            c = p ** (d - 1)
            for _ in range(p**d):
                v = [(1 - c) * x + c * y for x, y in zip(v, v[-1:] + v[:-1])]
            if d == 1:
                assert v == [1] + [0] * (p - 1)  # z^p=1, no finite valuation
            else:
                assert vp(v[1], p) == 2 * d - 1
            assert vp(c, p) < d
    # Nonconstant cubic input, mod 3 the missing central digit disappears.
    y = cyclic_norm(3, 3, 3, {(0, 0, 0): 1, (1, 1, 0): 1, (0, 1, 0): -1})
    assert y == {(0, 0, 0): 1, (1, 0, 0): 3, (2, 0, 0): -3}
    print(
        "base-change norm steps",
        total,
        "central z^p=1, d=2 cost 3",
        "cubic nonconstant norm 1+3z-3z^2",
    )


def metacyclic_cosets():
    # Exact theta with a finite cyclotomic label. The final width-nine
    # example uses the full noncommutative transitions, including inverses.
    count = 0
    for p, r in ((3, 2), (3, 3), (5, 2), (7, 2)):
        M, B = p**r, p ** (r - 1)
        for k in range(1, 5):
            terms = [
                (0, 0, 0, 1),
                (1, 0, 1, k * p),
                (2, 1, 2, 1),
                (k, B - 1, 1, -1),
                (p, 0, 0, p),
            ]
            old = None
            for j in range(r):
                w = p**j
                orders = (w * p, B // w, p)
                cols = []
                for i in range(w):
                    col = []
                    for a, b, t, v in terms:
                        y, target = divmod(i + b, w)
                        h = a * pow(1 + p, -target, M) % M
                        assert (h * pow(1 + p, target, M) - a) % M == 0
                        col.append((target, (h, y, t), v))
                    cols.append(col)
                cur = group_det(cols, orders)
                assert sum(cur.values()) % p == sum(t[-1] for t in terms) ** w % p
                if j:
                    assert old is not None
                    # Compute strict transfer from the p transition labels.
                    trans = defaultdict(int)
                    for (x, y, t), v in old.items():
                        a = b = 0
                        for i in range(p):
                            carry, target = divmod(i + y, p)
                            a += x * pow(1 + p, -(w // p) * target, p * w)
                            b += carry
                        trans[a % (p * w), b % (B // w), 0] += v
                    for a, b, l in set(cur) | set(trans):
                        z = cur.get((a, b, l), 0) - trans.get((a, b, l), 0)
                        h = (a * (1 + p) % (w * p), b, l)
                        assert cur.get(h, 0) - trans.get(h, 0) == z
                        assert z % gcd(a, w) == 0
                    count += 1
                old = cur
    print("integral coset determinant/transfer differences", count)


def local_digit():
    # Arithmetic at 13, both unit tests and the exact augmentation ideal.
    assert [pow(13, j, 9) for j in (1, 2, 3)] == [4, 7, 1]
    assert vp(13 - 1, 3) == 1 and vp(13**3 - 1, 3) == 2
    n = 0
    for u, v, d in product(range(-9, 10), range(-9, 10), range(-3, 4)):
        # D=(-u-v+3d)+u*z+v*z^2. D(1)=3d.
        a, b = -u - 2 * v, u - v
        norm = a * a - a * b + b * b
        assert (norm % 27 == 0) == (u % 3 == v % 3 == 0)
        for h in (0, 1, 2):
            assert (norm * 3 ** (2 * h + 2) % 3 ** (2 * h + 5) == 0) == (norm % 27 == 0)
        n += 1
    for x, y, cost in ((-1, 1, 1), (0, -3, 2), (-3, 3, 3)):
        assert vp(x * x - x * y + y * y, 3) == cost

    # All subgroups of order 9 in H_2 are abelian. Its full tame action
    # has order-9 inertia and a cyclic residue quotient of order 3.
    def mul(x, y):
        return ((x[0] + pow(4, x[1], 9) * y[0]) % 9, (x[1] + y[1]) % 3)

    P = list(product(range(9), range(3)))
    maximal = set()
    for i, j in product(range(3), repeat=2):
        if i + j:
            maximal.add(tuple(x for x in P if (i * x[0] + j * x[1]) % 3 == 0))
    assert len(maximal) == 4
    for J in maximal:
        assert len(J) == 9 and all(mul(a, b) == mul(b, a) for a, b in product(J, repeat=2))
    for g in P:
        assert mul(mul(g, g), g) == (3 * g[0] % 9, 0)
    assert mul((0, 1), (1, 0)) != mul((1, 0), (0, 1))
    print("At 13, e=9 f=3 |D|=27, valuation tests", n, "formal order 1, required 3")


def mobius():
    # W=Heisenberg(F3) and W=C3^2. Construct the subgroup lattice,
    # compute its actual Mobius values, compare the full coefficient
    # Möbius identity at each maximal S, including conjugate line orbits.
    records = []
    for size in (9, 27):

        def mul(x, y):
            a, b, c = x % 3, x // 3 % 3, x // 9
            d, e, f = y % 3, y // 3 % 3, y // 9
            return ((a + d) % 3 + 3 * ((b + e) % 3) + 9 * ((c + f + b * d) % 3)) % size

        def join(h, v):
            s = set(h) | set(v)
            while True:
                t = s | {mul(x, y) for x, y in product(s, repeat=2)}
                if t == s:
                    return frozenset(t)
                s = t

        lattice = [frozenset([0])]
        for h in lattice:
            for i in range(size):
                if i not in h:
                    k = join(h, [i])
                    if k not in lattice:
                        lattice.append(k)
        lattice.sort(key=lambda a: (len(a), sorted(a)))
        mu = {}
        for h in lattice:
            mu[h] = 1 if len(h) == 1 else -sum(v for k, v in mu.items() if k < h)
            assert sum(mu[d] * (5 ** (len(h) // len(d))) for d in mu if d <= h) % len(h) == 0
            if len(h) > 1:
                assert sum(mu[d] for d in mu if d <= h) == 0
        lines = [h for h in lattice if len(h) == 3]
        for s in [h for h in lattice if len(h) * 3 == size]:
            expansion = defaultdict(int, {h: mu[h] for h in lattice if h <= s})
            for l in lines:
                if l <= s:
                    continue
                central = frozenset(x for x in s if all(mul(x, y) == mul(y, x) for y in l))
                normal = frozenset(
                    x for x in s if {mul(x, y) for y in l} == {mul(y, x) for y in l}
                )
                assert central == normal
                for d in lattice:
                    if d <= central:
                        expansion[join(l, d)] -= mu[d]
            assert all(expansion[h] == mu[h] for h in lattice)
        records.append((size, len(lattice), mu[lattice[-1]]))
    print("Mobius (order, subgroups, top)", records)


def torsion():
    # T2 on the full nine-cycle. Test both the lower projection and
    # fixed-after-quotient condition, including the weighted sum.
    h = {tuple(3 * x[j % 3] for j in range(9)) for x in product(range(3), repeat=3)}
    covers = set()
    for diff, start in product(sorted(h), range(9)):
        v = [start]
        for z in diff:
            v.append((v[-1] + z) % 9)
        assert v[0] == v[-1]
        x = tuple(v[:-1])
        assert all(sum(pow(u, a, 9) * z for a, z in enumerate(x)) % 9 == 0 for u in (1, 4, 7))
        assert all(sum(x[i::3]) % 3 == 0 for i in range(3))
        covers.add(x)
    assert len(covers) == 243 and tuple(3 * (j // 3) for j in range(9)) in covers - h
    # Projection on regular W=C3^2 roots of order 9, H=Y[3].
    # All fixed lifts modulo H have constant residue. The C0-sum
    # is killed by 3, while there are nonfixed orbits of lengths 3,9.
    orbits = defaultdict(int)
    seen = set()
    for x in product(range(3), repeat=9):
        if x in seen:
            continue
        orbit = {
            tuple(x[(i + a) % 3 + 3 * ((j + b) % 3)] for j in range(3) for i in range(3))
            for a, b in product(range(3), repeat=2)
        }
        seen.update(orbit)
        l = len(orbit)
        orbits[l] += 1
        if l == 1:
            assert len(set(x)) == 1 and all(sum(x[j::3]) % 3 == 0 for j in range(3))
        else:
            stabilizer = 9 // l
            assert stabilizer in (1, 3) and stabilizer * l == 9
    assert set(orbits) == {1, 3, 9}
    for p, b, f in product((3, 5, 7), range(1, 5), range(4)):
        q = 1 + p**b
        assert vp((q ** (p**f) - 1) // (q - 1), p) == f
    print("T2 lifts", len(covers), "H", len(h), "C3^2 orbit counts", sorted(orbits.items()))


def extra_norm(m):
    """Lagrangian Y,Z even in the exponent-nine group; cosets are X.
    Only p=3 here. Compute theta_A as a full integral group determinant.
    """
    p, d, N = m.p, m.r, m.N
    c = Cyclo(p, 1)
    pi = c.plus(c.root(1), c.one, -1)

    def unpack(k):
        return tuple(k // (p**i) % p for i in range(d))

    for g in (1, N, 1 + N):
        cosets = []
        for i in range(N):
            kg, z = m.op(g, i)
            y, j = divmod(kg, N)
            # Natural coordinates are X^j Y^y Z^z.
            transition = unpack(y)
            cosets.append(
                [
                    (i, (0,) * (d + 1), 1),
                    (j, transition + (z,), -1),
                    (j, transition + ((z + 1) % p,), 1),
                ]
            )
        w = group_det(cosets, (p,) * (d + 1))
        assert sum(w.values()) == 1 and all(not any(g[:-1]) for g in w)
        assert clean(w, N) == {(0,) * (d + 1): 1}
        val = {}
        for h, a in w.items():
            val = c.plus(val, c.root(h[-1], a))
        q, digit = m.power(g, p)
        assert q == 0
        expected = c.power(c.plus(c.one, c.mul(c.power(pi, p), c.root(digit))), N // p)
        assert val == expected
    # Exhaust possible inertia generators and the full orbit sums in A.
    for g in m.Q:
        h, z = m.power(g, p)
        assert h == 0
        if g % N and z and d >= 2:
            assert (N // p) * z % p == 0
        if g % N == 0:
            assert z == 0
            assert all(m.ad(u, g)[0] == g for u in range(N))
            assert sum(m.ad(u, g)[1] for u in range(N)) % p == 0
    assert N**2 + (p - 1) * N**2 == p ** (1 + 2 * d)


def mixed(m):
    # In each abelian-by-cyclic quotient a0 at every orbit length
    # and s share the mixed partner x*s^l, [s,x]=c.
    p, N = m.p, m.N
    x, s = N // p, N
    assert m.ad(s, x) == (x, 1)
    for g in range(1, N):
        l = 1
        while pow(1 + p, l, N) * g % N != g:
            l *= p
        u = m.op(x, m.power(s, l)[0])[0]
        assert m.ad(s, u) == (u, 1)
        h, z = m.ad(g, u)
        assert h == u and z
    # A nonconstant first-level derivative at all primes, with the
    # nonunit integer factor retained in the separate primitive test.
    for a in (1, p - 1):
        v = m.plus(m.one, m.adic(0, x, 1, a))
        z = m.comm(s, v)
        assert m.digit(m.plus(z, m.one, -1), 1) == {(x, 1): a}


def rank_mod_p(rows, p):
    basis = {}
    for row in rows:
        a = [v % p for v in row]
        for j, b in basis.items():
            if a[j]:
                a = [(x - a[j] * y) % p for x, y in zip(a, b)]
        j = next((j for j, x in enumerate(a) if x), None)
        if j is not None:
            basis[j] = [x * pow(a[j], -1, p) % p for x in a]
    return len(basis)


def integer_determinant(matrix):
    a = [list(v) for v in matrix]
    n = len(a)
    sign = prev = 1
    for j in range(n - 1):
        if not a[j][j]:
            k = next((k for k in range(j + 1, n) if a[k][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign *= -1
        for h in range(j + 1, n):
            for k in range(j + 1, n):
                t = a[h][k] * a[j][j] - a[h][j] * a[j][k]
                assert not t % prev
                a[h][k] = t // prev
        prev = a[j][j]
    return sign * a[-1][-1]


def nonfree():
    """Track new fixed points, their lifts and the mixed-difference condition."""
    # Y=F3^(C3^2), represented as actual arrays, including stabilizer jumps on C.
    grid = list(product(range(3), repeat=2))
    lines = [(1, j) for j in range(3)] + [(0, 1)]

    def sh(x, s):
        return tuple(x[3 * ((i + s[0]) % 3) + (j + s[1]) % 3] for i, j in grid)

    def moments(x):
        return (
            sum(x) % 3,
            sum(a * i for a, (i, j) in zip(x, grid)) % 3,
            sum(a * j for a, (i, j) in zip(x, grid)) % 3,
        )

    def fixed(x):
        return [s for s in lines if sh(x, s) == x]

    def mixed(x, s, t, m):
        return all(
            (a - b - c + d) % m == 0 for a, b, c, d in zip(sh(sh(x, s), t), sh(x, s), sh(x, t), x)
        )

    generators = [
        tuple(int((i * s[1] - j * s[0]) % 3 == c) for i, j in grid)
        for s in lines
        for c in range(3)
    ]
    assert rank_mod_p(generators, 3) == 6 and all(moments(g) == (0, 0, 0) for g in generators)
    stats = Counter()
    for x in product(range(3), repeat=9):
        m = moments(x)
        fs = fixed(x)
        if fs:
            assert m == (0, 0, 0)
            stats["actual_nonfree"] += 1
        if all(moments(sh(x, s)) == m for s in lines):
            assert not m[0]
            if any(m):
                assert not fs
                stats["fixed_only_free"] += 1
            else:
                stats["H"] += 1
        else:
            assert m[0]
            stats["moving"] += 1
    assert stats == Counter(actual_nonfree=99, H=729, fixed_only_free=8 * 729, moving=2 * 3**8)
    # All 9^5 solutions of a mixed difference for a pair of coordinate lines.
    # The summands can have nonzero total separately. Test two independent actions.
    mc = carry = 0
    for a, b, c, d, e in product(range(9), repeat=5):
        v = (0, a, b)
        u = (c, d, e)
        x = tuple((v[i] + u[j]) % 9 for i, j in grid)
        assert mixed(x, (1, 0), (0, 1), 9)
        for r in (0, 1):
            assert sum((pow(4, w[r], 9) - 1) * q for w, q in zip(grid, x)) % 9 == 0
        if not sum(x) % 9 and 3 * sum(v) % 9:
            carry += 1
        mc += 1
    assert (mc, carry) == (59049, 13122)
    # Earlier fixed-lift control on nine cyclic labels.
    h = {tuple(3 * u[j % 3] for j in range(9)) for u in product(range(3), repeat=3)}
    lift = set()
    for y, j in product(sorted(h), range(9)):
        x = [j]
        for z in y:
            x.append((x[-1] + z) % 9)
        assert x[0] == x[-1]
        lift.add(tuple(x[:-1]))
    assert len(lift) == 243 and tuple(3 * (j // 3) for j in range(9)) in lift - h
    print(
        "actual nonfree",
        stats["actual_nonfree"],
        "new fixed with only free lifts",
        stats["fixed_only_free"],
        "moving",
        stats["moving"],
        "mixed arrays",
        mc,
        "nonzero cancelling sums",
        carry,
        "cyclic lifts",
        len(lift),
    )


def transfers():
    """Evaluate all subgroup terms in the rank-two Möbius formula."""
    # P=(C9 semidirect C3)^2. Elements (a,b,i,j) with A in the first two slots.
    W = list(product(range(3), repeat=2))
    A = list(product(range(9), repeat=2))
    O = (0, 0)
    one = (0, 0, 0, 0)

    def plus(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def mul(x, y):
        a, b, i, j = x
        c, d, k, l = y
        return ((a + pow(4, i, 9) * c) % 9, (b + pow(4, j, 9) * d) % 9, (i + k) % 3, (j + l) % 3)

    def inv(x):
        a, b, i, j = x
        return ((-pow(4, -i, 9) * a) % 9, (-pow(4, -j, 9) * b) % 9, -i % 3, -j % 3)

    def act(w, a):
        return ((pow(4, w[0], 9) * a[0]) % 9, (pow(4, w[1], 9) * a[1]) % 9)

    lines = [tuple(sorted([O, s, plus(s, s)])) for s in [(1, j) for j in range(3)] + [(0, 1)]]
    sub = [(O,)] + lines + [tuple(W)]

    def absize(U):
        return tuple(3 if any(u[k] for u in U) else 9 for k in (0, 1)) + (3, 3)

    def transition(U):
        reps, index = [], {}
        for w in W:
            if w not in index:
                for u in U:
                    index[plus(w, u)] = len(reps)
                reps.append(O + w)

        def step(k, x):
            y = mul(x, reps[k])
            l = index[y[2:]]
            z = mul(inv(reps[l]), y)
            assert z[2:] in U and mul(reps[l], z) == y
            return l, z

        return len(reps), step

    def transfer(U, x):
        # Coset calculation inside J_U, from J_U to A.
        v = one
        for w in U:
            y = mul(x, O + w)
            z = mul(inv(O + y[2:]), y)
            assert z[2:] == O
            v = mul(v, z)
        return v[:2]

    labels = 0
    for U in sub:
        for a, w in product(A, U):
            x = a + w
            assert mul(x, inv(x)) == one
            assert transfer(U, x) == tuple(len(U) * z % 9 for z in a)
            labels += 1

    def calc(U, terms):
        n, step = transition(U)
        size = absize(U)
        perm = [[0] * n for _ in range(n)]
        state = {(0, one): 1}
        for col in range(n):
            out = defaultdict(int)
            for x, weight in terms:
                row, z = step(col, x)
                perm[row][col] += weight
                for (mask, key), val in state.items():
                    if mask & (1 << row):
                        continue
                    sign = (-1) ** bin(mask >> (row + 1)).count("1")
                    k = tuple((key[j] + z[j]) % size[j] for j in range(4))
                    out[mask | (1 << row), k] += val * weight * sign
            state = {k: v for k, v in out.items() if v}
        poly = {k: v for (_, k), v in state.items()}
        assert sum(poly.values()) == integer_determinant(perm)
        push = defaultdict(int)
        for k, v in poly.items():
            push[transfer(U, k)] += v
        return push

    witnesses = [0, 0, 0]
    tests = 0
    extra_tests = enlarged = 0

    # Extraspecial quotient by <h_1^3 h_2^(-3)>. Coordinates in C9 x C3.
    def central_quotient(a):
        return ((a[0] + a[1]) % 9, a[1] % 3)

    def induced(w, b):
        return ((b[0] + 3 * (w[0] * (b[0] - b[1]) + w[1] * b[1])) % 9, b[1])

    assert all(
        central_quotient(act(w, a)) == induced(w, central_quotient(a)) for a, w in product(A, W)
    )
    assert all(
        any(induced(w, central_quotient(a)) != central_quotient(a) for a in A)
        for w in W
        if w != O
    )
    for r in range(1, 13):
        terms = [
            (one, 2),
            ((1, 1, 0, 0), -1),
            ((2, r % 9, 1, 0), r),
            ((r % 9, 2, 0, 1), -r),
            ((3, 0, 1, 2), 3),
            ((0, 1, 2, 1), 1),
        ]
        assert sum(w for x, w in terms) % 3
        push = [calc(U, terms) for U in sub]
        q = {a: push[0][a] - sum(v[a] for v in push[1:-1]) + 3 * push[-1][a] for a in A}
        quotient = defaultdict(int)
        for a in A:
            quotient[central_quotient(a)] += q[a]
            stab = sum(act(w, a) == a for w in W)
            assert q[a] % stab == 0 and all(q[act(w, a)] == q[a] for w in W)
            if stab == 9 and q[a] % 27:
                witnesses[0] += 1
            if (q[a] - 3 * push[-1][a]) % stab:
                witnesses[1] += 1
            for j, V in enumerate(lines, 1):
                assert q[a] == push[0][a] - push[j][a] - sum(
                    push[k][a] - push[-1][a] for k in range(1, 5) if k != j
                )
                assert (push[0][a] - push[j][a]) % sum(act(w, a) == a for w in V) == 0
            tests += 1
        assert len(quotient) == 27
        for b in quotient:
            stab = sum(induced(w, b) == b for w in W)
            a = ((b[0] - b[1]) % 9, b[1])
            small = sum(act(w, a) == a for w in W)
            assert stab % small == 0 and quotient[b] % stab == 0
            assert all(quotient[induced(w, b)] == quotient[b] for w in W)
            enlarged += int(stab > small)
            extra_tests += 1
        assert sum(q.values()) % 9 == 0
    for p, d in product((3, 5), (2, 3, 4)):
        s = p ** (d - 1)
        row = [1] + [0] * (p - 1)
        for _ in range(p**d):
            row = [(1 - s) * a + s * b for a, b in zip(row, row[-1:] + row[:-1])]
        assert s % (p**d) and vp(row[1], p) == 2 * d - 1
        witnesses[2] += 1
    assert min(witnesses) > 0
    assert (labels, tests, extra_tests, enlarged) == (1782, 972, 324, 144)
    assert witnesses[1] == 12
    print(
        "group order",
        len(W) * len(A),
        "label transfers",
        labels,
        "determinants",
        len(sub) * 12,
        "coefficient tests",
        tests,
        "sharp, omitted-top, extraspecial",
        witnesses,
    )
    print(
        "extraspecial order",
        len(W) * len(quotient),
        "projected tests",
        extra_tests,
        "larger stabilizers",
        enlarged,
    )


def higher_traces():
    """Check higher stabilizer divisibility and the line norm calculation."""
    # Two independent counts for elementary subgroups. The total stabilizer
    # may be strictly larger than its subgroup killed by p.
    frobenius = 0
    for p in (3, 5, 7):
        old = [1]
        for r in range(1, 8):
            counts = []
            mu = []
            for j in range(r + 1):
                a = b = 1
                for k in range(j):
                    a *= p**r - p**k
                    b *= p**j - p**k
                assert not a % b
                counts.append(a // b)
                assert counts[-1] == (old[j] if j < r else 0) + (
                    p ** (r - j) * old[j - 1] if j else 0
                )
                mu.append((-1) ** j * p ** (j * (j - 1) // 2))
                if j:
                    assert counts[-1] - (old[j] if j < r else 0) == p ** (r - j) * old[j - 1]
                    assert mu[j] == -(p ** (j - 1)) * mu[j - 1]
            assert sum(c * m for c, m in zip(counts, mu)) == 0
            for h in range(r, r + 4):
                mod = p**h
                for x in range(-9, 16):
                    assert (
                        sum(
                            n * m * pow(x, p ** (h - j), mod)
                            for j, (n, m) in enumerate(zip(counts, mu))
                        )
                        % mod
                        == 0
                    )
                    frobenius += 1
            old = counts
    # Action on Z/p^2 plus truncated Fp[X,Y]/(X,Y)^(p-1).
    # All p^2 elements act through commuting polynomials. Sum powers directly.
    tested = 0
    for p in (3, 5, 7):
        basis = [(a, b) for a in range(p - 1) for b in range(p - 1 - a)]
        for x, y in product(range(p), repeat=2):
            sums = [sum(comb(x * k, a) * comb(y * k, b) for k in range(p)) % p for a, b in basis]
            assert not any(sums)
            assert sum(pow(1 + p, k * (x + y), p * p) for k in range(p)) % (p * p) == p
            tested += 1
        # Omitting the radical condition permits a surviving top coefficient.
        assert sum(comb(k, p - 1) for k in range(p)) % p == 1
    print("higher stabilizer sums", frobenius, "nilpotent line norms", tested)


def digits():
    """Test the local field, normalized moments and affine variation law."""
    # F_13[T]/(T^3-3) is a field, and T has order nine.
    assert 3 not in {pow(j, 3, 13) for j in range(13)}
    y, one = (0, 1, 0), (1, 0, 0)

    def mul(a, b):
        u, v, w = a
        x, z, t = b
        return (
            (u * x + 3 * v * t + 3 * w * z) % 13,
            (u * z + v * x + 3 * w * t) % 13,
            (u * t + v * z + w * x) % 13,
        )

    def power(a, n):
        v = one
        for _ in range(n):
            v = mul(v, a)
        return v

    assert power(y, 3) == (3, 0, 0) and power(y, 9) == one
    assert power(y, 13) == power(y, 4) and vp(13**3 - 1, 3) == 2
    assert power(y, 1 + 13 + 13**2) == power(y, 3)
    # Independent computation in Z[zeta_3], augmentation polynomial at zeta.
    count = 0
    for a, b in product(range(-20, 21), repeat=2):
        u, v = -a - 2 * b, a - b
        norm = u * u - u * v + v * v
        for e in range(5):
            assert (norm * 3 ** (2 * e) % 3 ** (2 * e + 3) == 0) == (a % 3 == b % 3 == 0)
            count += 1

    # F3[C3 x C3] -> F3[C3] after z augmentation. Basis (z^i, gamma^j).
    def ring(a, b):
        return tuple(sum(a[i] * b[(j - i) % 3] for i in range(3)) % 3 for j in range(3))

    def add(a, b):
        return tuple((x + y) % 3 for x, y in zip(a, b))

    def scale(n, a):
        return tuple(n * x % 3 for x in a)

    zero = (0, 0, 0)
    distribution = Counter()
    for w in product(range(3), repeat=6):
        c1, c2 = w[:3], w[3:]
        c0 = add(one, scale(-1, add(c1, c2)))
        m1 = add(c1, scale(2, c2))
        m2 = add(c1, c2)
        q = scale(2, add(m2, scale(-1, ring(m1, m1))))
        # exp(L T+Q T^2) at z=1+T+T^2/2; inverse transform to label coordinates.
        b = add(q, scale(2, ring(m1, m1)))
        r2 = add(m1, b)
        r1 = add(m1, r2)
        assert (r1, r2) == (c1, c2)
        assert (m1 == q == zero) == (c0 == one and c1 == c2 == zero)
        distribution[m1, q] += 1
    assert len(distribution) == 729 and max(distribution.values()) == 1

    # Quadratic variation on actual labels (a,b,gamma). The projection forgetting
    # a is the identity unit. The mixed term can be nonzero.
    mixed = 0
    for w in product(range(3), repeat=6):
        weights = {(0, 0, 0): 1}
        for j, z in enumerate(w):
            k = j % 3
            u = j // 3 + 1
            weights[u, k, k] = z
            weights[0, k, k] = weights.get((0, k, k), 0) - z

        def moment(f):
            return tuple(
                sum(n * f(i, j) for (i, j, k), n in weights.items() if k == l) % 3
                for l in range(3)
            )

        def test(f):
            m = moment(f)
            return m, scale(2, add(moment(lambda i, j: f(i, j) ** 2), scale(-1, ring(m, m))))

        x, q = test(lambda i, j: i)
        assert test(lambda i, j: j) == (zero, zero)
        s = moment(lambda i, j: i * j)
        assert test(lambda i, j: i + j) == (x, add(q, s))
        mixed += int(s != zero)
    assert mixed
    print(
        "Frobenius 13 on order 9",
        power(y, 13),
        "charged residues",
        count,
        "moment pairs",
        len(distribution),
        "nonzero mixed terms",
        mixed,
    )


def two_generators():
    """Glue local characters for two generators whose differences have nonzero product."""
    # A = F_5[x,y]/(x,y)^3, with generators acting by 1+x and 1+y.
    # The basis is 1,x,y,x^2,xy,y^2. Pull back characters on xA and yA.
    p = 5
    basis = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

    def image_indices(direction):
        return [basis.index((i + direction[0], j + direction[1])) for i, j in basis if i + j < 2]

    left = image_indices((1, 0))
    right = image_indices((0, 1))
    common = set(left) & set(right)
    assert common == {basis.index((1, 1))}
    assert set(left) | set(right) == set(range(1, 6))

    # All local character pairs agreeing on the intersection.
    choices = list(product(range(p), repeat=3))
    compatible = {
        (a, b)
        for a, b in product(choices, repeat=2)
        if all(a[left.index(k)] == b[right.index(k)] for k in common)
    }
    # Enumerate restrictions of single characters of I_W A independently.
    restrictions = {
        (tuple(c[k - 1] for k in left), tuple(c[k - 1] for k in right))
        for c in product(range(p), repeat=5)
    }
    assert compatible == restrictions and len(compatible) == p**5
    print("Two-generator action, compatible character pairs", len(compatible))


def action_kernel():
    """Compare the relation space with the span of rank-at-most-two relations."""
    p = 3
    for n in (2, 3):
        vectors = list(product(range(p), repeat=n))
        simple = {tuple(a * b % p for a in w for b in u) for w, u in product(vectors, repeat=2)}
        scalar = []
        diagonal_kernel = []
        # In the quotient by the identity matrix, two pure tensors have
        # equal image exactly when their difference is a scalar matrix.
        for x, y in product(simple, repeat=2):
            z = tuple((a - b) % p for a, b in zip(x, y))
            if all(
                z[i * n + j] == (z[0] if i == j else 0) for i, j in product(range(n), repeat=2)
            ):
                scalar.append(z)
            # For the direct product, the action map retains the diagonal.
            if not any(z[:: n + 1]):
                diagonal_kernel.append(z)
        scalar_rank = rank_mod_p(scalar, p)
        product_rank = rank_mod_p(diagonal_kernel, p)
        assert scalar_rank == (1 if n == 2 else 0)
        assert product_rank == n * n - n
        print(
            "Mixed tensor relations, rank",
            n,
            "scalar quotient kernel defect",
            1 - scalar_rank,
            "direct product defect",
            n * n - n - product_rank,
        )


def brauer_map():
    """Fixed-label reduction in F3[C9] and push to the quotient C3."""
    p = 3
    fixed = (0, 3, 6)
    perm = [(4 * i) % 9 for i in range(9)]
    assert tuple(i for i, j in enumerate(perm) if i == j) == fixed

    def convolution(x, y):
        n = len(x)
        return tuple(sum(x[j] * y[(i - j) % n] for j in range(n)) % p for i in range(n))

    def keep(x):
        return tuple(x[i] for i in fixed)

    def project(x):
        return tuple(sum(x[j::p]) % p for j in range(p))

    # Invariant measures have three fixed coefficients and two free orbits.
    measures = [
        tuple(v[i // 3] if i % 3 == 0 else v[2 + i % 3] for i in range(9))
        for v in product(range(3), repeat=5)
    ]
    for x in measures:
        assert all(x[i] == x[perm[i]] for i in range(9))
        assert project(x) == (sum(keep(x)) % 3, 0, 0)
        for y in measures:
            assert keep(convolution(x, y)) == convolution(keep(x), keep(y))
    print(
        "Brauer map on C9, invariant measures",
        len(measures),
        "convolution pairs",
        len(measures) ** 2,
    )


def main():
    for p in (3, 5, 7):
        for r in (2, 3):
            info = wedderburn(p, r)
            print("H", p, r, "order/classes/blocks", info)
            arbitrary_subgroups(p, r)
            for t in range(r, 1, -1):
                m = Layer(p, r, t)
                primitive(m)
                mixed(m)
                count = m.columns()
                if p == 3:
                    detail = m.lifting()
                else:
                    m.bridge()
                    # Check the two distinct pivot families with actual
                    # truncated inverses in addition to all column identities.
                    g, u = next(iter(m.partner.items()))
                    for n in range(2, 6):
                        a = m.plus(m.one, m.adic(n - 1, g, 1))
                        z = m.comm(u, a)
                        assert m.digit(m.plus(z, m.one, -1), n) == {(g, 1): 1}
                        if m.tree:
                            u0, g0, h0 = m.tree[-1]
                            a = m.plus(m.one, m.adic(n, g0))
                            z = m.comm(u0, a)
                            assert m.digit(m.plus(z, m.one, -1), n) == {
                                (g0, 0): p - 1,
                                (h0, 0): 1,
                            }
                    detail = "sample inverses"
                print(" ", m.name, "split", len(m.split), "columns", count, "lift", detail)
    for d, carry in product((1, 2), (False, True)):
        m = Layer(3, d, 1, True, carry)
        assert m.size + 2 * m.N**2 == 3 ** (1 + 2 * d)
        assert len(m.partner) == m.size - 1
        extra_norm(m)
        print(m.name, "split", len(m.split), "columns", m.columns(), "lift", m.lifting())
    subgroup_bounds()
    metacyclic_cosets()
    mobius()
    torsion()
    base_change()
    local_digit()
    two_generators()
    action_kernel()
    nonfree()
    transfers()
    higher_traces()
    brauer_map()
    digits()
    print("PASS  All finite checks completed.")


if __name__ == "__main__":
    main()
