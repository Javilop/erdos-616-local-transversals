#!/usr/bin/env python3
"""Independent finite examples for the near-core construction, Sections 4–8.

Only the Python standard library is needed. All sets are actual sets of
vertices. Probabilities are exact fractions. The small examples do not
satisfy the large-scale contradiction hypothesis of Theorem 1.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def check(ok, label):
    if not ok:
        raise ValueError(label)


def reject(label, test):
    try:
        test()
    except ValueError as exc:
        if str(exc) != label:
            raise
        return
    raise RuntimeError(f"mutation accepted: {label}")


def subsets(S, size):
    return [frozenset(u) for u in combinations(sorted(S), size)]


def mean(values):
    values = list(values)
    return Fraction(sum(values), len(values))


def key(S):
    return tuple(sorted(S))


class Example:
    """One edge per t-set of omitted vertices, with one shared exterior point."""

    def __init__(self, t, r):
        self.t, self.r = t, r
        self.base = frozenset(range(3 * t + 1))
        self.marker = 3 * t + 1
        self.edges = {}
        next_id = self.marker + 1
        marked = {frozenset(range(t)) - {a} | {3*t} for a in range(3)}
        for omit in subsets(self.base, t):
            e = self.base - omit
            if omit in marked:
                e = e | {self.marker}
            end = next_id + r - len(e)
            self.edges[omit] = e | frozenset(range(next_id, end))
            next_id = end
        self.vertices = frozenset(range(next_id))
        self.F = tuple(self.edges.values())
        self.rows = set()
        self.rejections = 0
        self.targets = set()
        self.count = Counter()

    def hypotheses(self):
        t, r, B = self.t, self.r, self.base
        check(len(self.F) == comb(len(B), t), "complete omissions")
        exterior = Counter()
        for omitted, edge in self.edges.items():
            check(B - edge == omitted and len(edge) == r, "edge trace and size")
            exterior.update(edge - B)
        check(exterior[self.marker] == 3 and
              all(n == 1 for v, n in exterior.items() if v != self.marker),
              "exterior supports")
        marked = [O for O, H in self.edges.items() if self.marker in H]
        check(all(len(x | y) == t + 1 for x, y in combinations(marked, 2))
              and len(frozenset.union(*marked)) == t + 1, "marked omissions")
        # A proposed transversal has k core points. Every t-set extending
        # them indexes an edge still to hit. Each exterior point hits at most 3.
        check(all(comb(len(B)-k, t-k) > 3 * (t-k) for k in range(t+1)),
              "avoidance")
        check(all(any(x in H for x in range(t+1)) for H in self.F),
              "upper transversal")
        # An empty subfamily intersection forces its omissions to cover B.
        # With four omissions the common omitted part has size at most
        # floor((4t-|B|)/3). With two marked omissions the remaining two
        # must partition the complement of their union, so this size is zero.
        check(3*t < len(B) and t+1+t < len(B) and t+1+2*t == len(B),
              "omission counts")
        outside = r - (len(B)-t)
        lower = min(len(B) - (4*t-len(B))//3 + 4*outside,
                    len(B) + 4*outside - 1,
                    len(B) - t + 5*outside - 2)
        check(lower > 3*r-3, "locality")
        # Compute the minimum over actual pairs. Record the three disjoint
        # omissions giving the seed edges, in their natural order.
        self.m = min(len(E & F) for E, F in combinations(self.F, 2))
        self.s = self.m - t
        self.z = r + 2 - 5*t
        self.delta = self.z - 3*self.s
        check(2*r <= 11*t+1 and (self.s, self.z, self.delta) == (1, 4, 1),
              "small parameters")
        self.seed = tuple(self.edges[frozenset(range(i*t, (i+1)*t))] for i in range(3))
        A, B1, C = self.seed
        check(len(A & B1) == self.m and len((A & B1)-C) == t, "minimum pair")

    def avoiding(self, unit):
        check(len(unit) == self.t and unit <= self.base, "avoided core unit")
        edge = self.edges[unit]
        check(not edge & unit, "avoidance witness")
        return edge

    def list_on(self, B, C, avoid):
        """Section 4. In these examples the residual pieces are singletons."""
        P, V, t = B & C, B | C, self.t
        check(len(P) == self.m and avoid <= P and len(avoid) == 1, "list input")
        entries = []
        for v in sorted(P - avoid):
            E = self.avoiding(P - {v})
            check(P & E == {v} and not E & avoid, "list trace")
            # Here x, l_E and lambda_E are all zero.
            check(len(B & E) == len(C & E) == self.m, "list excess")
            check(len(E & V) == 2*t+1 and len(E & (V-P)) == 2*t, "entry sizes")
            entries.append(E)
        check(len(set(entries)) == t, "list distinctness")
        pairs = list(permutations(entries, 2))
        check(all(len((E & F)-V) <= self.delta and len(E & F) <= 2*t+self.delta
                  for E, F in pairs), "off-union intersection")
        v0 = self.delta + Fraction(301, 100)*self.s
        check(mean(len((E & F)-V) for E, F in product(entries, repeat=2)) <= v0,
              "outside average")
        self.count["lists"] += 1
        self.count["ordered pairs"] += len(pairs)
        return tuple(entries)

    def supports(self, entries, target, trimmed=False):
        """Retain the ordered pairs, compute their rows and choose one."""
        t = self.t
        choices = []
        for E, F in permutations(entries, 2):
            neighbors = [A for A in entries if A != E and len(E & A) > 2*t]
            raw = E & F
            if len(raw) > 2*t and 100*len(neighbors) < len(entries):
                continue
            if len(raw) > 2*t:
                check(len(raw) == 2*t+1, "one-point trim")
                # Exercise every possible trim. Use the one keeping the
                # shared marker for the subsequent split construction.
                self.rows.update(raw - {v} for v in raw)
                R = raw - {min(raw)}
                reps = neighbors[:2]
                self.count["trimmed pairs"] += 1
            else:
                R, reps = raw, [E, F]
                self.rows.add(R)
            self.row_check(R, raw)
            self.rep_check(reps, R)
            choices.append((R, reps, raw))
        check(1000*len(choices) > 989*len(entries)*(len(entries)-1), "retention")
        deficit = mean(len(target-E) for E in entries)
        check(deficit == 0, "target deficit")
        offered = [c for c in choices if (len(c[2]) > 2*t) == trimmed]
        check(bool(offered), "requested support type")
        R, reps, raw = offered[0]
        j = len(target - R)
        check(j == int(trimmed) and Fraction(989, 1000)*j <= 2*deficit+self.delta,
              "support deficit")
        self.targets.add(target)
        return R, reps, raw

    def row_check(self, R, raw):
        check(R <= raw and len(R) == min(len(raw), 2*self.t), "row size")

    def rep_check(self, reps, R):
        check(len(set(reps)) == 2, "distinct representatives")
        check(all(len(R-A) <= 2*self.delta for A in reps), "row representatives")

    def three_units(self):
        t = self.t
        common = frozenset.intersection(*self.seed)
        lists, regions = [], []
        for i, A in enumerate(self.seed):
            B, C = self.seed[(i+1)%3], self.seed[(i+2)%3]
            lists.append(self.list_on(B, C, common))
            regions.append(((B & C) - A) | (A - (B | C)))
        check(len(common) == 1 and not any(G & H for G, H in combinations(regions, 2))
              and common | frozenset.union(*regions) == frozenset.union(*self.seed),
              "three-region partition")
        units = []
        for k, G in enumerate(regions):
            f, g = (dict((x, mean(int(x in E) for E in entries)) for x in G)
                    for i, entries in enumerate(lists) if i != k)
            # Round directly by maximizing the common mass on this instance.
            X = frozenset(sorted(G, key=lambda x: (-min(f[x], g[x]), x))[:t])
            check(sum(f.values()) == sum(g.values()) == t and
                  sum(f[x]*g[x] for x in G) == t and
                  all(f[x] == g[x] == 1 for x in X), "rounded unit")
            units.append(X)
        self.units = tuple(units)
        self.K = frozenset.union(*units)
        check(len(self.K) == 3*t and self.K == self.base - common, "rounded core")
        self.starts = []
        for i, entries in enumerate(lists):
            start = self.K - units[i]
            self.starts.append(self.supports(entries, start, trimmed=(i == 0)))

    def completion_check(self, target, L):
        check(len(L) == self.t and not L & target, "completion disjointness")

    def complete(self, z, P, Q):
        """One completion for both halves of an unordered split."""
        t = self.t
        R, reps, raw = self.starts[z]
        start = self.K - self.units[z]
        check(not P & Q and P | Q == start and len(P) == len(Q) == t, "split")
        T, U = P & R, Q & R
        for v in sorted(R - start):
            if len(T) < t:
                T = T | {v}
            else:
                U = U | {v}
        check(T | U == R and len(T) == len(U) == t, "row cover")
        H, J = self.avoiding(P), self.avoiding(Q)
        check(not (H & T or J & U or H & J & R), "split avoidance")
        for A in reps:
            alpha, beta = len(A & H)-self.m, len(A & J)-self.m
            c = len(A & H & J)
            check(alpha == beta == 0 and c == 1, "representative parameters")
            if raw == R:
                check((not R - A) and len(R-H) == len(R-J) == t, "untrimmed")
            else:
                check(len(R-A) <= 2*self.delta and
                      c <= len((A & H)-R) <= self.s+7*self.delta, "trimmed")
        A = reps[self.count["splits"] % 2]
        common = A & H & J
        L = (H & J) - A
        self.completion_check(start, L)
        check(not R & L, "exterior completion")
        first = self.list_on(A, H, common)
        second = self.list_on(A, J, common)
        for entries, part in ((first, P), (second, Q)):
            row, _, _ = self.supports(entries, part | L)
            check(row == part | L, "common support")
        self.count["splits"] += 1
        self.count["trimmed splits"] += int(raw != R)
        return L

    def all_splits(self):
        self.by_split = {}
        for z, Z in enumerate(self.units):
            target = self.K-Z
            for P in subsets(target, self.t):
                Q = target-P
                k = (z, frozenset((P, Q)))
                if k not in self.by_split:
                    self.by_split[k] = self.complete(z, P, Q)
        check(len(self.by_split) * 2 == 3*comb(2*self.t, self.t), "split coverage")
        check(min(len(R & S) for R, S in combinations(self.rows, 2)) == self.t-2,
              "row overlap")
        check(min(len(H & S) for S in self.targets for H in self.F) == self.t,
              "edge versus target")
        check(min(len(S & T) for S, T in combinations(self.targets, 2)) == self.t-1,
              "target overlap")
        check(min(len(H & R) for R in self.rows for H in self.F) == self.t-1,
              "row hits")

    def exchange(self, x, y, I, J):
        X, Y = self.units[x], self.units[y]
        z = 3-x-y
        P, Q = (X-I) | J, I | (Y-J)
        L = self.by_split[z, frozenset((P, Q))]
        D, E = self.units[z]-L, L-self.units[z]
        check(len(D) == len(E) == 1 and not E & self.K, "exchange exterior")
        return P | L, Q | L, D, E

    def mixed(self, x, y, z, I, Ip, J, N, alter=False):
        S, _, Dz, Ez = self.exchange(x, y, I, J)
        _, T, Dy, Ey = self.exchange(x, z, Ip, N)
        signed = len(J & Dy)-len(N & Dz)+len(Dz)-len(Ez & Ey)
        if alter:
            signed += 1
        check(self.t-len(S & T) == signed, "signed exchange")
        check(abs(signed) <= 1, "exchange error")
        self.count["nested comparisons"] += 1
        if I == Ip:
            _, _, Dx, _ = self.exchange(y, z, J, N)
            values = [len(I & Dx), len(J & Dy), len(N & Dz)]
            check(max(values)-min(values) <= 1, "equal-size comparison")
            self.count["equal sizes"] += 1
        elif I:
            self.count["strict positive sizes"] += 1

    def exchanges(self):
        a = self.t//2
        for x, y, z in permutations(range(3)):
            X, Y, Z = self.units[x], self.units[y], self.units[z]
            for j in range(a+1):
                for i in range(j+1):
                    for Ip in subsets(X, j):
                        for I, J, N in product(subsets(Ip, i), subsets(Y, i), subsets(Z, j)):
                            self.mixed(x, y, z, I, Ip, J, N)
        t = self.t
        expected = 6 * sum(comb(t, j)**2 * comb(j, i) * comb(t, i)
                           for j in range(a+1) for i in range(j+1))
        check(self.count["nested comparisons"] == expected, "nested coverage")
        check(self.count["strict positive sizes"] > 0 or a == 1, "mixed coverage")

    def coverage(self):
        t = self.t
        a = t//2
        complements = set()
        for x, y in permutations(range(3), 2):
            X, Y = self.units[x], self.units[y]
            for I, J in product(subsets(X, a), subsets(Y, a)):
                S, _, _, _ = self.exchange(x, y, I, J)
                C = self.K - (I | (Y-J))
                check(len(C-S) == len(S-C) == 1, "balanced replacement")
                complements.add(C)
        check(min(len(H & C) for C in complements for H in self.F) == t,
              "balanced hits")
        for H in self.F:
            X, Y, _ = sorted(self.units, key=lambda U: -len(U & H))
            removed = frozenset(sorted(X, key=lambda x: (x not in H, x))[:t-a])
            removed |= frozenset(sorted(Y, key=lambda x: (x not in H, x))[:a])
            C = self.K - removed
            check(C in complements and len(H & removed) >= t and len(H & C) >= t,
                  "core from balanced deletions")
        self.minimum(self.K)
        self.count["balanced complements"] = len(complements)

    def minimum(self, K):
        check(min(len(H & K) for H in self.F) == 2*self.t, "minimum core hit")

    def controls(self):
        def negative(label, test):
            reject(label, test)
            self.rejections += 1

        t, empty = self.t, frozenset()
        R, reps, raw = self.starts[0]
        bad = Example(t, self.r-1)
        # One point from each unit plus the common point, for t=4.
        # For t=3 the same covering is provided by four 3-sets on 10 points.
        if t == 4:
            omissions = [frozenset((j, j+4, j+8, 12)) for j in range(4)]
        else:
            omissions = [frozenset(a) for a in ((0,1,9), (0,2,9), (3,4,5), (6,7,8))]
        witness = [bad.edges[o] for o in omissions]
        check(not frozenset.intersection(*witness) and
              len(frozenset.union(*witness)) <= 3*bad.r-3, "local counterexample")
        negative("locality", bad.hypotheses)
        negative("row size", lambda: self.row_check(raw, raw))
        negative("distinct representatives", lambda: self.rep_check([reps[0]]*2, R))
        negative("completion disjointness",
               lambda: self.completion_check(self.K-self.units[0], self.units[1]))
        negative("target deficit",
               lambda: self.supports(self.list_on(self.seed[1], self.seed[2],
                    frozenset.intersection(*self.seed)), self.K-self.units[1]))
        negative("signed exchange", lambda: self.mixed(0, 1, 2, empty, empty, empty, empty, True))
        outside = min(self.seed[0] - self.base)
        negative("minimum core hit", lambda: self.minimum((self.K-{0}) | {outside}))


def run(t):
    example = Example(t, 5*t+2)
    example.hypotheses()
    example.three_units()
    example.all_splits()
    example.exchanges()
    example.coverage()
    print(f"t={t}, r={example.r}, edges={len(example.F)}, vertices={len(example.vertices)}")
    print("  " + ", ".join(f"{k}={v}" for k, v in sorted(example.count.items())))
    print(f"  |K|={len(example.K)}, minimum core hit={2*t}, distinct targets={len(example.targets)}")
    example.controls()
    check(example.rejections == 7, "control coverage")
    print(f"  {example.rejections} altered inputs or identities rejected")


if __name__ == "__main__":
    for size in (3, 4):
        run(size)
