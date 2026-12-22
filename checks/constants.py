#!/usr/bin/env python3
"""Rational margins and finite cross-checks, independent of the Lean proof."""
from fractions import Fraction as Q
from itertools import combinations, product


def require(ok, label):
    if not ok:
        raise ValueError(label)


def margins(scale=100000, retain=Q(".989"), start=30, split=470, deficit=8550):
    # Units of z. For scale inequalities only z >= 1 is needed.
    require((scale-38)/Q(4) > 20000, "list length")
    require((3*scale+Q(2, 3))/(scale-38) < Q("3.01"), "diagonal")
    require(1-Q(20000, 100*19999) > retain, "retention")
    require(scale > 75+1 and 20000//100-5 >= 2, "representatives")
    # Section 5 is affine in s/z and sum x_i/z. Test vertices of
    # 0 <= s/z <= 1/3, 0 <= sum x_i/z <= 1 - 3s/z.
    for s, x in [(Q(0), Q(0)), (Q(0), Q(1)), (Q(1, 3), Q(0))]:
        D = 1-3*s
        require(2*s+22*D <= 22, "row comparison")
        w = D+s-x
        b = 2*w+2*(3*w+2*x)+4*(1+Q(".01")*s)+Q("6.015")*x+2*s
        require(b <= Q("14.015"), "initial two deficits")
        require((2*Q("14.015")+1)/retain <= start, "starting support")
        # Sections 4 and 6. a and j enter with nonnegative coefficients.
        for trimmed in (True, False):
            a = 0 if trimmed else start
            c = s+7*D if trimmed else a+s+D
            alphaplusbeta = (8 if trimmed else 2)*D
            require(c <= 38, "common part")
            private = 2*a+s+4*D+(2*D if trimmed else 0)
            exterior = 1+Q(".01")*s+Q("2.005")*alphaplusbeta
            require(exterior <= Q("1.004")+Q("2.005")*alphaplusbeta, "exterior")
            cost = 2*(c+D)+private+Q("1.004")+Q("2.005")*alphaplusbeta
            bound = Q("39.05") if trimmed else 4*a+Q("13.02")
            require(cost <= bound, "off the common completion")
            P = start+s+(8*D if trimmed else a+2*D)
            require(P+bound+max(1, start) <= 230, "completed deficit")
    require((2*230+1)/retain <= split, "completed support")
    eta = 4*split+22
    require(scale-1 > 2*15*eta, "dichotomy")
    require(4*4+2*(3+7+3) == 42 and scale-2 > 42*eta, "four subsets")
    require(2*(split+1)+4*eta <= deficit, "core coverage")
    require(3+3+11*deficit <= scale, "propagation")


def rounding():
    # Coordinates are scaled by two. Compute the largest possible overlap
    # threshold from each concrete pair of functions (Lemma 5).
    count = 0
    for n in range(1, 6):
        for t in range(1, n+1):
            units = list(combinations(range(n), t))
            rows = [(f, max(0, sum(f)-2*t),
                     [sum(f[i] for i in U) for U in units])
                    for f in product(range(3), repeat=n)]
            for f, ef, sf in rows:
                for g, eg, sg in rows:
                    limit = sum(a*b for a, b in zip(f, g))-4
                    require(any(2*(x+eg) >= limit and 2*(y+ef) >= limit
                                for x, y in zip(sf, sg)), "rounding")
                    count += 1
    return count


def exchange():
    # In each of three disjoint t-sets use bit masks. The two outside
    # subsets occupy a shared fourth t-set. Verify the signed identity
    # immediately preceding (13) with actual intersection cardinalities.
    num = 0
    for t in range(2, 5):
        full = (1 << t)-1
        groups = [[x for x in range(full+1) if x.bit_count() == d]
                  for d in range(t+1)]
        # By independent permutations fix I, I', J, N as initial segments.
        for i in range(t//2+1):
            for j in range(i, t//2+1):
                I = J = (1 << i)-1
                Ip = N = (1 << j)-1
                for dz, dy in product(range(full+1), repeat=2):
                    for ez, ey in product(groups[dz.bit_count()], groups[dy.bit_count()]):
                        S = (full^I, J, full^dz, ez)
                        T = (Ip, full^dy, full^N, ey)
                        cost = t-sum((x&y).bit_count() for x, y in zip(S, T))
                        rhs = ((J&dy).bit_count()-(N&dz).bit_count()
                               +dz.bit_count()-(ez&ey).bit_count())
                        require(cost == rhs, "mixed sizes")
                        num += 1
    return num


if __name__ == "__main__":
    margins()
    print("Rational margins passed")
    controls = [
        ({"scale": 90000}, "propagation"),
        ({"retain": Q(".99")}, "retention"),
        ({"start": 29}, "starting support"),
        ({"split": 466}, "completed support"),
        ({"deficit": 8549}, "core coverage"),
    ]
    for kwargs, expected in controls:
        try:
            margins(**kwargs)
        except ValueError as exc:
            if str(exc) != expected:
                raise
            print("Rejected altered margin:", expected)
        else:
            raise RuntimeError("negative control passed")
    print("Rounding instances:", rounding())
    print("Mixed-size comparisons:", exchange())
