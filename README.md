# Pair intersections and dense cores in the local transversal problem

Javi Lopez · 22 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](formal/Core.lean) · [Checks](checks/constants.py) · [Runs](https://github.com/Javilop/erdos-616-local-transversals/actions)

These are partial results on [Erdős #616](https://www.erdosproblems.com/616).
A transversal of a family of sets meets each member. Suppose all members
have size $r\ge 3$ and every nonempty subfamily whose union has size at
most $3r-3$ has a common point. Write $\tau$ for the least size of a transversal.

* **General bound.** For every integer $t\ge1$, if $\tau>t$, then
  $r+2>(5+10^{-5})t$. Thus $\tau\le\lceil(r+2)/(5+10^{-5})\rceil$.
  This changes the small correction in the denominator of
  [Cinna Davis's bound](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/linear-errors/)
  from $10^{-8}$ to $10^{-5}$. The change to the overall bound is small.
* **Dense traces.** If $\tau>t\ge1$ and some finite $K$ satisfies
  $3|E\cap K|\ge |K|+3t+2$ for every edge $E$, then $3r\ge16t$.
  In particular this covers $2t+1$ points of a common set of $3t+1$
  points in each edge. No condition on intersections outside that set
  is needed. This trace hypothesis is essential to the stated scope.

The general proof uses the minimum-pair method of Erdős, Hajnal and Tuza,
Davis's lists and split comparison. It supports a split by an intersection
of two actual list entries and compares different exchange sizes. The dense
case propagates large exterior intersections starting from a common omission.
See [Davis's discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1019)
for the previous obstruction.

## Verification scope

* [Core.lean](formal/Core.lean) proves the minimum-pair bound, the
  propagation argument and **Theorem 2 for finite families**. The theorem
  `Local616.nearCore` proves the final contradiction of Theorem 1 **given**
  a set of size $3t$ hit in at least $2t-8550z$ points by each edge, where
  $z=r+2-5t$ and $100000z\le t$. The finite reduction and the construction of
  this set are written proofs. The general theorem is not fully formalized.
* [Audit.lean](formal/Audit.lean) states both interfaces with explicit input
  conditions. The locality condition quantifies over each small vertex
  set and requires a common point for all edges contained in it. The
  existence of an edge follows from avoidance, so the case of no edges
  contained in that vertex set is harmless. Avoidance says that every
  set of at most $t$ points is disjoint from some edge.
* [verify.py](formal/verify.py) checks seven axiom reports against
  `propext`, `Classical.choice` and `Quot.sound`. Four altered interfaces
  must fail with a type mismatch. The script [ci/check.sh](formal/ci/check.sh)
  also replays Core and its imports with a fresh kernel. Interface tests
  detect mismatched proofs, without asserting that the altered statements are false.
* [constants.py](checks/constants.py) checks the margins using exact
  rationals and rejects five altered choices. It exercises the rounding
  lemma on 323,847 small inputs and the mixed-size intersection identity
  on 30,708 configurations. These are finite cross-checks.

## Finite checks of the near-core construction

The [worked examples](checks/near_core.md) use two explicit local families with $(t,r)=(3,17)$ and $(4,22)$. The [script](checks/near_core.py) follows trimming, completion, exchanges and deletion. It tests 135 splits and 3,948 nested comparisons and rejects 14 altered inputs or identities. The two examples give minimum core hits 6 and 8. Both lie outside the large-parameter contradiction regime. The general argument for the constant in Sections 4–8 is written.

## Reproduce

From the repository root on Linux or macOS with Python 3.10+, Lean and
Lake 4.36.0, Poppler and either Tectonic or pdfLaTeX:

```sh
shasum -a 256 -c SHA256SUMS     # or sha256sum -c SHA256SUMS
python3 -B checks/constants.py
python3 -B checks/near_core.py
bash checks/build.sh
cd formal
export LEAN_NUM_THREADS=2
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Lattice.Union
lake build
bash ci/check.sh
```

The document check builds in a temporary directory. Mathlib is pinned
in [lake-manifest.json](formal/lake-manifest.json). The two CI jobs
check the document and arithmetic, and the formalized portion, respectively.

Javi Lopez used OpenAI Codex extensively in the research, proof
development, formalization, programming, tests and writing. Anthropic Claude
reviewed earlier arguments. The paper includes the prior work and credits.

[MIT](LICENSE) covers original code and [CC BY 4.0](LICENSE-DATA) covers
the manuscript, notes and original test data where applicable.
