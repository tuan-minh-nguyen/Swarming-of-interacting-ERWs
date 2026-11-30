# Swarming of interacting excited random walks

Lean formalisation of Theorems 1.1 and 1.2 of the manuscript
*Swarming of interacting excited random walks* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

## Model

Fix integers $N\ge2$ and $m\ge2$, and let $p\in(1/2,1)$.
We consider $N$ interacting nearest-neighbour random walks
$\mathbf X=(X_n^1,\ldots,X_n^N)_{n\ge0}$ on $\mathbb Z$,
started at $X_0^1=\cdots=X_0^N=0$.
Let $\mathcal F_n=\sigma(X_k^i:0\le k\le n,\ 1\le i\le N)$ and let

```math
L_n^i(x)=\sum_{t=0}^n\mathbf{1}_{\{X_t^i=x\}}
```

be the local time of the $i$-th walk at $x$ up to time $n$.
The conditional transition law is

```math
\mathbb P(X_{n+1}^i=X_n^i\pm1\mid\mathcal F_n)
=\frac12\pm\left(p-\frac12\right)
\mathbf{1}_{\{\sum_{j\ne i}L_n^j(X_n^i)\ge m\}}.
```

Conditionally on $\mathcal F_n$, the $N$ jumps at time $n$ are independent.

The definitions are in [UniformArray.lean](Swarm/UniformArray.lean) and [Trajectory.lean](Swarm/Trajectory.lean).

## Theorem 1.1 — Common deterministic speed

For every $m\ge2$ and $p\in(1/2,1)$, there exists a deterministic constant
$\kappa(m,p)>0$ such that, for every finite $N\ge2$, there is a deterministic
$v_{N,m}(p)\in[\kappa(m,p),2p-1]$ satisfying

```math
\lim_{n\to\infty}\frac{X_n^i}{n}=v_{N,m}(p)
\quad\text{for every }1\le i\le N,\quad\text{almost surely}.
```

The formal declarations are `M4Blk.main_claim` and
`M4Blk.main_claim_direct` in [BlkMeasure.lean](Swarm/BlkMeasure.lean).

## Theorem 1.2 — Swarm diameter

Define

```math
\Delta_n:=\max_{1\le i\le N}X_n^i-\min_{1\le i\le N}X_n^i.
```

Let

| Parameters | $\beta_{N,m}$ |
| --- | ---: |
| $N=2$ and $m\ge2$ | $2$ |
| $N\ge3$ and $2\le m<N$ | $1$ |
| $N\ge3$ and $m\ge N$ | $3$ |

There are constants $c>0$ and $C\ge1$, depending only on $N,m,p$,
such that, almost surely, for all sufficiently large $n$,

```math
C^{-1}(\log n)^{\beta_{N,m}}
\le\max_{0\le k\le n}\Delta_k
\le C(\log n)^{\beta_{N,m}}.
```

Moreover, $\Delta_n$ converges in distribution to a finite nonnegative
random variable $\Delta_\infty$ as $n\to\infty$ and

```math
e^{-Cx^{1/\beta_{N,m}}}
\le\mathbb P(\Delta_\infty\ge x)
\le e^{-cx^{1/\beta_{N,m}}}
```

for all sufficiently large $x$.

The theorem is [Swarming.swarm_diameter](SwarmDiameter/Main.lean).

## Verification

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/workflows/lean-checks.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/workflows/lean-checks.yml)

Lean 4.33.1; dependencies are pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

### Verification status

- Theorem 1.1 (common deterministic speed): verified.
- Theorem 1.2 (swarm diameter): verified.
- Manuscript-statement audit: **71/71 declarations verified**.

[Successful CI run](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/runs/46393272549) ·
[Statement correspondence](docs/STATEMENT-REVIEW.md).

The audit checks Lean statements and proofs, not LaTeX compilation or
a line-by-line translation of the manuscript proofs.

### Reproducing the checks

Restore the dependency cache and verify Theorem 1.1:

```bash
lake exe cache get
bash scripts/verify.sh
```

Verify Theorem 1.2 and its supporting results:

```bash
python3 scripts/check_diameter_statement.py
lake build SwarmDiameter
bash scripts/verify_diameter_support.sh
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j1 -t0 audit/SwarmRenewal.lean
lean -j1 -t0 -M 8000 audit/TwoTheorems.lean
```

Verify the [manuscript statements](audit/ManuscriptStatements.lean):

```bash
lean -j1 -t0 -M 8000 audit/ManuscriptStatements.lean > manuscript-statements.log 2>&1
python3 scripts/check_axioms.py manuscript-statements.log --expect 71
```

## Contributors

- [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/)
- [Open Math OS](https://www.openmathmodel.org/)

## License

This formalisation is licensed under the [Apache License 2.0](LICENSE).
Third-party components retain their respective licenses; see
[third-party notices](Swarm/THIRD_PARTY_LICENSES.txt).
