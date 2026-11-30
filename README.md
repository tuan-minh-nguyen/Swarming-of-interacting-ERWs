# Swarming of interacting excited random walks

Lean formalisation of Theorems 1.1 and 1.2 of the manuscript
*Swarming of interacting excited random walks* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

## Model

All $N$ walkers start at zero on the integers, where $N\ge2$.
For walker $j$, let $L_n^j(x)$ count its visits to $x$ up to and including time $n$.
At time $n$, walker $i$ at $x$ jumps right with probability $p$ if
$\sum_{j\ne i}L_n^j(x)\ge m$, and with probability $1/2$ otherwise, where $m\ge 2$ is an integer and $\frac12<p<1$. All walkers jump simultaneously. 
The definitions are in [UniformArray.lean](Swarm/UniformArray.lean) and [Trajectory.lean](Swarm/Trajectory.lean).

## Theorem 1.1 — Common deterministic speed

For every integer $m\ge 2$ and $\frac12<p<1$, there exists a deterministic
constant $\kappa(m,p)>0$, independent of $N$, such that for every $N\ge2$
there exists a deterministic speed $v_N(m,p)$ satisfying

```math
\kappa(m,p)\le v_N(m,p)\le 2p-1,
\qquad
\lim_{n\to\infty}\frac{X_n^i}{n}=v_N(m,p)
\quad\text{almost surely for every }1\le i\le N.
```

The formal declarations are `M4Blk.main_claim` and
`M4Blk.main_claim_direct` in [BlkMeasure.lean](Swarm/BlkMeasure.lean).

## Theorem 1.2 — Swarm diameter

Define the diameter and running maximum by

```math
D_n=\max_{1\le i,j\le N}|X_n^i-X_n^j|,
\qquad M_n=\max_{0\le k\le n}D_k.
```

The exponent $\beta$ depends on $N$ and $m$ as follows:

| Parameters | $\beta$ |
| --- | ---: |
| $N=2$ | $2$ |
| $2\le m<N$ | $1$ |
| $3\le N\le m$ | $3$ |

There exist constants $c>0$ and $C\ge 1$, and a probability measure
$\nu$ supported on $[0,\infty)$, such that, almost surely, for all sufficiently large $n$,

```math
C^{-1}(\log n)^\beta\le M_n\le C(\log n)^\beta.
```

Moreover, $D_n$ converges in distribution to $\nu$, and for all
sufficiently large $x$,

```math
\exp(-Cx^{1/\beta})\le \nu([x,\infty))
\le \exp(-cx^{1/\beta}).
```

The theorem is [Swarming.swarm_diameter](SwarmDiameter/Main.lean).
Its proof covers all three parameter regimes.

## Verification

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/workflows/lean-checks.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/workflows/lean-checks.yml)

The project uses Lean 4.33.1 with dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
The [GitHub Actions workflow](.github/workflows/lean-checks.yml) checks
the exact principal theorem statements, supporting Lean proofs, and
manuscript statements on every push to `main`. The expanded workflow also
replays the full Swarm axiom audit.
Only the foundational axioms `propext`, `Classical.choice`, and `Quot.sound`
are permitted.

### Verification status

- Theorems 1.1 and 1.2: verified ([verification report](docs/VERIFICATION-94cc7117.md)).
- Diameter audit: 1,322 declarations verified.
- Manuscript-statement audit: **58 of 58 declarations verified** at
  [`de67429`](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/commit/de67429e254d5858d680e4f75f25237b098408a7)
  ([CI run](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/runs/46366507902)).
  In the [71-declaration run](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/runs/46371940256),
  69 declarations passed individual elaboration and axiom checks; two
  failed. The corrected batch awaits full verification.

The [statement-by-statement review](docs/STATEMENT-REVIEW.md) records the
correspondence with the manuscript and the remaining checks.
The workflow does not compile the LaTeX manuscript.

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
