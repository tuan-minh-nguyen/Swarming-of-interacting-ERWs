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

The project uses Lean 4.33.1 with dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
Restore the dependency cache and verify Theorem 1.1 with:

```bash
lake exe cache get
bash scripts/verify.sh
```

Verify the diameter theorem and its independent supporting results with:

```bash
python3 scripts/check_diameter_statement.py
lake build SwarmDiameter
bash scripts/verify_diameter_support.sh
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j1 -t0 audit/SwarmRenewal.lean
lean -j1 -t0 -M 8000 audit/TwoTheorems.lean
```

The [GitHub Actions workflow](.github/workflows/diameter-checks.yml) specifies
the diameter build and audit stages. The checks permit only the foundational
axioms `propext`, `Classical.choice`, and `Quot.sound`.

See the [verification report for both theorems](docs/VERIFICATION-94cc7117.md)
and the [three-export consumer](audit/TwoTheorems.lean).

## Lean and manuscript checks

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/workflows/diameter-checks.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/workflows/diameter-checks.yml)

Every push to `main` runs the pinned Lean build, source checks and
manuscript-statement audit in
[`audit/ManuscriptStatements.lean`](audit/ManuscriptStatements.lean).
The audit is distinct from the already verified principal theorems.
The workflow does not compile the LaTeX manuscript.

### Latest verified checkpoint

- Theorems 1.1 and 1.2: verified; see the
  [principal theorem certificate](docs/VERIFICATION-94cc7117.md).
- Manuscript-statement audit: **48 of 49 declarations** passed individual
  elaboration and axiom checks at
  [`bc74dcf`](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/commit/bc74dcfe86716acc449cd4699d299461e87d97c5)
  ([CI run](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/runs/46357092443)).
  The complete audit did not pass at that revision.
- Verified additions include the separated-group estimates, random-set
  minimum occupation estimate, spatial exponential moments, record-duration
  second moment, occupation comparison, first-regeneration independence under
  both laws, and the abstract successive-block independence theorem.

The remaining checks are the general bounded record-reward identity
(`record_reward_average`), its newly added Cesàro formulation in ordinary
expectations, and the application of successive-block independence to the
actual finite regeneration paths. The current audit contains 54 declarations. It also checks finite-path observations
and integrability of the regeneration occupation count.
The number of audited declarations is not a completion percentage for the
manuscript. Only a successful build and axiom audit
certify a new checkpoint.

To replay the manuscript-statement audit after building the Lean libraries:

```bash
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j1 -t0 -M 8000 audit/ManuscriptStatements.lean > manuscript-statements.log 2>&1
python3 scripts/check_axioms.py manuscript-statements.log --expect 54
```

## Contributors

- [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/)
- [Open Math OS](https://www.openmathmodel.org/)

## License

This formalisation is licensed under the [Apache License 2.0](LICENSE).
Third-party components retain their respective licenses; see
[third-party notices](Swarm/THIRD_PARTY_LICENSES.txt).
