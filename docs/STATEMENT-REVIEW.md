# Statement and model correspondence

This record covers the model, the two principal theorems, and the
statement-level coverage of the 21 numbered results in the manuscript.
It is not a line-by-line formalisation of the LaTeX proofs.
Successful proof checking is recorded separately in
[VERIFICATION-94cc7117.md](VERIFICATION-94cc7117.md).

## Main speed declarations

The checked manuscript is `main_1d-3.tex`, SHA-256
`b1727fd4da2a57742e79dcab6944c2d3e491ab5fcb93ad06036ca656bfa34ec1`.

`M4Blk.main_claim` and `M4Blk.main_claim_direct` in
[Swarm/BlkMeasure.lean](../Swarm/BlkMeasure.lean) each have source premises
$1/2<p<1$ and $m\ge2$ and no additional mathematical assumptions.
They choose $\kappa>0$ **before** $N$, and then for every $N\ge2$ choose a
deterministic $v\in[\kappa,2p-1]$. Almost surely, every walker has that speed.
The two declarations are alternative final assemblies using shared
dependencies, not independent proofs of every intermediate result.

## Actual probability model

The trajectory starts all walkers at zero. Local times include visits at time
zero. At each simultaneous update, every walker reads the **old** state and
reads other walkers' local-time sums only. Its right probability is $p$ when
that sum is at least $m$, and is $1/2$ otherwise.

The independent uniform variables are indexed using coordinates `Fin N × ℤ × ℕ`, each with law uniform on $(0,1)$ under the actual product
measure. The unused coordinate $k=0$ in the array does not affect the dynamics.
The trajectory increment uses $U\le\alpha$ for movement to the right.
Local times update only after the simultaneous jumps. A `Fin N` index replaces
the manuscript's indices $1,\ldots,N$ without changing the statement; total
division by zero at time zero is irrelevant to the eventual limit.

## Conditional independence and auxiliary scope

For the genuine conditional law of revealed coordinates, use
`Swarming.Enl.enl_fresh_law` and `Swarming.Enl.condExp_pattern_enl`.
`Transition.conditional_jumpLaw` fixes exact real-valued histories, which can
have probability zero; that identity alone must not be described as a
conditional probability law. Those different statements are not premises
added to the two principal theorems.

For the diameter, `spreadZ` means maximum position minus minimum position.
The running maximum uses times $0,\ldots,n$. The branch-wise logarithmic
exponents are $2$ for $N=2$, $1$ for $N\ge3,m<N$, and $3$ for $N\ge3,m\ge N$.
The definition used in the theorem is the actual trajectory of the interacting
walkers.

No manuscript erratum is asserted here, and no assumption that every
auxiliary formulation has an unconditional proof is made.

## Manuscript-statement audit

The source checked here is also named `main_1d(4).tex` (identical SHA-256
to the source recorded above). The following correspondence uses the
manuscript's LaTeX references and the declarations in
[`audit/ManuscriptStatements.lean`](../audit/ManuscriptStatements.lean),
unless a different module is indicated.

At [`de67429`](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/commit/de67429e254d5858d680e4f75f25237b098408a7),
[CI run 46366507902](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/runs/46366507902)
passed both workflow jobs, including all 58 manuscript declarations and
the 1,322-declaration diameter audit. All reported axiom dependencies were permitted.
In [CI run 46371940256](https://github.com/tuan-minh-nguyen/Swarming-of-interacting-ERWs/actions/runs/46371940256),
69 of 71 manuscript declarations passed their individual checks. The full
run failed and is not a replacement certificate. The corrected batch retains
all 71 statements.

The following table records statement coverage, not a count of completed
manuscript proofs.

| Manuscript reference | Lean declaration(s) | Scope |
| --- | --- | --- |
| `main` | `common_speed`, `M4Blk.main_claim` | Verified |
| `maxdistance` | `Swarming.swarm_diameter` | Verified in the principal theorem certificate |
| `crossing` | `crossing_stopped`, `crossing_at_time`, `crossing_conditional` | Integrated inequality certified; stopped conditional formulation passed individual checks in the 71-declaration run |
| `transience` | `transience` | Verified convergence and uniform sublinear backward displacement |
| `ball` | `ballistic` | Verified full liminf–limsup inequality with the constant chosen before N |
| `spatial` | `spatial_averages`, `spatial_moments`, `hstar_truncation`, `spatial_uniform_exponential_moments`, `spatial_uniform_real_exponential_moments`, `hstar_series_convergence` | Verified uniform nonnegative integral bounds, ordinary expectations and explicit backward series convergence |
| `max-spatial-sums` | `spatial_sums` | Verified |
| `occupation-comparison` | `occupation_comparison`, `occupation_projected_weights`, `occupation_projected_potential`, `occupation_correction_bounds`, `occupation_correction_sum`, `occupation_conditional_drift`, `occupation_martingale`, `occupation_martingale_moments`, `occupation_martingale_limit`, `occupation_uniform_bound` | Verified comparison inequality; expanded clause-by-clause audit submitted for verification |
| `group` | `separated_group_gap`, `group_potential_comparison`, `separated_group_enlarged_drift` | Verified, including the revealed-uniform filtration |
| `diameter` | `sublinear_diameter` | Verified |
| `tight` | `cubic_block` | Verified |
| `extremal-coalescence` | `extremal_coalescence_max`, `extremal_coalescence_min` | Verified |
| `record-trial` | `record_trial_stopped`, `record_trial_concentration`, `record_trial_conditional` | Integrated bound and concentration certified; stopped conditional formulation passed individual checks |
| `max-linear-block` | `linear_block` | Verified |
| `max-minimum-occupation` | `outside_minimum_occupation_all_scales` | Verified for outside-array measurable random sets and almost surely finite stopping times |
| `record-tightness` | `record_tightness` | Verified threshold formulation |
| `regen` | `regeneration_basic`, `first_regeneration_independence`, `seed_regeneration_independence`, `successive_blocks_iid`, `regeneration_path_factor`, `actual_regeneration_paths_iid` | Verified, including actual successive finite path independence |
| `record-average` | `finite_record_reward_cesaro`, `record_duration_second_moment`, `record_duration_second_moment_integrable`, `regeneration_basic` | Verified finite-path observation, nonnegative moment bounds and real integrability |
| `max-two-local` | `two_walker_block` | Verified |
| `max-occupation` | `regeneration_occupation_expectation`, `regeneration_occupation_integrable` | Both verified |
| `max-trial-lemma` | `max_trial_stopped`, `max_trial_conditional` | Integrated inequality certified; stopped conditional formulation passed individual checks |

### Formulation checks

- The new `stopped_martingale_conditional` declaration retains the probability of the conditioning event in the maximal deviation estimate. It passed the individual elaboration and axiom checks in the 71-declaration run.
- The stopped conditional probability statements are expressed as inequalities
  tested on measurable stopped events. The new record-trial conditional probability declaration uses the actual
  stopped sigma algebra and the integral testing characterization. The crossing and diameter-trial conditional formulations also passed individual checks;
  no conditioning on exact real-valued histories is used.
- The batch includes the projected weight and potential formulas, correction bounds, absolute correction sum, conditional drift, martingale property, logarithmic second moments, strong law, and uniform occupation bound for arbitrary positive error coefficient. Seven of the nine additional declarations passed individual checks. The martingale declaration had an incorrect namespace, and the uniform occupation bound had a finite-sum rewriting error; both are corrected in the next batch.
- The projected potential in the manuscript's occupation comparison agrees
  with `Swarming.Enl.ProjLedger.projH`, which is defined by conditional
  expectation for each fixed spatial argument. The verified spatial correction
  uses the weight at the previous site and the manuscript's exact endpoints.
- The spatial estimates use nonnegative integrals. The backward truncation
  formula and boundedness of the increasing truncations are verified.
  The joint uniform-in-N quantifier order is verified in
  `spatial_uniform_exponential_moments`. Ordinary real expectation bounds and explicit backward series convergence are also verified.
- Record durations are represented by extended natural numbers and converted
  to natural numbers in the finite sums. Their interpretation uses the
  almost-sure finiteness of record times. The verified second-moment bound is
  finiteness of the nonnegative integral; real integrability is also verified.
- The finite regeneration path is represented by its level, duration, and
  path stopped at that duration. The two verified declarations connect the
  existing first-block factorisation to mutual independence of these paths.
- This audit does not establish that the LaTeX proof is reproduced step by step.
  The repository does not currently compile or track the manuscript in CI.
