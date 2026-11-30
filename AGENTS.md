# Working on the formalisation

- Preserve the manuscript's model, parameter range, quantifier order, and
  dependence of constants. The main lower bound is chosen before the population
  size. Do not replace intermediate proof obligations with main-theorem premises.
- Do not add proof holes, custom axioms, or compiler-trust shortcuts to proofs.
  A release must have a complete proof and pass the full checks.
- Keep the toolchain and dependency revisions pinned. Never remove dependency
  artifacts or run `lake clean` to invalidate project files.
- Import specific Mathlib modules; keep the umbrella `import Mathlib` out of
  project sources. Verify every import change by compilation.
- Keep proof diagnostics in `audit/`. Check every project declaration's transitive
  axiom dependencies, not only a selection of theorem names.
- For Theorem 1.1, run `python3 scripts/check_sources.py`, the regression tests,
  and `bash scripts/verify.sh`. For Theorem 1.2, also run
  `python3 scripts/check_diameter_statement.py` and the complete GitHub Actions
  workflow `.github/workflows/lean-checks.yml`. The workflow replays the exact speed statements,
  the full Swarm axiom audit, the diameter theorem and the manuscript-statement
  audit with Lean trust level zero. Require both workflow jobs to pass.
  The full Swarm, diameter, and renewal/occupation support audits have
  distinct scopes; do not conflate them.
- Use fresh build directories for release measurements. Development resumes must
  validate source and artifact hashes and invalidate changed dependency closures.
- Measure elaboration changes with serial, interleaved comparisons. Do not raise
  resource limits and describe that as a speed improvement.
- The source inventory records the supplied proof text. An intentional proof
  revision requires an explicit record of the change, a check of the unchanged
  mathematical statement, and updated verification evidence.

- Maintain only the `main` branch. Retain modules in the main theorem import
  closures and independently certified supporting results. Verify dependencies
  before cleanup. Limit documentation to current model/theorem definitions,
  reproduction instructions, scope caveats, and verification evidence. Use Git
  history for superseded reports and historical measurements.
