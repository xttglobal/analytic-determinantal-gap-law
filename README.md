# Short-interval gap probabilities at one thinning determine an analytic determinantal process

Paper: *Short-interval gap probabilities at one thinning determine an analytic determinantal process* ([doi:10.5281/zenodo.24700078](https://doi.org/10.5281/zenodo.24700078)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 formalisation of the paper's main results. It proves that, at one fixed nonzero coupling, the determinants of all sufficiently short intervals at every anchor determine a jointly real-analytic Hermitian kernel on a connected open interval up to an analytic phase gauge and one global choice of conjugation, that one-thinning short-interval gap probabilities therefore determine the law of the process, and that a pair of smooth rank-two kernels shows that smoothness is not enough.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` compiles the library `GapLaw`: the root module `GapLaw.lean` and the 116 modules it imports. The paper's results are in `GapLaw/`; the analysis of integral operators with analytic kernels (trace cycles, minor expansions, moving intervals) is in `GapLaw/IntegralKernel/`; nuclear operators, the Hilbert trace and the Fredholm determinant are in `Foundations/`. `Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay the proofs in the Lean kernel after the build, run `LEAN_NUM_THREADS=1 lake env leanchecker -v GapLaw Foundations`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 (interval identifiability): equal short-interval data at one coupling $\kappa\ne0$ if and only if gauge equivalence up to conjugation (in Lean, transposition, which agrees with conjugation for Hermitian kernels) | `GapLaw.shortData_iff_equivalent` | `GapLaw/TransverseJetAssembly.lean` |
| Theorem 1: the data on the open intervals $(a,a+t)$ | `GapLaw.shortData_iff_open_windows` | `GapLaw/MeasurableWindows.lean` |
| Theorem 1, last sentence: equal determinants on every relatively compact measurable set at every complex coupling, realized by nuclear operators | `GapLaw.EquivalentOn.det_eq_of_nullMeasurable`, `GapLaw.restrictedDet_realized_of_nullMeasurable` | `GapLaw/MeasurableWindows.lean` |
| Corollary 2 (identifiability of the law) | `GapLaw.law_eq_of_short_observations` | `GapLaw/TransverseJetAssembly.lean` |
| §1: equality of all pointwise principal minors characterizes the same equivalence | `GapLaw.equivalent_iff_all_minors` | `GapLaw/Identifiability.lean` |
| Lemma 3 (mixed triangle integral) | `GapLaw.IntegralKernel.Triangle.mixedIntegral_pos` | `GapLaw/IntegralKernel/Triangle.lean` |
| Corollary 4 (a differential test) | `GapLaw.equivalent_iff_differentialTest`, `GapLaw.shortData_iff_differentialTest` | `GapLaw/Differential.lean`, `GapLaw/TransverseJetAssembly.lean` |
| Proposition 5 (a smooth counterexample): smooth, strictly positive kernels | `GapLaw.SmoothExample.smooth_kernel`, `GapLaw.SmoothExample.kernel_positive` | `GapLaw/SmoothExample.lean` |
| Proposition 5: positive trace-class contractions | `GapLaw.SmoothExample.positive_contraction` | `GapLaw/SmoothExampleOperator.lean` |
| Proposition 5: equal short-interval determinants and the unequal longer interval | `GapLaw.SmoothExample.short_det`, `GapLaw.SmoothExample.det_difference`, `GapLaw.SmoothExample.long_det_ne` | `GapLaw/SmoothExample.lean` |
| Proposition 5: equal short-interval gap probabilities at every thinning | `GapLaw.SmoothExample.same_short_observations` | `GapLaw/SmoothExampleOpen.lean` |
| Proposition 5: the two laws, their factorial moments, and unequal longer-interval gap probabilities at every positive retention probability | `GapLaw.SmoothExample.concrete_laws` | `GapLaw/SmoothExampleMoments.lean` |

## Scope

Lean takes the determinantal processes as given. Corollary 2 takes the two probability measures and their determinantal count moments as hypotheses (`CountMoments`); the existence of the processes (Soshnikov's theorem) is not formalised. In Lean the gap probability of an interval $J$ at retention probability $\kappa$ is the expectation of $(1-\kappa)^{N(J)}$ (`emptyAfterThinning`); its interpretation as the probability that independent thinning leaves no point in $J$ is not formalised.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
