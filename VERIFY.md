# Verification record

Checked on 30 November 2026 with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, starting without a build cache for this project.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `7e12be0f2b151f7e1fae1718229862193b567eb887ab11ae9fee4e88ac7ea804`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (3714 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 17 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'GapLaw.shortData_iff_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.shortData_iff_open_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.EquivalentOn.det_eq_of_nullMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.restrictedDet_realized_of_nullMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.law_eq_of_short_observations' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.equivalent_iff_all_minors' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.IntegralKernel.Triangle.mixedIntegral_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.equivalent_iff_differentialTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.shortData_iff_differentialTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.smooth_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.kernel_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.positive_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.short_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.det_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.long_det_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.same_short_observations' depends on axioms: [propext, Classical.choice, Quot.sound]
'GapLaw.SmoothExample.concrete_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`LEAN_NUM_THREADS=1 lake env leanchecker -v GapLaw Foundations` replayed all 117 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.
