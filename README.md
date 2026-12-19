# The price of incentives on finite grids

[Paper](main.pdf) · [Manuscript](main.tex) · [Local scope comparison](OVERLAP.md)

The proofs use arbitrary real weights. The hidden-action model has two
efforts, nonnegative uncapped wages, zero outside utility, positive high-effort
signal probabilities and weak IC. The hidden-type model has finite ordered
values, positive masses, quasilinear utility and quadratic quality cost.
These are separate models. No extension to their simultaneous solution
or to strict implementation is claimed.

## Proof map

- [Agency.lean](Agency.lean) proves the rent bound, all equality cases,
  the MLRP and top-score tests, and the upper-tail optimum. Start with
  Agency.minimumWage, Agency.transferTest and Agency.orderedMinimum.
- [Screening.lean](Screening.lean) proves global IC from binding downward
  comparisons, the rent and payment bounds, construction on arbitrary
  grids, and optimality against all IC competitors with bottom participation.
  See Screen.optimalMenu, Screen.profitGap, Screen.distortion and
  Screen.primitiveTest. Weak one-sided IC by itself is insufficient.
- Pages 10–11 give hypotheses for all 36 theorems. [Statements.lean](Statements.lean)
  and [Audit.lean](Audit.lean) emit [signatures](statements.txt) and
  [axiom dependencies](axioms.txt). Each theorem uses only the standard
  Lean dependencies propext, Classical.choice and Quot.sound.
- [verify.py](verify.py) is standalone Python. It uses fractions.Fraction
  and the standard library to check examples and generate the two TikZ
  figure files. [verification.txt](verification.txt) records the checks.
  These finite exercises complement the universal proofs.

## Reproduce

Run from this directory with Lean and Mathlib 4.33.1, Python 3.10 or
newer, Bash, GNU coreutils, Poppler, qpdf and Tectonic 0.17.0. The checked
setup uses Python 3.14.8, the pinned Lake manifest, a shared package cache,
and Tectonic's cached bundle. For an offline rebuild elsewhere, provision
the matching dependencies and TeX bundle first. The build uses the pinned
toolchain path when available and otherwise searches PATH.

    sha256sum --check SHA256SUMS.txt
    ./build.sh

For a standalone numerical replay run python3 verify.py. The full build
regenerates signatures, axiom reports, numerical receipts, figures and PDF.
[audit.py](audit.py) checks theorem coverage, PDF text and metadata, and
the complete deliverable file list. [SHA256SUMS.txt](SHA256SUMS.txt)
covers every source, figure, receipt, document, configuration and script
apart from the manifest itself. Lake's transient build directory and linked
external dependencies are outside the deliverable.
