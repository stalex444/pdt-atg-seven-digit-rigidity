# Local verification record

Checked 29 December 2026. These checks are local. This file contains no Palomar registration claim.

| Check | Outcome |
|---|---|
| Lean and Lake | Lean 4.37.1, release commit 6be762c4573d467cf3159beda61a8e74cc269a36 |
| Mathlib | v4.37.1, commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf |
| Build | Challenge and Solution compiled, 4,561 Lake jobs reported. The only warnings were the eight deliberate challenge holes. |
| Statements | Lake Comparator found all eight solution statements identical to the challenge targets. |
| Axioms | Comparator accepted the lists. See [per-theorem output](verification/axioms.txt). |
| Kernel replay | All six checks in the [extended Comparator report](verification/comparator-paranoid-local.json) succeeded. These were Lean default, Lean paranoid, lean4lean, NanoDa, con-leche and con-ron. |
| Separate comparison | In verified mode, [con-ron](verification/con-ron-compare.txt) accepted 21,238 solution declarations and justified all eight challenge targets by name. |
| Optional Python reader | Decoded all eight tables and recomputed the seven-place counts, the shorter comparison and the residue collision pairs. |
| Metadata | Validated the v0.4 YAML schema, arXiv and MSC codes, module headers, file sizes, target names and source layout locally. |

## How to interpret the local run

The project was built with Lake in a new project build directory. Because dependencies were available as source archives, Lake's package overrides pointed to local extractions of the pinned Mathlib release and the dependency revisions in its manifest. The Mathlib binary cache was used. No alternate dependency paths are in the submitted manifest. The exact versions are in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

The local environment prevented Bubblewrap from creating its loopback networking socket. The statements and axioms passed in that run, but the kernel process could not start inside the nested sandbox. For the completed replay the same project exports were given to the bundled Lake Comparator in its local unsandboxed mode. Both exported environments came from this build using the release's leanexport, the configured theorems, permitted axioms, and Lake's built-in and primitive targets. The [machine-readable result](verification/comparator-local.json) records acceptance and the sandbox flag. The dependency, compilation and export fields are marked skipped by Comparator because those operations ran separately.

The recheck used a fresh build of the sources from [the original GitHub commit](https://github.com/stalex444/pdt-atg-seven-digit-rigidity/commit/8c92c29ac5c42e4cbba39beaa8ec42159a2e95ee). Both export fingerprints matched the first run. The extended replay used the same local conditions and the checkers bundled with this Lean release. Palomar resolves its own dependencies and uses its own pinned verifiers. A hosted sandbox run, registry rendering and editorial review remain separate. To reproduce from a fresh checkout use the commands in the README.

## Independent check of the count

To reproduce this check, run `python3 tools/check_inverse.py` with SymPy installed (tested with 1.14.0). The [script](tools/check_inverse.py) reads no Lean files or tables. SymPy is optional and plays no part in the Lean build.

A tie between distinct words forces the base to be a root of a difference of two binary polynomials. Remove any power of the variable and make the leading coefficient positive. The resulting polynomial has degree 1 through 6, constant term 1 or −1 and every coefficient equal to −1, 0 or 1. This gives $2\sum_{j=0}^{5}3^j=728$ possibilities.

Factoring over the rationals and counting real roots above one gave 142 distinct possible bases with ties. Every other base gives the same partition into singletons. For each of the 142 bases, the calculation grouped words by their exact polynomial remainders modulo the minimal polynomial. It then merged classes for each unordered pair of cases, allowing repeats. Of $143\cdot144/2=10{,}296$ cases, only the plastic and quartic pair gave 23 classes. The calculation also reproduced all six attainable counts at most 23. This was a separate arithmetic cross-check. The Lean proof uses the interval method described in the README.

## Export fingerprints

These SHA-256 digests identify the local exports. The large generated exports are excluded from the repository.

```text
47c4dc28c119af356cf644cf8739292ec0658493001ed4b88c69b62720d739e8  Challenge.ndjson
bcb1aa7a9dfd1c82aab825e6ac15d42eef8dc088da3d97fc94593d8f223961f2  Solution.ndjson
```
