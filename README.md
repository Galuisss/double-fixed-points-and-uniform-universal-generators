# Double Fixed Points and Uniform Universal Generators

[![Lean CI](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/actions/workflows/lean.yml)

Lean 4 formalization of *Double Fixed Points and Uniform Universal Generators* by Xuyang Peng.

For δ = λu f. f (u f), can one have δY =β Y =β Yδ? The theorem `Statman.statman` rules this out for every finite untyped λ-term, including terms with free variables. The same head computations distinguish arbitrary words of fixed-point generators. A second construction generates every closed term in a fixed context. [Orbit.lean](Orbit.lean) combines the results by prescribing exactly which members of a fixed-point orbit are emitted.

## Build

The project uses Lean 4.36.0 and its standard library. With [elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) displays the statements and axiom dependencies of the main results.

## Theorems

| Entry point | Result |
| --- | --- |
| [Statman](Statman.lean) | `separation` and `distinctPowers` separate positive right and left iterates of δ at every closed weak fpc. `distinctIterates` separates all right iterates at a fixed point of left application. |
| [EHKP](EHKP.lean) | `conjecture66` distinguishes finite lists of Böhm and Scott operations, including the empty list, at any fpc. `free_words` gives the arbitrary-arity path theorem. |
| [Preserve](EHKP/Preserve.lean), [Suffix](EHKP/Suffix.lean), [Descent](EHKP/Descent.lean) | `Word.preserves` and `Word.preserves_weak` establish preservation. For weak seeds, `suffix_compare` forces suffix comparability and `word_separation` excludes insertion before a common suffix. |
| [Fibres](EHKP/Fibres.lean), [Orbit](Orbit.lean) | `Orbit.common_predecessors` gives the exact equality criterion for the seeds Z(P) after two operation lists. Every nonempty list erases the parameter. |
| [Uniform](Uniform.lean) | `oneRedexGenerator` gives a closed term M with one β-redex. Every β-reduct returns to M. For each closed N, M reduces to (λz.M)N, which contracts back to M. `tlca10_beta` and `tlca10_betaEta` use the same generator. |
| [Exact](Uniform/Exact.lean), [Representation](Uniform/Representation.lean) | `exactReducts` characterizes the arguments emitted from any reduct. `representEnumerable` realizes every β-saturated set of closed terms enumerated by a closed λ-program, including the empty set. |
| [WeakCL](WeakCL.lean) | `noSK` and `noSKI` rule out uniform generation under weak combinatory reduction. `noMultiGenerator` allows repeated occurrences of the hole. |
| [Trace](Orbit/Trace.lean), [Orbit](Orbit.lean) | For any sequence of operation lists produced by a closed λ-program, `trace_generator` gives a recurrent uniform generator. Every emitted argument is an fpc. The emitted arguments on the orbit of B are exactly those indexed by the sequence. `Trace.output_classes` identifies all output classes as the disjoint union of the seed classes and the selected orbit classes. |

[Basic](Statman/Basic.lean) defines finite de Bruijn terms. [Consequences](Statman/Consequences.lean) defines ordinary one-step β-reduction at every position and its equivalence closure `Conv`. It identifies conversion with having a common parallel reduct. [Scott](EHKP/Scott.lean) translates literal operation lists to words. [Words](Orbit/Words.lean) interprets codes for those lists inside the λ-calculus.

## Kernel checks

To replay all imports from fresh Lean environments, run each root separately.

```sh
lake env leanchecker --fresh Orbit
lake env leanchecker --fresh WeakCL
```

To check all safe project declarations and their transitive dependencies with the Lean kernel and Nanoda, run in Bash

```bash
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
lake env leanexport Orbit WeakCL -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
