# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000308**
([Erdős Problem #373](https://www.erdosproblems.com/373): finiteness of nontrivial solutions to the
factorial equation $n! = a_1! a_2! \cdots a_k!$ with $n - 1 > a_1 \ge a_2 \ge \cdots \ge a_k > 1$).

## Upstream Lean Libraries & Modules

1. **`openai/math` (`OAI`)** — vendored dependency cone for `OAI.NumberTheory.ABC.Main` (507 `OAI`
   modules under `OAI/`)
   - URL: https://github.com/openai/math
   - Commit: `0a7d702ba75db81ba09de7600adeefcd637588c1`
   - License: Apache License 2.0 (Copyright OpenAI; statement file `OAI/NumberTheory/ABC/Main.lean`
     adapted from `google-deepmind/formal-conjectures`, Copyright 2025 The Formal Conjectures
     Authors, Apache License 2.0)
   - Used for the unconditional Lean 4 proof of the $abc$ conjecture
     (`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` and `OAI.NumberTheory.ABC.radical`).

2. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`)
   - License: Apache License 2.0
   - Used for Bertrand's postulate (`Mathlib.NumberTheory.Bertrand`), Legendre's $p$-adic factorial
     valuation formula (`Mathlib.NumberTheory.Padics.PadicVal.Basic`), primorial upper bounds
     (`Mathlib.NumberTheory.Primorial`), prime factorizations, and finite-set combinatorics.

3. **`google-deepmind/formal-conjectures`** (statement specification alignment)
   - URL: https://github.com/google-deepmind/formal-conjectures
   - Commit: `07633450d6b53c2899c797c7a0c20e2d5666beee`
   - File: `FormalConjectures/ErdosProblems/373.lean`
   - License: Apache License 2.0 (Copyright 2025 The Formal Conjectures Authors)
   - `Erdos373.S` and `Erdos373.erdos_373` in `JSP000308/Defs.lean` and `JSP000308/Main.lean` match
     the `FormalConjectures` problem statement character-for-character.

## Mathematical Sources Credited

- **Paul Erdős**, *Problems and results on number theoretic properties of consecutive integers and
  related questions*, Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ.
  Manitoba, Winnipeg, Man., 1975), Congressus Numerantium, No. XVI, Utilitas Math., Winnipeg,
  1976, pp. 25–44 (`[Er76d]`), recorded as Problem #373 at
  [erdosproblems.com/373](https://www.erdosproblems.com/373).
- **Florian Luca**, *On factorials which are products of factorials*, Mathematical Proceedings of
  the Cambridge Philosophical Society, Vol. 143, No. 3 (2007), pp. 533–542 (`[Lu07]`,
  https://doi.org/10.1017/S0305004107000308), proving finiteness of nontrivial solutions to
  $n! = a_1! a_2! \cdots a_k!$ conditionally on the $abc$ conjecture.
- **OpenAI**, *The abc conjecture* (December 11, 2026;
  https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), providing the
  unconditional proof and Lean 4 formalization of the $abc$ conjecture.
- **Peilin Liu**, *Factorial divisors and the largest prime factor of a falling factorial*
  (Version 1, December 13, 2026;
  https://github.com/peilinliu66-dev/number-theory-notes/blob/e606f2e0a755b21dbf2f68b0765b06435d4648f3/JSP-000308.md).
