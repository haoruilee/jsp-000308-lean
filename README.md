# JSP-000308 (Erdős Problem #373) — Lean 4 Formalization

Complete, `sorry`-free, standard-axioms-only Lean 4 (`v4.34.1`) formalization resolving
**JSP-000308** ([Erdős Problem #373](https://www.erdosproblems.com/373)):

> Show that the equation
> $$n! = a_1! a_2! \cdots a_k!,$$
> with $n - 1 > a_1 \ge a_2 \ge \cdots \ge a_k > 1$, has only finitely many solutions.

The answer is **yes**: Florian Luca (`[Lu07]`, *Math. Proc. Cambridge Philos. Soc.* **143** (2007),
533–542) proved that the $abc$ conjecture implies finiteness of nontrivial solutions to
$n! = a_1! a_2! \cdots a_k!$, and OpenAI (*The abc conjecture*, December 11, 2026;
`OAI.NumberTheory.ABC.Main` in `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`) established
the $abc$ conjecture unconditionally in Lean 4. This repository formalizes the complete
unconditional deduction of Erdős Problem #373 in Lean 4, replacing the asymptotic Prime Number
Theorem estimate in the wide-gap regime with a direct elementary $\mathbb{N}$-arithmetic argument
via Bertrand's postulate and Legendre's $2$-adic factorial valuation identity.

## Main Theorems

All target theorems are proved in `JSP000308/Defs.lean` and `JSP000308/Main.lean` and verified
against zero-custom-definition ambient signatures in `verification/SemanticBridge.lean`:

1. **`Erdos373.erdos_373`** (exact `google-deepmind/formal-conjectures` statement from
   `FormalConjectures/ErdosProblems/373.lean`):
   ```lean
   abbrev S : Set (ℕ × List ℕ) :=
     {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
       ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

   theorem erdos_373 : S.Finite
   ```
2. **`JSP000308.ordered_tuple_solutions_finite`** and **`JSP000308.tuple_solutions_finite`**:
   finiteness of the indexed-tuple formulations `(n, k, a : Fin k → ℕ)` with
   `n! = ∏ i : Fin k, (a i)!`, both with `Antitone a` (`n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ > 1`) and without
   any ordering hypothesis on `a`.
3. **`JSP000308.unordered_list_solutions_finite`** and **`JSP000308.multiset_solutions_finite`**:
   finiteness of unordered `List ℕ` and `Multiset ℕ` factorial-product solutions.
4. **`JSP000308.exists_sorted_upper_bound`** and **`JSP000308.exists_upper_bound`**:
   uniform upper bound `∃ N : ℕ, ∀ n l, n! = (l.map Nat.factorial).prod → (∀ a ∈ l, 2 ≤ a ∧ a + 1 < n) → n ≤ N`.
5. **`JSP000308.four_le_ncard_S`** (`hickerson_sol_9`, `hickerson_sol_10_a`, `hickerson_sol_10_b`,
   `hickerson_sol_16`):
   explicit kernel verification of the four known nontrivial solutions
   $9! = 7!\,3!\,3!\,2!$, $10! = 7!\,6!$, $10! = 7!\,5!\,3!$, and $16! = 14!\,5!\,2!$, proving
   `4 ≤ Erdos373.S.ncard`.

All theorems depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, and zero `native_decide` /
`Lean.ofReduceBool` trust extensions.

## Architecture

| Module | Contents |
| --- | --- |
| `OAI/` | Unmodified 507-module transitive dependency cone of `OAI.NumberTheory.ABC.Main` from `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` (`Apache-2.0`), providing `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` and `OAI.NumberTheory.ABC.radical`. |
| `JSP000308/Defs.lean` | Definition of `Erdos373.S`, kernel verification of Hickerson's four explicit solutions, exact equivalence `mem_S_iff` eliminating `List.headI` and truncated subtraction, descending-sort reduction `upper_bound_all_lists_of_sorted_nonempty`, and bounded-length list finiteness `finite_unordered_list_solutions_of_upper_bound`. |
| `JSP000308/Main.lean` | Elementary factorial bounds `2^a a! ≤ a^a` (`a ≥ 6`) and `k^k ≤ (2k)!`; Bertrand postulate reduction (`n < 2 a₁`, `2m < n`, `n^m < 2^m D`); Legendre base-$2$ valuation bounds (`V ≤ m + r`, `a₂ ≤ m + 2r`); pure-$\mathbb{N}$ wide-gap contradiction (`128 r² ≤ m`); $abc$ ($\varepsilon = 1$) adjacent-pair radical product bound and prime-by-prime primorial-factorial divisibility bound in the narrow-gap regime (`2 ≤ m < 128 r²`); and `Erdos373.erdos_373` together with `Multiset` and `Fin k → ℕ` corollaries. |
| `verification/SemanticBridge.lean` | Independent pure-`Mathlib` semantic bridge verifying inline `List ℕ`, ordered `Fin k → ℕ` tuple, `Multiset ℕ`, uniform `∃ N₀` upper bound, and non-vacuity statements with `#guard_msgs in #print axioms` checks. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.34.1` from `lean-toolchain`).
- Pinned `mathlib` revision `d13f23b723b8a846827a245b89c10fc7d3f11612` in `lakefile.toml` and `lake-manifest.json`.

### Build
```bash
lake exe cache get
lake build
```
To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Zero-Trust Kernel & Axiom Verification
```bash
lake env lean --trust=0 JSP000308/Defs.lean
lake env lean --trust=0 JSP000308/Main.lean
lake env lean --trust=0 JSP000308.lean
lake env lean --trust=0 verification/SemanticBridge.lean
lake env lean --stdin <<'EOF'
import JSP000308
#check @Erdos373.erdos_373
#check @JSP000308.ordered_tuple_solutions_finite
#check @JSP000308.multiset_solutions_finite
#check @JSP000308.exists_upper_bound
#check @JSP000308.four_le_ncard_S
#print axioms Erdos373.erdos_373
#print axioms JSP000308.ordered_tuple_solutions_finite
#print axioms JSP000308.multiset_solutions_finite
#print axioms JSP000308.exists_upper_bound
#print axioms JSP000308.four_le_ncard_S
EOF
```

## License & Attribution
- **Mathematical problem**: Paul Erdős, *Problems and results on number theoretic properties of consecutive integers and related questions*, Congressus Numerantium XVI (1976), 25–44 (`[Er76d]`; [erdosproblems.com/373](https://www.erdosproblems.com/373)).
- **Mathematical solvers**: Florian Luca, *On factorials which are products of factorials*, Math. Proc. Cambridge Philos. Soc. 143 (2007), 533–542 (`[Lu07]`, conditional reduction from the $abc$ conjecture); OpenAI, *The abc conjecture* (December 11, 2026; unconditional proof and Lean 4 formalization of the $abc$ conjecture in `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`); Peilin Liu, *Factorial divisors and the largest prime factor of a falling factorial* (Version 1, December 13, 2026, `e606f2e0a755b21dbf2f68b0765b06435d4648f3`).
- **Lean 4 formalization of JSP-000308**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party notices and upstream attributions are recorded in `THIRD_PARTY.md`.
