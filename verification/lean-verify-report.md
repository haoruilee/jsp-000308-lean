# Pre-Submission `lean-verify` Report — JSP-000308 (Erdős Problem #373)

## Verdict

**Verification passed.**

At proof commit **`82e2a97f8b4fd4302eb5e83f24fac67dcaea2860`** (`https://github.com/haoruilee/jsp-000308-lean`, branch `main`), the Lean 4 (`v4.34.1`) formalization completely and unconditionally resolves **JSP-000308** ([Erdős Problem #373](https://www.erdosproblems.com/373)):
1. **Exact `google-deepmind/formal-conjectures` statement (`[Er76d]`)**: `Erdos373.erdos_373 : Erdos373.S.Finite` — the set `Erdos373.S` of all nontrivial solutions `(n, l) : ℕ × List ℕ` to `n! = (l.map Nat.factorial).prod` with `l.Pairwise (· ≥ ·)`, `l.headI < (n - 1 : ℕ)`, and `∀ a ∈ l, 1 < a` ($n - 1 > a_1 \ge a_2 \ge \cdots \ge a_k > 1$) is finite.
2. **Equivalent ordered/unordered tuple, multiset, and uniform upper-bound theorems**: `JSP000308.ordered_tuple_solutions_finite`, `JSP000308.tuple_solutions_finite`, `JSP000308.unordered_list_solutions_finite`, `JSP000308.multiset_solutions_finite`, `JSP000308.exists_sorted_upper_bound`, `JSP000308.exists_upper_bound`, and `JSP000308.mem_S_iff`.
3. **Explicit kernel-verified non-vacuity witnesses**: `JSP000308.four_le_ncard_S` (`hickerson_sol_9`, `hickerson_sol_10_a`, `hickerson_sol_10_b`, `hickerson_sol_16`), verifying Hickerson's four known nontrivial solutions $9! = 7!\,3!\,3!\,2!$, $10! = 7!\,6!$, $10! = 7!\,5!\,3!$, and $16! = 14!\,5!\,2!$.

All modules build cleanly without modification (`lake exe cache get && lake build`, 4,583 jobs, 0 errors, 0 warnings), pass `--trust=0 -DwarningAsError=true` kernel checking across `JSP000308/Defs.lean`, `JSP000308/Main.lean`, `JSP000308.lean`, and `verification/SemanticBridge.lean`, pass all Mathlib linters (`lake exe runLinter --no-build JSP000308.Defs JSP000308.Main JSP000308`), pass the `skills/lean-verify/scripts/audit.py` target-scoped audit from `TheJustinSunPrize/awards` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`), pass the standalone pure-`Mathlib` semantic bridge `verification/SemanticBridge.lean`, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `82e2a97f8b4fd4302eb5e83f24fac67dcaea2860` add only `verification/lean-verify-report.md`; every proof file `JSP000308.lean`, `JSP000308/*.lean`, `OAI/**/*.lean`, `verification/SemanticBridge.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remains bit-for-bit identical to proof commit `82e2a97f8b4fd4302eb5e83f24fac67dcaea2860`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000308` asks: *"Under the stated restrictions, are there only finitely many factorials equal to products of smaller factorials?"* ([Erdős Problem #373](https://www.erdosproblems.com/373): finiteness of solutions to $n! = a_1! a_2! \cdots a_k!$ with $n - 1 > a_1 \ge a_2 \ge \cdots \ge a_k > 1$, `[Er76d]`).
   - `Erdos373.S` and `Erdos373.erdos_373` match `FormalConjectures/ErdosProblems/373.lean` (`07633450d6b53c2899c797c7a0c20e2d5666beee`) character-for-character, and `verification/SemanticBridge.lean` (`lake env lean --trust=0 verification/SemanticBridge.lean`, exit code 0, included directly in proof commit `82e2a97f8b4fd4302eb5e83f24fac67dcaea2860`) machine-checks five pure-`Mathlib` statements (`ambient_erdos_373_formal_conjectures`, `ambient_erdos_373_ordered_tuple`, `ambient_erdos_373_multiset`, `ambient_erdos_373_uniform_bound`, `ambient_erdos_373_four_explicit_solutions`) whose theorem signatures reference zero `JSP000308`, `Erdos373`, or `OAI` definitions.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `82e2a97f8b4fd4302eb5e83f24fac67dcaea2860`.
   - `lake exe cache get && lake build` succeeded across all 4,583 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on `JSP000308/Defs.lean`, `JSP000308/Main.lean`, `JSP000308.lean`, and `verification/SemanticBridge.lean`.
   - `lake exe runLinter --no-build JSP000308.Defs JSP000308.Main JSP000308` passed across all authored modules.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`) verified all nine exported target declarations (`Erdos373.erdos_373`, `JSP000308.ordered_tuple_solutions_finite`, `JSP000308.tuple_solutions_finite`, `JSP000308.unordered_list_solutions_finite`, `JSP000308.multiset_solutions_finite`, `JSP000308.exists_sorted_upper_bound`, `JSP000308.exists_upper_bound`, `JSP000308.four_le_ncard_S`, `JSP000308.mem_S_iff`) with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully solve the original problem?** **Yes.**
   - Finiteness of all nontrivial factorial-product solutions (allowing arbitrary factor counts $k$ and repeated indices $a_i = a_{i+1}$) is proved unconditionally from standard Lean 4 axioms by combining `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`) in the narrow-gap regime with an elementary $\mathbb{N}$-arithmetic Bertrand + Legendre $2$-adic valuation contradiction in the wide-gap regime.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000308` (`problems/catalog-0301-0400.md`), `[Er76d]`, `[Lu07]`, `FormalConjectures/ErdosProblems/373.lean`, and `erdosproblems.com/373`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.34.1`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on every authored module and on `verification/SemanticBridge.lean`.
- **Cache provenance**: Upstream `.olean` caches for `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) were hydrated from official `lake exe cache get` artifacts, while all 507 vendored `OAI.*` modules (`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, verified 507/507 SHA-256 identical) and all `JSP000308.*` modules were compiled from clean source.

## Target & File Hashes (Commit `82e2a97f8b4fd4302eb5e83f24fac67dcaea2860`)

- `lean-toolchain` (`leanprover/lean4:v4.34.1`): `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b`
- `lakefile.toml`: `a84355dc638f97160a56df9172cd17f005e4c530d88a863ee051e1b64673f0b8`
- `lake-manifest.json`: `1a4098ed529eeee594fb7b4253ba6721d7ce3eccab4391389e62533a55eed4b6`
- `JSP000308/Defs.lean`: `582a030fb8ba3f8fd70388addf2c036de08ffd09f106b518bb0e3ab155dd0f17`
- `JSP000308/Main.lean`: `320121dd0399d265aa71f22fdbcdc7a0abdcb286a4d43e368284f2988ad29102`
- `JSP000308.lean`: `657b6f728dab5ce03d5521eb605f1ec9481e825b243e3e98661cc169c694867c`
- `verification/SemanticBridge.lean`: `6fe387f3c5160823a1f43bcb80ab1a1a79163bd207a9ac01209d594fab320f18`
- `OAI/NumberTheory/ABC/Main.lean`: `0a3ea6207427faa73d7a11b4b4a56e72d818c62336975290b7a1f26b3c25926b`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos373.erdos_373` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.ordered_tuple_solutions_finite` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.tuple_solutions_finite` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.unordered_list_solutions_finite` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.multiset_solutions_finite` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.exists_sorted_upper_bound` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.exists_upper_bound` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.four_le_ncard_S` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000308.mem_S_iff` | `standard_axioms_only` | `propext`, `Quot.sound` |
