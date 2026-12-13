/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import JSP000308

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000308 (Erdős Problem #373)

Verifies without modifying any proof file that the main results of `JSP000308` imply textbook
**pure-`Mathlib` statements** whose theorem signatures refer to **zero** `JSP000308`, `Erdos373`,
or `OAI` definitions:

1. **`ambient_erdos_373_formal_conjectures`**: exact inline `google-deepmind/formal-conjectures`
   statement (`FormalConjectures/ErdosProblems/373.lean`) proving finiteness of
   `{(n, l) : ℕ × List ℕ | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·) ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a}`.
2. **`ambient_erdos_373_ordered_tuple`**: textbook indexed-tuple statement proving finiteness of
   all `(n, k, a : Fin k → ℕ)` with `0 < k`, `n! = ∏ i : Fin k, (a i)!`, `Antitone a`,
   `∀ i, 1 < a i`, and `∀ i, a i < n - 1` (`n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ > 1`).
3. **`ambient_erdos_373_multiset`**: unordered `Multiset ℕ` formulation proving finiteness of
   `{(n, M) : ℕ × Multiset ℕ | M ≠ 0 ∧ n ! = (M.map Nat.factorial).prod ∧ ∀ a ∈ M, 1 < a ∧ a < n - 1}`.
4. **`ambient_erdos_373_uniform_bound`**: completely unfolded uniform bound `∃ N₀ : ℕ, ...` (with
   zero `Set.Finite`, zero `List.headI`, and zero truncated subtraction) bounding `n ≤ N₀` across
   every solution `n! = ∏ i : Fin k, (a i)!` with `1 < a i` and `a i + 1 < n`.
5. **`ambient_erdos_373_four_explicit_solutions`**: non-vacuity check proving that the inline
   solution set has cardinality at least `4` (`9! = 7! 3! 3! 2!`, `10! = 7! 6!`, `10! = 7! 5! 3!`,
   `16! = 14! 5! 2!`).
-/

open scoped Nat

namespace JSP000308Audit

/-- **Pure-Mathlib Inline `FormalConjectures` Formulation of Erdős Problem #373 (`JSP-000308`)**
(using zero `JSP000308`, `Erdos373`, or `OAI` definitions in its signature). -/
theorem ambient_erdos_373_formal_conjectures :
    {(n, l) : ℕ × List ℕ |
      n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·) ∧
        l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a}.Finite :=
  Erdos373.erdos_373

/-- **Pure-Mathlib Textbook Ordered-Tuple Formulation of Erdős Problem #373 (`JSP-000308`)**:
there are only finitely many triples `(n, k, a)` with `k ≥ 1`, `n! = a₁! a₂! ⋯ aₖ!`,
`n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ > 1`. -/
theorem ambient_erdos_373_ordered_tuple :
    {x : Σ (_n : ℕ) (k : ℕ), Fin k → ℕ |
      0 < x.2.1 ∧
      x.1 ! = (∏ i : Fin x.2.1, (x.2.2 i) !) ∧
      Antitone x.2.2 ∧
      (∀ i : Fin x.2.1, 1 < x.2.2 i) ∧
      (∀ i : Fin x.2.1, x.2.2 i < x.1 - 1)}.Finite := by
  refine JSP000308.ordered_tuple_solutions_finite.subset ?_
  rintro ⟨n, k, a⟩ ⟨hk, hprod, hanti, hgt1, hlt⟩
  refine ⟨hk, hprod, hanti, fun i => ⟨hgt1 i, ?_⟩⟩
  have h1 := hgt1 i
  have h2 := hlt i
  omega

/-- **Pure-Mathlib Unordered `Multiset` Formulation of Erdős Problem #373 (`JSP-000308`)**. -/
theorem ambient_erdos_373_multiset :
    {(n, M) : ℕ × Multiset ℕ |
      M ≠ 0 ∧ n ! = (M.map Nat.factorial).prod ∧
        ∀ a ∈ M, 1 < a ∧ a < n - 1}.Finite := by
  refine JSP000308.multiset_solutions_finite.subset ?_
  rintro ⟨n, M⟩ ⟨_, hprod, hbounds⟩
  refine ⟨hprod, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hbounds a ha
  exact ⟨by omega, by omega⟩

/-- **Completely Unfolded `∃ N₀` Pure-Mathlib Formulation** (zero `Set.Finite`, zero `List.headI`,
zero truncated subtraction, zero ordering hypothesis). -/
theorem ambient_erdos_373_uniform_bound :
    ∃ N₀ : ℕ, ∀ (n k : ℕ) (a : Fin k → ℕ),
      0 < k →
      n ! = (∏ i : Fin k, (a i) !) →
      (∀ i : Fin k, 1 < a i ∧ a i + 1 < n) →
      n ≤ N₀ := by
  obtain ⟨N₀, hN₀⟩ := JSP000308.exists_upper_bound
  refine ⟨N₀, fun n k a _ hprod hbounds => ?_⟩
  refine hN₀ n (List.ofFn a) ?_ ?_
  · simpa [List.prod_ofFn] using hprod
  · intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := hbounds i
    exact ⟨by omega, h2⟩

/-- **Non-vacuity witness**: the inline solution set contains at least `4` distinct solutions. -/
theorem ambient_erdos_373_four_explicit_solutions :
    4 ≤ {(n, l) : ℕ × List ℕ |
      n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·) ∧
        l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a}.ncard :=
  JSP000308.four_le_ncard_S

/-- info: 'JSP000308Audit.ambient_erdos_373_formal_conjectures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_373_formal_conjectures

/-- info: 'JSP000308Audit.ambient_erdos_373_ordered_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_373_ordered_tuple

/-- info: 'JSP000308Audit.ambient_erdos_373_multiset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_373_multiset

/-- info: 'JSP000308Audit.ambient_erdos_373_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_373_uniform_bound

/-- info: 'JSP000308Audit.ambient_erdos_373_four_explicit_solutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_373_four_explicit_solutions

end JSP000308Audit
