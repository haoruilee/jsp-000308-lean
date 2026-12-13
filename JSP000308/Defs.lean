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
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Definitions, Structural Equivalences, and Explicit Witnesses for JSP-000308 (Erdős Problem #373)

Defines the exact solution set `Erdos373.S` for Erdős Problem #373
(`n! = a₁! a₂! ⋯ aₖ!` with `n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ > 1`), proves its exact structural
characterization free of truncated subtraction or `headI` conventions, verifies Hickerson's four
known nontrivial solutions `(9, [7, 3, 3, 2])`, `(10, [7, 6])`, `(10, [7, 5, 3])`, and
`(16, [14, 5, 2])`, and reduces finiteness of ordered/unordered list, multiset, and indexed-tuple
solution sets to a uniform upper bound on `n` over sorted nontrivial lists.
-/

open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

end Erdos373

namespace JSP000308

/-- Hickerson's nontrivial solution `9! = 7! 3! 3! 2!`. -/
theorem hickerson_sol_9 : (9, [7, 3, 3, 2]) ∈ Erdos373.S := by
  decide

/-- Surányi–Hickerson nontrivial solution `10! = 7! 6!`. -/
theorem hickerson_sol_10_a : (10, [7, 6]) ∈ Erdos373.S := by
  decide

/-- Hickerson's nontrivial solution `10! = 7! 5! 3!`. -/
theorem hickerson_sol_10_b : (10, [7, 5, 3]) ∈ Erdos373.S := by
  decide

/-- Hickerson's conjectured maximal nontrivial solution `16! = 14! 5! 2!`. -/
theorem hickerson_sol_16 : (16, [14, 5, 2]) ∈ Erdos373.S := by
  decide

/-- Exact characterization of `Erdos373.S` avoiding `List.headI` and truncated subtraction `n - 1`:
a pair `(n, l)` lies in `Erdos373.S` if and only if `l` is nonempty, `n! = ∏_{a ∈ l} a!`, `l` is
weakly decreasing, and every entry `a ∈ l` satisfies `2 ≤ a` and `a + 1 < n`. -/
theorem mem_S_iff {n : ℕ} {l : List ℕ} :
    (n, l) ∈ Erdos373.S ↔
      l ≠ [] ∧ n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·) ∧
        ∀ a ∈ l, 2 ≤ a ∧ a + 1 < n := by
  constructor
  · rintro ⟨hprod, hpair, hhead, hgt1⟩
    cases l with
    | nil =>
      simp only [List.headI_nil] at hhead
      have hn2 : 2 ≤ n := by omega
      have hge2 : 2 ≤ n ! := by
        calc 2 = 2 ! := rfl
          _ ≤ n ! := Nat.factorial_le hn2
      simp only [List.map_nil, List.prod_nil] at hprod
      omega
    | cons a₁ tail =>
      simp only [List.headI_cons] at hhead
      rw [List.pairwise_cons] at hpair
      have ha₁ : 1 < a₁ := hgt1 a₁ List.mem_cons_self
      refine ⟨List.cons_ne_nil a₁ tail, hprod, List.pairwise_cons.mpr hpair, ?_⟩
      intro a ha
      have ha1 : 1 < a := hgt1 a ha
      rcases List.mem_cons.mp ha with rfl | htail
      · exact ⟨by omega, by omega⟩
      · have hle : a ≤ a₁ := hpair.1 a htail
        exact ⟨by omega, by omega⟩
  · rintro ⟨hne, hprod, hpair, hbounds⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons a₁ tail =>
      have ha₁ := hbounds a₁ List.mem_cons_self
      refine ⟨hprod, hpair, ?_, fun a ha => (hbounds a ha).1⟩
      simp only [List.headI_cons]
      omega

/-- Every `a ≥ 2` has `2 ≤ a!`, so `2 ^ l.length ≤ (l.map Nat.factorial).prod`. -/
lemma two_pow_length_le_prod_map_factorial :
    ∀ {l : List ℕ}, (∀ a ∈ l, 2 ≤ a) → 2 ^ l.length ≤ (l.map Nat.factorial).prod
  | [], _ => by simp
  | a :: tail, h => by
    have ha : 2 ≤ a := h a List.mem_cons_self
    have hfact : 2 ≤ a ! := by
      calc 2 = 2 ! := rfl
        _ ≤ a ! := Nat.factorial_le ha
    have htail : 2 ^ tail.length ≤ (tail.map Nat.factorial).prod :=
      two_pow_length_le_prod_map_factorial (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul hfact htail

/-- Explicit `Finset` of all lists over `ℕ` of length at most `L` with entries at most `N`. -/
def finsetListsBounded : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | L + 1, N =>
      {[]} ∪ ((Finset.range (N + 1) ×ˢ finsetListsBounded L N).image (fun p => p.1 :: p.2))

lemma mem_finsetListsBounded {L N : ℕ} {l : List ℕ}
    (hlen : l.length ≤ L) (hentries : ∀ a ∈ l, a ≤ N) :
    l ∈ finsetListsBounded L N := by
  induction L generalizing l with
  | zero =>
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [finsetListsBounded]
  | succ L ih =>
    cases l with
    | nil => simp [finsetListsBounded]
    | cons a tail =>
      simp only [finsetListsBounded, Finset.mem_union, Finset.mem_singleton, List.cons_ne_nil,
        false_or, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      refine ⟨(a, tail), ⟨Nat.lt_succ_of_le (hentries a List.mem_cons_self), ?_⟩, rfl⟩
      exact ih (by simpa using hlen) (fun x hx => hentries x (List.mem_cons_of_mem a hx))

/-- Sorting any list in descending order reduces an unordered factorial-product solution to a
weakly decreasing one with the exact same `n` and bounds on entries. -/
theorem upper_bound_all_lists_of_sorted_nonempty {N₀ : ℕ}
    (hsorted : ∀ (n : ℕ) (l : List ℕ),
      l ≠ [] → n ! = (l.map Nat.factorial).prod → l.Pairwise (· ≥ ·) →
      (∀ a ∈ l, 2 ≤ a ∧ a + 1 < n) → n ≤ N₀)
    (n : ℕ) (l : List ℕ)
    (hprod : n ! = (l.map Nat.factorial).prod)
    (hbounds : ∀ a ∈ l, 2 ≤ a ∧ a + 1 < n) :
    n ≤ max N₀ 1 := by
  cases l with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hprod
    have hn1 : n ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n := by omega
      have hge2 : 2 ≤ n ! := Nat.factorial_le h2
      omega
    exact le_trans hn1 (le_max_right N₀ 1)
  | cons a₀ tail =>
    let l' := (a₀ :: tail).mergeSort (fun x y => decide (y ≤ x))
    have hperm : l'.Perm (a₀ :: tail) := List.mergeSort_perm (a₀ :: tail) _
    have hne' : l' ≠ [] := by
      intro hnil
      have hlen := hperm.length_eq
      rw [hnil] at hlen
      simp at hlen
    have hprod' : n ! = (l'.map Nat.factorial).prod := by
      rw [hprod]
      exact ((hperm.map Nat.factorial).prod_eq).symm
    have hpair_bool : l'.Pairwise (fun x y => decide (y ≤ x) = true) := by
      refine List.pairwise_mergeSort ?_ ?_ (a₀ :: tail)
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total b a
    have hpair' : l'.Pairwise (· ≥ ·) :=
      hpair_bool.imp (fun h => of_decide_eq_true h)
    have hbounds' : ∀ a ∈ l', 2 ≤ a ∧ a + 1 < n :=
      fun a ha => hbounds a (hperm.subset ha)
    exact le_trans (hsorted n l' hne' hprod' hpair' hbounds') (le_max_left N₀ 1)

/-- Any uniform upper bound `n ≤ N` on unordered list solutions implies finiteness of the set of all
unordered list solutions `(n, l)`. -/
theorem finite_unordered_list_solutions_of_upper_bound {N : ℕ}
    (hub : ∀ (n : ℕ) (l : List ℕ),
      n ! = (l.map Nat.factorial).prod → (∀ a ∈ l, 2 ≤ a ∧ a + 1 < n) → n ≤ N) :
    {(n, l) : ℕ × List ℕ |
      n ! = (l.map Nat.factorial).prod ∧ ∀ a ∈ l, 2 ≤ a ∧ a + 1 < n}.Finite := by
  let B : Finset (ℕ × List ℕ) := Finset.range (N + 1) ×ˢ finsetListsBounded (N !) N
  refine B.finite_toSet.subset ?_
  rintro ⟨n, l⟩ ⟨hprod, hbounds⟩
  have hn : n ≤ N := hub n l hprod hbounds
  have hpow : 2 ^ l.length ≤ n ! := by
    rw [hprod]
    exact two_pow_length_le_prod_map_factorial (fun a ha => (hbounds a ha).1)
  have hlen_lt : l.length < 2 ^ l.length := Nat.lt_two_pow_self
  have hlen : l.length ≤ N ! := le_trans (le_of_lt (lt_of_lt_of_le hlen_lt hpow)) (Nat.factorial_le hn)
  have hentries : ∀ a ∈ l, a ≤ N := fun a ha => by
    have := (hbounds a ha).2
    omega
  simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le hn, mem_finsetListsBounded hlen hentries⟩

end JSP000308
