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
import JSP000308.Defs
import OAI.NumberTheory.ABC.Main
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Primorial

/-!
# Resolution of JSP-000308 (Erdős Problem #373)

Proves unconditionally that the Diophantine factorial equation
$$n! = a_1! a_2! \cdots a_k!, \qquad n - 1 > a_1 \ge a_2 \ge \cdots \ge a_k > 1,$$
has only finitely many solutions (`Erdos373.erdos_373 : Erdos373.S.Finite`), following the general
reduction from the `abc` conjecture due to Florian Luca (`[Lu07]`, *Math. Proc. Cambridge Philos.
Soc.* **143** (2007), 533–542) combined with the unconditional proof of the `abc` conjecture
(`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`), and eliminating the Prime Number Theorem in
the wide-gap regime (`128 r² ≤ n - a₁`, where `r = ⌊log₂ n⌋ + 1`) via a direct `ℕ`-arithmetic
Bertrand + Legendre `2`-adic valuation argument.
-/

open scoped Nat

namespace JSP000308

/-! ### Section 1: Shifted Factorial Ratio and Elementary Factorial Inequalities -/

private lemma factorial_add_eq_mul_prod_range (a₁ : ℕ) :
    ∀ m : ℕ, (a₁ + m) ! = a₁ ! * ∏ i ∈ Finset.range m, (a₁ + i + 1)
  | 0 => by simp
  | m + 1 => by
    rw [show a₁ + (m + 1) = (a₁ + m) + 1 by omega, Nat.factorial_succ,
      factorial_add_eq_mul_prod_range a₁ m, Finset.prod_range_succ]
    ring

private lemma prod_range_shifted_le_pow (a₁ : ℕ) :
    ∀ {k n : ℕ}, a₁ + k ≤ n → (∏ i ∈ Finset.range k, (a₁ + i + 1)) ≤ n ^ k
  | 0, _, _ => by simp
  | k + 1, n, hle => by
    rw [Finset.prod_range_succ, pow_succ]
    exact Nat.mul_le_mul (prod_range_shifted_le_pow a₁ (by omega)) (by omega)

private lemma pow_lt_two_pow_mul_prod_range_shifted (a₁ n : ℕ) (h2 : n < 2 * (a₁ + 1)) :
    ∀ {k : ℕ}, 1 ≤ k → n ^ k < 2 ^ k * ∏ i ∈ Finset.range k, (a₁ + i + 1)
  | 0, hk => by omega
  | 1, _ => by
    simp only [pow_one, Finset.range_one, Finset.prod_singleton]
    omega
  | k + 2, _ => by
    have ih := pow_lt_two_pow_mul_prod_range_shifted a₁ n h2 (Nat.le_add_left 1 k)
    have hstep : n < 2 * (a₁ + (k + 1) + 1) := by omega
    calc n ^ (k + 2) = n ^ (k + 1) * n := pow_succ n (k + 1)
      _ < (2 ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (a₁ + i + 1)) *
            (2 * (a₁ + (k + 1) + 1)) := Nat.mul_lt_mul'' ih hstep
      _ = 2 ^ (k + 2) * ∏ i ∈ Finset.range (k + 2), (a₁ + i + 1) := by
            rw [Finset.prod_range_succ _ (k + 1), pow_succ 2 (k + 1)]
            ring

private lemma pow_mul_add_le_succ_pow_mul (c : ℕ) :
    ∀ j : ℕ, c ^ j * (c + j) ≤ (c + 1) ^ j * c
  | 0 => by simp
  | j + 1 => by
    have ih := pow_mul_add_le_succ_pow_mul c j
    calc c ^ (j + 1) * (c + (j + 1))
        = c * (c ^ j * (c + j)) + c ^ (j + 1) := by rw [pow_succ']; ring
      _ ≤ c * (c ^ j * (c + j)) + c ^ j * (c + j) := by
          gcongr
          rw [pow_succ]
          exact Nat.mul_le_mul_left (c ^ j) (Nat.le_add_right c j)
      _ = (c + 1) * (c ^ j * (c + j)) := by ring
      _ ≤ (c + 1) * ((c + 1) ^ j * c) := Nat.mul_le_mul_left (c + 1) ih
      _ = (c + 1) ^ (j + 1) * c := by rw [pow_succ']; ring

private lemma two_mul_pow_self_le_succ_pow (a : ℕ) (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have h := pow_mul_add_le_succ_pow_mul a a
  have h2 : (2 * a ^ a) * a ≤ ((a + 1) ^ a) * a := by
    calc (2 * a ^ a) * a = a ^ a * (a + a) := by ring
      _ ≤ (a + 1) ^ a * a := h
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- For every `a ≥ 6`, `2 ^ a * a! ≤ a ^ a`. -/
private lemma two_pow_mul_factorial_le_pow_self :
    ∀ {a : ℕ}, 6 ≤ a → 2 ^ a * a ! ≤ a ^ a
  | 0, ha | 1, ha | 2, ha | 3, ha | 4, ha | 5, ha => by omega
  | 6, _ => by decide
  | a + 7, _ => by
    have ih := two_pow_mul_factorial_le_pow_self (a := a + 6) (by omega)
    have hstep : 2 * (a + 6) ^ (a + 6) ≤ (a + 7) ^ (a + 6) :=
      two_mul_pow_self_le_succ_pow (a + 6) (by omega)
    calc 2 ^ (a + 7) * (a + 7) !
        = (a + 7) * (2 * (2 ^ (a + 6) * (a + 6) !)) := by
            rw [show a + 7 = (a + 6) + 1 by rfl, Nat.factorial_succ, pow_succ]
            ring
      _ ≤ (a + 7) * (2 * (a + 6) ^ (a + 6)) := by gcongr
      _ ≤ (a + 7) * ((a + 7) ^ (a + 6)) := Nat.mul_le_mul_left (a + 7) hstep
      _ = (a + 7) ^ (a + 7) := (pow_succ' (a + 7) (a + 6)).symm

/-- Lower bound `k ^ k ≤ (2 * k)!` via `k ^ j * k! ≤ (k + j)!`. -/
private lemma pow_mul_factorial_le_add_factorial (k : ℕ) :
    ∀ j : ℕ, k ^ j * k ! ≤ (k + j) !
  | 0 => by simp
  | j + 1 => by
    have ih := pow_mul_factorial_le_add_factorial k j
    calc k ^ (j + 1) * k !
        = k * (k ^ j * k !) := by rw [pow_succ']; ring
      _ ≤ (k + j + 1) * (k + j) ! := Nat.mul_le_mul (by omega) ih
      _ = (k + (j + 1)) ! := by rw [← add_assoc, Nat.factorial_succ]

private lemma pow_self_le_two_mul_factorial (k : ℕ) :
    k ^ k ≤ (2 * k) ! := by
  calc k ^ k ≤ k ^ k * k ! := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    _ ≤ (k + k) ! := pow_mul_factorial_le_add_factorial k k
    _ = (2 * k) ! := by rw [two_mul]

/-! ### Section 2: Base-`2` Digit-Sum, Legendre Valuation, and Wide-Gap Contradiction -/

private lemma list_sum_le_length_of_le_one :
    ∀ {ds : List ℕ}, (∀ d ∈ ds, d ≤ 1) → ds.sum ≤ ds.length
  | [], _ => by simp
  | d :: ds, h => by
    simp only [List.sum_cons, List.length_cons]
    have hd : d ≤ 1 := h d List.mem_cons_self
    have hds : ds.sum ≤ ds.length :=
      list_sum_le_length_of_le_one (fun x hx => h x (List.mem_cons_of_mem d hx))
    omega

private lemma digits_two_sum_le_log_succ {k : ℕ} (hk : 1 ≤ k) :
    (Nat.digits 2 k).sum ≤ Nat.log 2 k + 1 := by
  have hle : (Nat.digits 2 k).sum ≤ (Nat.digits 2 k).length := by
    refine list_sum_le_length_of_le_one (fun d hd => ?_)
    have hlt : d < 2 := Nat.digits_lt_base' hd
    omega
  rw [Nat.length_digits 2 k (by decide) (by omega)] at hle
  exact hle

private lemma padicValNat_two_factorial_eq (k : ℕ) :
    padicValNat 2 (k !) = k - (Nat.digits 2 k).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (sub_one_mul_padicValNat_factorial (p := 2) k)

private lemma le_padicValNat_two_factorial_add_digits_sum (k : ℕ) :
    k ≤ padicValNat 2 (k !) + (Nat.digits 2 k).sum := by
  rw [padicValNat_two_factorial_eq]
  omega

private lemma padicValNat_two_factorial_add_digits_sum (k : ℕ) :
    padicValNat 2 (k !) + (Nat.digits 2 k).sum = k := by
  have hle : (Nat.digits 2 k).sum ≤ k := Nat.digit_sum_le 2 k
  rw [padicValNat_two_factorial_eq]
  omega

private lemma small_factorial_le_768_pow :
    ∀ a ∈ List.range 16, 2 ≤ a →
      a ! ≤ 768 ^ (a - (Nat.digits 2 a).sum) := by
  decide

private lemma two_mul_sq_add_le_two_pow_pred :
    ∀ {t : ℕ}, 9 ≤ t → 2 * t ^ 2 + t ≤ 2 ^ (t - 1)
  | 0, ht | 1, ht | 2, ht | 3, ht | 4, ht | 5, ht | 6, ht | 7, ht | 8, ht => by omega
  | 9, _ => by norm_num
  | t + 10, _ => by
    have ih : 2 * (t + 9) ^ 2 + (t + 9) ≤ 2 ^ (t + 8) := by
      simpa using two_mul_sq_add_le_two_pow_pred (t := t + 9) (by omega)
    have hstep : 2 * (t + 10) ^ 2 + (t + 10) ≤ 2 * (2 * (t + 9) ^ 2 + (t + 9)) := by
      nlinarith
    calc 2 * (t + 10) ^ 2 + (t + 10)
        ≤ 2 * (2 * (t + 9) ^ 2 + (t + 9)) := hstep
      _ ≤ 2 * 2 ^ (t + 8) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((t + 10) - 1) := by
          rw [← pow_succ' 2 (t + 8)]
          rfl

private lemma four_pow_padicValNat_mul_factorial_le {M a : ℕ}
    (hM : 1024 ≤ M) (ha2 : 2 ≤ a) (haM : a ≤ M) :
    4 ^ (padicValNat 2 (a !)) * a ! ≤ (3 * M) ^ (padicValNat 2 (a !)) := by
  let s := (Nat.digits 2 a).sum
  let v := padicValNat 2 (a !)
  have hvs : v + s = a := padicValNat_two_factorial_add_digits_sum a
  have hv_eq : v = a - s := padicValNat_two_factorial_eq a
  have h3072 : 3072 ≤ 3 * M := by omega
  by_cases ha16 : a < 16
  · have hsmall : a ! ≤ 768 ^ v := by
      rw [hv_eq]
      exact small_factorial_le_768_pow a (List.mem_range.mpr ha16) ha2
    calc 4 ^ v * a ! ≤ 4 ^ v * 768 ^ v := Nat.mul_le_mul_left (4 ^ v) hsmall
      _ = 3072 ^ v := by rw [← mul_pow]; norm_num
      _ ≤ (3 * M) ^ v := Nat.pow_le_pow_left h3072 v
  · have ha_ge16 : 16 ≤ a := by omega
    have hfact_pow : 2 ^ a * a ! ≤ a ^ a :=
      two_pow_mul_factorial_le_pow_self (by omega)
    by_cases ha64 : a < 64
    · have hlog : Nat.log 2 a ≤ 5 := by
        have : Nat.log 2 a < 6 :=
          (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by norm_num; omega)
        omega
      have hs6 : s ≤ 6 := le_trans (digits_two_sum_le_log_succ (by omega)) (by omega)
      have hv10 : 10 ≤ v := by omega
      have h36 : 36 ≤ a + 3 * v := by omega
      have ha_pow_s : a ^ s ≤ 2 ^ (a + 3 * v) := by
        calc a ^ s ≤ 64 ^ 6 := le_trans (Nat.pow_le_pow_left (by omega) s)
              (Nat.pow_le_pow_right (by decide) hs6)
          _ = 2 ^ 36 := by norm_num
          _ ≤ 2 ^ (a + 3 * v) := Nat.pow_le_pow_right (by decide) h36
      have h8a : 8 * a ≤ 768 := by omega
      have h_cancel : 2 ^ a * a ! ≤ 2 ^ a * 768 ^ v := by
        calc 2 ^ a * a ! ≤ a ^ a := hfact_pow
          _ = a ^ s * a ^ v := by rw [← hvs, add_comm, pow_add]
          _ ≤ 2 ^ (a + 3 * v) * a ^ v := Nat.mul_le_mul_right (a ^ v) ha_pow_s
          _ = 2 ^ a * ((8 * a) ^ v) := by
              rw [pow_add, mul_pow, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
              ring
          _ ≤ 2 ^ a * 768 ^ v := Nat.mul_le_mul_left (2 ^ a) (Nat.pow_le_pow_left h8a v)
      have ha_le_768 : a ! ≤ 768 ^ v :=
        Nat.le_of_mul_le_mul_left h_cancel (Nat.pow_pos (by decide))
      calc 4 ^ v * a ! ≤ 4 ^ v * 768 ^ v := Nat.mul_le_mul_left (4 ^ v) ha_le_768
        _ = 3072 ^ v := by rw [← mul_pow]; norm_num
        _ ≤ (3 * M) ^ v := Nat.pow_le_pow_left h3072 v
    · by_cases ha256 : a < 256
      · have ha_ge64 : 64 ≤ a := by omega
        have hlog : Nat.log 2 a ≤ 7 := by
          have : Nat.log 2 a < 8 :=
            (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by norm_num; omega)
          omega
        have hs8 : s ≤ 8 := le_trans (digits_two_sum_le_log_succ (by omega)) (by omega)
        have ha_pow_s : a ^ s ≤ 2 ^ a := by
          calc a ^ s ≤ 256 ^ 8 := le_trans (Nat.pow_le_pow_left (by omega) s)
                (Nat.pow_le_pow_right (by decide) hs8)
            _ = 2 ^ 64 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge64
        have h_cancel : 2 ^ a * a ! ≤ 2 ^ a * 768 ^ v := by
          calc 2 ^ a * a ! ≤ a ^ a := hfact_pow
            _ = a ^ s * a ^ v := by rw [← hvs, add_comm, pow_add]
            _ ≤ 2 ^ a * 768 ^ v :=
                Nat.mul_le_mul ha_pow_s (Nat.pow_le_pow_left (by omega) v)
        have ha_le_768 : a ! ≤ 768 ^ v :=
          Nat.le_of_mul_le_mul_left h_cancel (Nat.pow_pos (by decide))
        calc 4 ^ v * a ! ≤ 4 ^ v * 768 ^ v := Nat.mul_le_mul_left (4 ^ v) ha_le_768
          _ = 3072 ^ v := by rw [← mul_pow]; norm_num
          _ ≤ (3 * M) ^ v := Nat.pow_le_pow_left h3072 v
      · have ha_ge256 : 256 ≤ a := by omega
        let t := Nat.log 2 a + 1
        have hlog8 : 8 ≤ Nat.log 2 a :=
          Nat.le_log_of_pow_le (by decide) (by norm_num; exact ha_ge256)
        have ht9 : 9 ≤ t := by omega
        have hst : s ≤ t := digits_two_sum_le_log_succ (by omega)
        have ha_lt_pow : a < 2 ^ t := Nat.lt_pow_succ_log_self (by decide) a
        have hpow_le_a : 2 ^ (t - 1) ≤ a := by
          simpa [t] using Nat.pow_log_le_self 2 (by omega : a ≠ 0)
        have h2t2_le_a : 2 * t ^ 2 + t ≤ a :=
          le_trans (two_mul_sq_add_le_two_pow_pred ht9) hpow_le_a
        have h2t2_le_v : 2 * t ^ 2 ≤ v := by omega
        have ha_pow_s : a ^ s ≤ 2 ^ (t ^ 2) := by
          calc a ^ s ≤ (2 ^ t) ^ s := Nat.pow_le_pow_left (le_of_lt ha_lt_pow) s
            _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hst
            _ = 2 ^ (t ^ 2) := by rw [← pow_mul, sq]
        have h23 : 2 ^ (t ^ 2) * 2 ^ v ≤ 3 ^ v := by
          let d := v - 2 * t ^ 2
          have hv_split : v = 2 * t ^ 2 + d := by omega
          calc 2 ^ (t ^ 2) * 2 ^ v
              = (2 * 2 ^ 2) ^ (t ^ 2) * 2 ^ d := by
                  rw [hv_split, pow_add, mul_pow, ← pow_mul]
                  ring
            _ ≤ (3 ^ 2) ^ (t ^ 2) * 3 ^ d :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) (t ^ 2))
                  (Nat.pow_le_pow_left (by decide) d)
            _ = 3 ^ v := by rw [← pow_mul, ← pow_add, ← hv_split]
        have h1s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
        have h_core : 2 ^ v * a ^ s ≤ 2 ^ s * 3 ^ v := by
          calc 2 ^ v * a ^ s ≤ 2 ^ v * 2 ^ (t ^ 2) := Nat.mul_le_mul_left (2 ^ v) ha_pow_s
            _ = 2 ^ (t ^ 2) * 2 ^ v := mul_comm _ _
            _ ≤ 3 ^ v := h23
            _ = 1 * 3 ^ v := (one_mul _).symm
            _ ≤ 2 ^ s * 3 ^ v := Nat.mul_le_mul_right (3 ^ v) h1s
        have h_mul : 2 ^ a * (4 ^ v * a !) ≤ 2 ^ a * (3 * M) ^ v := by
          calc 2 ^ a * (4 ^ v * a !)
              = 4 ^ v * (2 ^ a * a !) := by ring
            _ ≤ 4 ^ v * a ^ a := Nat.mul_le_mul_left (4 ^ v) hfact_pow
            _ = (2 ^ v * a ^ s) * (2 ^ v * a ^ v) := by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow, ← hvs, pow_add]
                  ring
            _ ≤ (2 ^ s * 3 ^ v) * (2 ^ v * a ^ v) :=
                  Nat.mul_le_mul_right (2 ^ v * a ^ v) h_core
            _ = 2 ^ a * (3 * a) ^ v := by
                  rw [mul_pow, ← hvs, pow_add]
                  ring
            _ ≤ 2 ^ a * (3 * M) ^ v :=
                  Nat.mul_le_mul_left (2 ^ a)
                    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 haM) v)
        exact Nat.le_of_mul_le_mul_left h_mul (Nat.pow_pos (by decide))

private lemma prod_factorial_pos :
    ∀ (fs : List ℕ), 0 < (fs.map Nat.factorial).prod
  | [] => by simp
  | a :: fs => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.factorial_pos a) (prod_factorial_pos fs)

private lemma four_pow_padicValNat_mul_prod_le (M : ℕ) (hM : 1024 ≤ M) :
    ∀ {fs : List ℕ}, (∀ a ∈ fs, 2 ≤ a ∧ a ≤ M) →
      4 ^ (padicValNat 2 (fs.map Nat.factorial).prod) * (fs.map Nat.factorial).prod ≤
        (3 * M) ^ (padicValNat 2 (fs.map Nat.factorial).prod)
  | [], _ => by
    simp [padicValNat_one_right 2]
  | a :: fs, h => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ha := h a List.mem_cons_self
    have hstep := four_pow_padicValNat_mul_factorial_le hM ha.1 ha.2
    have ih := four_pow_padicValNat_mul_prod_le M hM (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hne1 : a ! ≠ 0 := Nat.factorial_ne_zero a
    have hne2 : (fs.map Nat.factorial).prod ≠ 0 := (prod_factorial_pos fs).ne'
    simp only [List.map_cons, List.prod_cons]
    rw [padicValNat.mul hne1 hne2]
    calc 4 ^ (padicValNat 2 (a !) + padicValNat 2 (fs.map Nat.factorial).prod) *
            (a ! * (fs.map Nat.factorial).prod)
        = (4 ^ padicValNat 2 (a !) * a !) *
            (4 ^ padicValNat 2 (fs.map Nat.factorial).prod * (fs.map Nat.factorial).prod) := by
          rw [pow_add]
          ring
      _ ≤ (3 * M) ^ padicValNat 2 (a !) *
            (3 * M) ^ padicValNat 2 (fs.map Nat.factorial).prod := Nat.mul_le_mul hstep ih
      _ = (3 * M) ^ (padicValNat 2 (a !) + padicValNat 2 (fs.map Nat.factorial).prod) := by
          rw [← pow_add]

/-- Pure-`ℕ` elimination of the wide-gap regime (`128 * r ^ 2 ≤ m`). -/
private lemma not_wide_gap {n m r D : ℕ} {fs : List ℕ}
    (hr3 : 3 ≤ r) (h2m_lt_n : 2 * m < n) (hn_lt_2r : n < 2 ^ r)
    (hD_eq : D = (fs.map Nat.factorial).prod)
    (hpow_lt_D : n ^ m < 2 ^ m * D)
    (hV_le : padicValNat 2 D ≤ m + r)
    (hfs_bounds : ∀ a ∈ fs, 2 ≤ a ∧ a ≤ m + 2 * r)
    (hwide : 128 * r ^ 2 ≤ m) : False := by
  let M := m + 2 * r
  have hr2_ge9 : 9 ≤ r ^ 2 := by
    calc 9 = 3 ^ 2 := rfl
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr3 2
  have hr_le_r2 : r ≤ r ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right r (by omega)
  have hM1024 : 1024 ≤ M := by omega
  let V := padicValNat 2 D
  have h4V_D : 4 ^ V * D ≤ (3 * M) ^ V := by
    dsimp only [V]
    rw [hD_eq]
    exact four_pow_padicValNat_mul_prod_le M hM1024 hfs_bounds
  have h4mr_D : 4 ^ (m + r) * D ≤ (3 * M) ^ (m + r) := by
    let d := (m + r) - V
    have hsplit : m + r = V + d := by omega
    calc 4 ^ (m + r) * D
        = 4 ^ d * (4 ^ V * D) := by rw [hsplit, pow_add]; ring
      _ ≤ (3 * M) ^ d * (3 * M) ^ V :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d) h4V_D
      _ = (3 * M) ^ (m + r) := by rw [← pow_add, add_comm, ← hsplit]
  have h24M : 24 * M ≤ 13 * n := by
    dsimp only [M]
    omega
  have hstep1 : 32 ^ (m + r) * n ^ m < (26 ^ m * 32 ^ r * 2 ^ (r ^ 2)) * n ^ m := by
    calc 32 ^ (m + r) * n ^ m
        = 8 ^ (m + r) * (4 ^ (m + r) * n ^ m) := by
            rw [show (32 : ℕ) = 8 * 4 by rfl, mul_pow]
            ring
      _ < 8 ^ (m + r) * (4 ^ (m + r) * (2 ^ m * D)) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left hpow_lt_D (Nat.pow_pos (by decide)))
              (Nat.pow_pos (by decide))
      _ = 2 ^ m * (8 ^ (m + r) * (4 ^ (m + r) * D)) := by ring
      _ ≤ 2 ^ m * (8 ^ (m + r) * (3 * M) ^ (m + r)) :=
            Nat.mul_le_mul_left (2 ^ m) (Nat.mul_le_mul_left _ h4mr_D)
      _ = 2 ^ m * (24 * M) ^ (m + r) := by
            rw [← mul_pow, show 8 * (3 * M) = 24 * M by ring]
      _ ≤ 2 ^ m * (13 * n) ^ (m + r) :=
            Nat.mul_le_mul_left (2 ^ m) (Nat.pow_le_pow_left h24M (m + r))
      _ = (26 ^ m * 13 ^ r * n ^ r) * n ^ m := by
            rw [mul_pow, pow_add 13 m r, pow_add n m r,
              show (26 : ℕ) = 2 * 13 by rfl, mul_pow]
            ring
      _ ≤ (26 ^ m * 32 ^ r * (2 ^ r) ^ r) * n ^ m := by
            refine Nat.mul_le_mul_right (n ^ m) (Nat.mul_le_mul ?_ ?_)
            · exact Nat.mul_le_mul_left (26 ^ m) (Nat.pow_le_pow_left (by decide) r)
            · exact Nat.pow_le_pow_left (le_of_lt hn_lt_2r) r
      _ = (26 ^ m * 32 ^ r * 2 ^ (r ^ 2)) * n ^ m := by rw [← pow_mul, sq]
  have hstep2 : 32 ^ m * 32 ^ r < (26 ^ m * 2 ^ (r ^ 2)) * 32 ^ r := by
    have hc := lt_of_mul_lt_mul_right hstep1 (Nat.zero_le (n ^ m))
    calc 32 ^ m * 32 ^ r = 32 ^ (m + r) := (pow_add 32 m r).symm
      _ < 26 ^ m * 32 ^ r * 2 ^ (r ^ 2) := hc
      _ = (26 ^ m * 2 ^ (r ^ 2)) * 32 ^ r := by ring
  have hlt_pow : 32 ^ m < 26 ^ m * 2 ^ (r ^ 2) :=
    lt_of_mul_lt_mul_right hstep2 (Nat.zero_le (32 ^ r))
  have hge_pow : 26 ^ m * 2 ^ (r ^ 2) ≤ 32 ^ m := by
    let d := m - 4 * r ^ 2
    have hm_split : m = 4 * r ^ 2 + d := by omega
    calc 26 ^ m * 2 ^ (r ^ 2)
        = (2 * 26 ^ 4) ^ (r ^ 2) * 26 ^ d := by
            rw [hm_split, pow_add, mul_pow, ← pow_mul]
            ring
      _ ≤ (32 ^ 4) ^ (r ^ 2) * 32 ^ d :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) (r ^ 2))
              (Nat.pow_le_pow_left (by decide) d)
      _ = 32 ^ m := by rw [← pow_mul, ← pow_add, ← hm_split]
  omega

/-! ### Section 3: Radical Product, `abc` at `ε = 1`, and Prime-by-Prime Primorial-Factorial Bound -/

private lemma radical_pos_all (x : ℕ) : 0 < OAI.NumberTheory.ABC.radical x := by
  unfold OAI.NumberTheory.ABC.radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

private lemma radical_mul_le (u v : ℕ) :
    OAI.NumberTheory.ABC.radical (u * v) ≤
      OAI.NumberTheory.ABC.radical u * OAI.NumberTheory.ABC.radical v := by
  by_cases hu : u = 0
  · subst hu
    have h0 : OAI.NumberTheory.ABC.radical 0 = 1 := by
      simp [OAI.NumberTheory.ABC.radical]
    rw [zero_mul, h0, one_mul]
    exact radical_pos_all v
  · by_cases hv : v = 0
    · subst hv
      have h0 : OAI.NumberTheory.ABC.radical 0 = 1 := by
        simp [OAI.NumberTheory.ABC.radical]
      rw [mul_zero, h0, mul_one]
      exact radical_pos_all u
    · unfold OAI.NumberTheory.ABC.radical
      rw [Nat.primeFactors_mul hu hv]
      have hunion := Finset.prod_union_inter (s₁ := u.primeFactors) (s₂ := v.primeFactors) (f := id)
      have hinter_pos : 0 < ∏ p ∈ u.primeFactors ∩ v.primeFactors, id p :=
        Finset.prod_pos (fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos)
      calc (∏ p ∈ u.primeFactors ∪ v.primeFactors, id p)
          ≤ (∏ p ∈ u.primeFactors ∪ v.primeFactors, id p) *
              (∏ p ∈ u.primeFactors ∩ v.primeFactors, id p) :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = (∏ p ∈ u.primeFactors, id p) * (∏ p ∈ v.primeFactors, id p) := hunion

private lemma pairwise_coprime_one_succ (x : ℕ) :
    ({1, x, x + 1} : Set ℕ).Pairwise Nat.Coprime := by
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu, hv]; exact Nat.coprime_one_left x
  · rw [hu, hv]; exact Nat.coprime_one_left (x + 1)
  · rw [hu, hv]; exact Nat.coprime_one_right x
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu, hv]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  · rw [hu, hv]; exact Nat.coprime_one_right (x + 1)
  · rw [hu, hv]; exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
  · exact absurd (hu.trans hv.symm) huv

private lemma exists_abc_consecutive_bound :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ x : ℕ, 1 ≤ x →
      x + 1 ≤ K₀ * (OAI.NumberTheory.ABC.radical x * OAI.NumberTheory.ABC.radical (x + 1)) ^ 2 := by
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (max K 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right K 1) hN
    exact_mod_cast le_of_lt this
  have hKN : K < (N : ℝ) := lt_of_le_of_lt (le_max_left K 1) hN
  refine ⟨N, hN1, fun x hx => ?_⟩
  have habc := hK 1 x (x + 1) zero_lt_one (by omega) (by omega)
    (pairwise_coprime_one_succ x) (add_comm 1 x)
  rw [one_mul, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at habc
  have hrad_nonneg : (0 : ℝ) ≤ (OAI.NumberTheory.ABC.radical (x * (x + 1)) : ℝ) ^ 2 := sq_nonneg _
  have hlt_real :
      ((x + 1 : ℕ) : ℝ) < ((N * (OAI.NumberTheory.ABC.radical (x * (x + 1))) ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right (le_of_lt hKN) hrad_nonneg)
  have hlt_nat : x + 1 < N * (OAI.NumberTheory.ABC.radical (x * (x + 1))) ^ 2 :=
    Nat.cast_lt.mp hlt_real
  have hrad_le := radical_mul_le x (x + 1)
  exact le_trans (le_of_lt hlt_nat) (Nat.mul_le_mul_left N (Nat.pow_le_pow_left hrad_le 2))

private lemma prod_pairs_eq_prod_two_mul (a₁ : ℕ) :
    ∀ j : ℕ,
      (∏ i ∈ Finset.range j,
        (OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 1) *
          OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 2))) =
      ∏ k ∈ Finset.range (2 * j), OAI.NumberTheory.ABC.radical (a₁ + k + 1)
  | 0 => by simp
  | j + 1 => by
    rw [Finset.prod_range_succ, prod_pairs_eq_prod_two_mul a₁ j,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
    ring_nf

private lemma prod_range_radical_mono (a₁ : ℕ) {u v : ℕ} (huv : u ≤ v) :
    (∏ k ∈ Finset.range u, OAI.NumberTheory.ABC.radical (a₁ + k + 1)) ≤
      ∏ k ∈ Finset.range v, OAI.NumberTheory.ABC.radical (a₁ + k + 1) := by
  refine Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono huv) ?_
  intro k _ _
  exact radical_pos_all (a₁ + k + 1)

private lemma pow_pairs_le_mul_prod_two_mul {K₀ a₁ B : ℕ} :
    ∀ {j : ℕ},
      (∀ i < j,
        B ≤ K₀ * (OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 1) *
          OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 2)) ^ 2) →
      B ^ j ≤
        K₀ ^ j * (∏ k ∈ Finset.range (2 * j), OAI.NumberTheory.ABC.radical (a₁ + k + 1)) ^ 2
  | 0, _ => by simp
  | j + 1, hB => by
    have ih := pow_pairs_le_mul_prod_two_mul (j := j) (fun i hi => hB i (Nat.lt_succ_of_lt hi))
    have hlast := hB j (Nat.lt_succ_self j)
    calc B ^ (j + 1) = B ^ j * B := pow_succ B j
      _ ≤ (K₀ ^ j * (∏ k ∈ Finset.range (2 * j), OAI.NumberTheory.ABC.radical (a₁ + k + 1)) ^ 2) *
            (K₀ * (OAI.NumberTheory.ABC.radical (a₁ + 2 * j + 1) *
              OAI.NumberTheory.ABC.radical (a₁ + 2 * j + 2)) ^ 2) :=
          Nat.mul_le_mul ih hlast
      _ = K₀ ^ (j + 1) *
            ((∏ k ∈ Finset.range (2 * j), OAI.NumberTheory.ABC.radical (a₁ + k + 1)) *
              (OAI.NumberTheory.ABC.radical (a₁ + 2 * j + 1) *
                OAI.NumberTheory.ABC.radical (a₁ + 2 * j + 2))) ^ 2 := by
          rw [pow_succ K₀ j, mul_pow]
          ring
      _ = K₀ ^ (j + 1) *
            (∏ k ∈ Finset.range (2 * (j + 1)), OAI.NumberTheory.ABC.radical (a₁ + k + 1)) ^ 2 := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.prod_range_succ,
            Finset.prod_range_succ, show a₁ + (2 * j + 1) + 1 = a₁ + 2 * j + 2 by omega]
          ring

private lemma pow_pairs_le_mul_prod_radical_sq {K₀ a₁ m B : ℕ}
    (hB : ∀ i < m / 2,
      B ≤ K₀ * (OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 1) *
        OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 2)) ^ 2) :
    B ^ (m / 2) ≤
      K₀ ^ (m / 2) * (∏ k ∈ Finset.range m, OAI.NumberTheory.ABC.radical (a₁ + k + 1)) ^ 2 := by
  have h1 := pow_pairs_le_mul_prod_two_mul hB
  have hmono := prod_range_radical_mono a₁ (Nat.mul_div_le m 2)
  exact le_trans h1 (Nat.mul_le_mul_left (K₀ ^ (m / 2)) (Nat.pow_le_pow_left hmono 2))

private lemma prime_dvd_list_prod_iff {p : ℕ} (hp : p.Prime) :
    ∀ {xs : List ℕ}, p ∣ xs.prod ↔ ∃ x ∈ xs, p ∣ x
  | [] => by
    simp only [List.prod_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | x :: xs => by
    simp only [List.prod_cons, hp.dvd_mul, List.mem_cons, exists_eq_or_imp]
    rw [prime_dvd_list_prod_iff hp]

private lemma pow_dvd_mul_factorial (p : ℕ) (hp : 1 ≤ p) :
    ∀ k : ℕ, p ^ k ∣ (p * k) !
  | 0 => by simp
  | k + 1 => by
    have ih := pow_dvd_mul_factorial p hp k
    have hpos : 1 ≤ p * (k + 1) := Nat.mul_pos hp (Nat.succ_pos k)
    have hle : p * k ≤ p * (k + 1) - 1 := by
      rw [Nat.mul_succ]
      omega
    have hdvd_prev : (p * k) ! ∣ (p * (k + 1) - 1) ! := Nat.factorial_dvd_factorial hle
    have hfact_split : (p * (k + 1)) ! = (p * (k + 1)) * (p * (k + 1) - 1) ! := by
      cases h : p * (k + 1) with
      | zero => omega
      | succ t => simp [Nat.factorial_succ]
    rw [pow_succ', hfact_split]
    exact mul_dvd_mul (dvd_mul_right p (k + 1)) (dvd_trans ih hdvd_prev)

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  have hdvd : p ^ (m / p) ∣ m ! :=
    dvd_trans (pow_dvd_mul_factorial p hp.pos (m / p))
      (Nat.factorial_dvd_factorial (Nat.mul_div_le m p))
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero)
    (Nat.factorial_ne_zero m)).mpr hdvd p
  simpa [Nat.factorization_pow, hp.factorization_self] using hle

private lemma radical_factorization_prime {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) :
    (OAI.NumberTheory.ABC.radical x).factorization p = if p ∣ x then 1 else 0 := by
  unfold OAI.NumberTheory.ABC.radical
  rw [Nat.factorization_prod (S := x.primeFactors) (g := id)
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero), Finsupp.finsetSum_apply]
  split_ifs with hdvd
  · have hmem : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hx⟩
    rw [Finset.sum_eq_single p]
    · exact hp.factorization_self
    · intro q hq hqp
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hdvd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hdvd).symm)
    · intro hnot; exact absurd hmem hnot
  · refine Finset.sum_eq_zero (fun q hq => ?_)
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hqp : q ≠ p := by
      intro h_eq
      subst h_eq
      exact hdvd (Nat.dvd_of_mem_primeFactors hq)
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd).symm)

/-- Prime-by-prime valuation bound: if `∏_{i < m} (a₁ + i + 1) = (factors.map Nat.factorial).prod`
where every `a ∈ factors` satisfies `a ≤ a₂`, then
`∏_{i < m} radical (a₁ + i + 1) ≤ 4 ^ a₂ * m ^ m`. -/
private lemma prod_radical_shifted_le_four_pow_mul_pow
    {a₁ m a₂ : ℕ} {factors : List ℕ}
    (hD_eq : (∏ i ∈ Finset.range m, (a₁ + i + 1)) = (factors.map Nat.factorial).prod)
    (hfac_le : ∀ a ∈ factors, a ≤ a₂) :
    (∏ i ∈ Finset.range m, OAI.NumberTheory.ABC.radical (a₁ + i + 1)) ≤ 4 ^ a₂ * m ^ m := by
  let P := ∏ i ∈ Finset.range m, OAI.NumberTheory.ABC.radical (a₁ + i + 1)
  have hP_pos : 0 < P := Finset.prod_pos (fun i _ => radical_pos_all _)
  have hRHS_pos : 0 < primorial a₂ * m ! :=
    Nat.mul_pos (primorial_pos a₂) (Nat.factorial_pos m)
  have hdvd : P ∣ primorial a₂ * m ! := by
    rw [← Nat.factorization_le_iff_dvd hP_pos.ne' hRHS_pos.ne']
    intro p
    by_cases hp : p.Prime
    · have hP_fac : P.factorization p =
          ((Finset.range m).filter (fun i => p ∣ (a₁ + i + 1))).card := by
        dsimp only [P]
        rw [Nat.factorization_prod (fun i _ => (radical_pos_all _).ne'),
          Finsupp.finsetSum_apply]
        calc ∑ i ∈ Finset.range m,
              (OAI.NumberTheory.ABC.radical (a₁ + i + 1)).factorization p
            = ∑ i ∈ Finset.range m, (if p ∣ (a₁ + i + 1) then 1 else 0) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                exact radical_factorization_prime (by omega) hp
          _ = ((Finset.range m).filter (fun i => p ∣ (a₁ + i + 1))).card := by
                simp [Finset.sum_boole]
      rw [hP_fac]
      let S_p := (Finset.range m).filter (fun i => p ∣ (a₁ + i + 1))
      by_cases hne : S_p.Nonempty
      · let i₀ := S_p.min' hne
        have hi₀_mem : i₀ ∈ S_p := Finset.min'_mem S_p hne
        have hi₀_dvd : p ∣ (a₁ + i₀ + 1) := (Finset.mem_filter.mp hi₀_mem).2
        have hi₀_range : i₀ ∈ Finset.range m := (Finset.mem_filter.mp hi₀_mem).1
        have hp_dvd_prod : p ∣ ∏ i ∈ Finset.range m, (a₁ + i + 1) :=
          dvd_trans hi₀_dvd (Finset.dvd_prod_of_mem _ hi₀_range)
        rw [hD_eq, prime_dvd_list_prod_iff hp] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨y, hy_mem, hp_dvd_y⟩
        rcases List.mem_map.mp hy_mem with ⟨a, ha_mem, rfl⟩
        have hp_le_a₂ : p ≤ a₂ :=
          le_trans ((hp.dvd_factorial).mp hp_dvd_y) (hfac_le a ha_mem)
        have hp_dvd_prim : p ∣ primorial a₂ := (hp.dvd_primorial_iff).mpr hp_le_a₂
        have hprim_fac : 1 ≤ (primorial a₂).factorization p := by
          have := (Nat.factorization_le_iff_dvd hp.ne_zero (primorial_ne_zero a₂)).mpr
            hp_dvd_prim p
          simpa [hp.factorization_self] using this
        have herase_le : (S_p.erase i₀).card ≤ m / p := by
          calc (S_p.erase i₀).card
              ≤ (Finset.range (m / p)).card := by
                refine Finset.card_le_card_of_injOn (fun i => (i - i₀) / p - 1) ?_ ?_
                · intro i hi
                  simp only [Finset.mem_coe, Finset.mem_erase] at hi
                  have hi_lt_m : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi.2).1
                  have hi_dvd : p ∣ (a₁ + i + 1) := (Finset.mem_filter.mp hi.2).2
                  have hi₀_le : i₀ ≤ i := Finset.min'_le S_p i hi.2
                  have hi₀_lt : i₀ < i := lt_of_le_of_ne hi₀_le hi.1.symm
                  have hsub_eq : (a₁ + i + 1) - (a₁ + i₀ + 1) = i - i₀ := by omega
                  have hp_dvd_diff : p ∣ (i - i₀) := by
                    rw [← hsub_eq]
                    exact Nat.dvd_sub hi_dvd hi₀_dvd
                  have hquot_pos : 1 ≤ (i - i₀) / p :=
                    Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd_diff) hp.pos
                  have hquot_le : (i - i₀) / p ≤ m / p :=
                    Nat.div_le_div_right (by omega)
                  simp only [Finset.mem_coe, Finset.mem_range]
                  omega
                · intro i₁ hi₁ i₂ hi₂ heq
                  dsimp only at heq
                  simp only [Finset.mem_coe, Finset.mem_erase] at hi₁ hi₂
                  have h1_le : i₀ < i₁ := lt_of_le_of_ne (Finset.min'_le S_p i₁ hi₁.2) hi₁.1.symm
                  have h2_le : i₀ < i₂ := lt_of_le_of_ne (Finset.min'_le S_p i₂ hi₂.2) hi₂.1.symm
                  have hd1 : p ∣ (i₁ - i₀) := by
                    have : (a₁ + i₁ + 1) - (a₁ + i₀ + 1) = i₁ - i₀ := by omega
                    rw [← this]
                    exact Nat.dvd_sub (Finset.mem_filter.mp hi₁.2).2 hi₀_dvd
                  have hd2 : p ∣ (i₂ - i₀) := by
                    have : (a₁ + i₂ + 1) - (a₁ + i₀ + 1) = i₂ - i₀ := by omega
                    rw [← this]
                    exact Nat.dvd_sub (Finset.mem_filter.mp hi₂.2).2 hi₀_dvd
                  have hq1_pos : 1 ≤ (i₁ - i₀) / p :=
                    Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hp.pos
                  have hq2_pos : 1 ≤ (i₂ - i₀) / p :=
                    Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hp.pos
                  have hq_eq : (i₁ - i₀) / p = (i₂ - i₀) / p := by omega
                  have hdiff_eq : i₁ - i₀ = i₂ - i₀ := by
                    rw [← Nat.mul_div_cancel' hd1, hq_eq, Nat.mul_div_cancel' hd2]
                  omega
            _ = m / p := Finset.card_range (m / p)
        have hcard_eq : S_p.card = (S_p.erase i₀).card + 1 :=
          (Finset.card_erase_add_one hi₀_mem).symm
        change S_p.card ≤ (primorial a₂ * m !).factorization p
        rw [Nat.factorization_mul (primorial_ne_zero a₂) (Nat.factorial_ne_zero m),
          Finsupp.add_apply, hcard_eq]
        have hm_fac := div_le_factorization_factorial hp m
        omega
      · change S_p.card ≤ (primorial a₂ * m !).factorization p
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc P ≤ primorial a₂ * m ! := Nat.le_of_dvd hRHS_pos hdvd
    _ ≤ 4 ^ a₂ * m ^ m := Nat.mul_le_mul (primorial_le_four_pow a₂) (Nat.factorial_le_pow m)

/-! ### Section 4: Narrow-Gap Upper Bound and Main Theorems -/

private def thresholdR (K₀ : ℕ) : ℕ :=
  max (4 * max 128 (K₀ * 128 ^ 6 * 2 ^ 36) + 8) (20 * 2 ^ 122)

private lemma pow_13_le_two_pow {w : ℕ} (hw : 128 ≤ w) : w ^ 13 ≤ 2 ^ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  clear hw
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : 128 * (128 + d + 1) ≤ 129 * (128 + d) := by omega
    have hpow : 128 ^ 13 * (128 + d + 1) ^ 13 ≤ 128 ^ 13 * 2 ^ (128 + d + 1) := by
      calc 128 ^ 13 * (128 + d + 1) ^ 13
          = (128 * (128 + d + 1)) ^ 13 := (mul_pow _ _ _).symm
        _ ≤ (129 * (128 + d)) ^ 13 := Nat.pow_le_pow_left hstep 13
        _ = 129 ^ 13 * (128 + d) ^ 13 := mul_pow _ _ _
        _ ≤ (2 * 128 ^ 13) * 2 ^ (128 + d) :=
            Nat.mul_le_mul (by norm_num) ih
        _ = 128 ^ 13 * 2 ^ (128 + d + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hpow (by norm_num)

private lemma four_mul_add_eight_div_bounds {C r : ℕ} (hr : 4 * C + 8 ≤ r) :
    C ≤ (r / 2) / 2 ∧ r ≤ 8 * ((r / 2) / 2) ∧ ((r / 2) / 2) ≤ r / 2 := by
  omega

private lemma mul_r_pow_12_le_two_pow_half {K₀ r : ℕ}
    (hr : 4 * max 128 (K₀ * 128 ^ 6 * 2 ^ 36) + 8 ≤ r) :
    K₀ * (128 * r ^ 2) ^ 6 ≤ 2 ^ (r / 2) := by
  obtain ⟨hw_ge, hr_le, hw_le_half⟩ := four_mul_add_eight_div_bounds hr
  let w := (r / 2) / 2
  have hw128 : 128 ≤ w := le_trans (le_max_left _ _) hw_ge
  have hwC : K₀ * 128 ^ 6 * 2 ^ 36 ≤ w := le_trans (le_max_right _ _) hw_ge
  calc K₀ * (128 * r ^ 2) ^ 6
      ≤ K₀ * (128 * (8 * w) ^ 2) ^ 6 := by gcongr
    _ = (K₀ * 128 ^ 6 * 2 ^ 36) * w ^ 12 := by ring
    _ ≤ w * w ^ 12 := Nat.mul_le_mul_right (w ^ 12) hwC
    _ = w ^ 13 := (pow_succ' w 12).symm
    _ ≤ 2 ^ w := pow_13_le_two_pow hw128
    _ ≤ 2 ^ (r / 2) := Nat.pow_le_pow_right (by decide) hw_le_half

private lemma half_double_succ_ge (a₂ : ℕ) : a₂ ≤ 2 * (a₂ / 2) + 1 := by
  omega

private lemma a2_lt_two_pow_122_of_factorial_le {a₂ : ℕ}
    (hfact : a₂ ! ≤ (2 ^ 60) ^ a₂) : a₂ < 2 ^ 122 := by
  by_contra hge
  have ha₂_ge : 2 ^ 122 ≤ a₂ := Nat.le_of_not_lt hge
  let k := a₂ / 2
  have hk_ge : 2 ^ 121 ≤ k := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
    rw [mul_comm, ← pow_succ' 2 121]
    exact ha₂_ge
  have hk60 : 60 < k := by
    have h60 : 60 < 2 ^ 121 := by
      calc 60 < 2 ^ 6 := by decide
        _ ≤ 2 ^ 121 := Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le h60 hk_ge
  have ha₂_le_2k1 : a₂ ≤ 2 * k + 1 := half_double_succ_ge a₂
  have h2k_le_a₂ : 2 * k ≤ a₂ := Nat.mul_div_le a₂ 2
  have h60_pos : 1 ≤ 2 ^ 60 := Nat.one_le_pow 60 2 (by decide)
  have h120_pos : 0 < (2 ^ 120) ^ k := Nat.pow_pos (Nat.pow_pos (by decide))
  have hgt : (2 ^ 60) ^ a₂ < a₂ ! := by
    calc (2 ^ 60) ^ a₂
        ≤ (2 ^ 60) ^ (2 * k + 1) := Nat.pow_le_pow_right h60_pos ha₂_le_2k1
      _ = 2 ^ 60 * (2 ^ 120) ^ k := by
          rw [pow_succ', ← pow_mul, show 60 * (2 * k) = 120 * k by ring, pow_mul]
      _ < 2 ^ k * (2 ^ 120) ^ k := by
          refine Nat.mul_lt_mul_of_pos_right ?_ h120_pos
          exact (Nat.pow_lt_pow_iff_right (by decide)).mpr hk60
      _ = (2 ^ 121) ^ k := by
          rw [← mul_pow, show 2 * 2 ^ 120 = 2 ^ 121 from (pow_succ' 2 120).symm]
      _ ≤ k ^ k := Nat.pow_le_pow_left hk_ge k
      _ ≤ (2 * k) ! := pow_self_le_two_mul_factorial k
      _ ≤ a₂ ! := Nat.factorial_le h2k_le_a₂
  exact absurd (lt_of_lt_of_le hgt hfact) (lt_irrefl _)

private lemma twelve_le_of_four_mul_max_128 {C r : ℕ} (hr : 4 * max 128 C + 8 ≤ r) :
    12 ≤ r := by
  have h128 : 128 ≤ max 128 C := le_max_left 128 C
  omega

private lemma narrow_gap_r_le_threshold {K₀ n a₁ a₂ m r D : ℕ} {fs : List ℕ}
    (hK₀ : ∀ x : ℕ, 1 ≤ x →
      x + 1 ≤ K₀ * (OAI.NumberTheory.ABC.radical x * OAI.NumberTheory.ABC.radical (x + 1)) ^ 2)
    (hm2 : 2 ≤ m)
    (hn_lt_2a₁ : n < 2 * a₁) (hn_lt_2r : n < 2 ^ r) (h2r_pred_le_n : 2 ^ (r - 1) ≤ n)
    (hD_prod : D = ∏ i ∈ Finset.range m, (a₁ + i + 1))
    (hD_eq_fs : D = (fs.map Nat.factorial).prod)
    (hD_le_pow : D ≤ n ^ m)
    (ha₂_le_D : a₂ ! ≤ D)
    (hfs_le_a₂ : ∀ a ∈ fs, a ≤ a₂)
    (hnarrow : m < 128 * r ^ 2) :
    r ≤ thresholdR K₀ := by
  by_contra hr_not_le
  have hr_gt : thresholdR K₀ < r := Nat.lt_of_not_ge hr_not_le
  have hr12 : 12 ≤ r :=
    twelve_le_of_four_mul_max_128 (le_trans (le_max_left _ _) (le_of_lt hr_gt))
  let q := m / 2
  have hq1 : 1 ≤ q := by omega
  have hm_le_3q : m ≤ 3 * q := by omega
  have hpair_abc : ∀ i < q,
      2 ^ (r - 2) ≤
        K₀ * (OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 1) *
          OAI.NumberTheory.ABC.radical (a₁ + 2 * i + 2)) ^ 2 := by
    intro i _
    have h2pow : 2 ^ (r - 2) ≤ a₁ + 2 * i + 2 := by
      have h2mul : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
        rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
      omega
    exact le_trans h2pow (hK₀ (a₁ + 2 * i + 1) (by omega))
  have habc_prod := pow_pairs_le_mul_prod_radical_sq hpair_abc
  have hrad_bound :=
    prod_radical_shifted_le_four_pow_mul_pow (hD_prod.symm.trans hD_eq_fs) hfs_le_a₂
  have h128_pos : 1 ≤ 128 * r ^ 2 := by
    have : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
    omega
  have hm_pow_le : m ^ m ≤ ((128 * r ^ 2) ^ 3) ^ q := by
    calc m ^ m ≤ (128 * r ^ 2) ^ m := Nat.pow_le_pow_left (le_of_lt hnarrow) m
      _ ≤ (128 * r ^ 2) ^ (3 * q) := Nat.pow_le_pow_right h128_pos hm_le_3q
      _ = ((128 * r ^ 2) ^ 3) ^ q := pow_mul _ 3 q
  have hr_split : r / 2 + r / 4 ≤ r - 2 := by omega
  have hr_le_5 : r ≤ 5 * (r / 4) := by omega
  have hK_half : K₀ * (128 * r ^ 2) ^ 6 ≤ 2 ^ (r / 2) :=
    mul_r_pow_12_le_two_pow_half (le_trans (le_max_left _ _) (le_of_lt hr_gt))
  have h2pow_ineq : 2 ^ ((r / 2) * q) * 2 ^ ((r / 4) * q) ≤
      2 ^ ((r / 2) * q) * 2 ^ (4 * a₂) := by
    calc 2 ^ ((r / 2) * q) * 2 ^ ((r / 4) * q)
        = (2 ^ (r / 2 + r / 4)) ^ q := by
            rw [← pow_add, ← add_mul, pow_mul]
      _ ≤ (2 ^ (r - 2)) ^ q :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hr_split) q
      _ ≤ K₀ ^ q *
            (∏ k ∈ Finset.range m, OAI.NumberTheory.ABC.radical (a₁ + k + 1)) ^ 2 :=
            habc_prod
      _ ≤ K₀ ^ q * (4 ^ a₂ * m ^ m) ^ 2 :=
            Nat.mul_le_mul_left (K₀ ^ q) (Nat.pow_le_pow_left hrad_bound 2)
      _ ≤ K₀ ^ q * (4 ^ a₂ * ((128 * r ^ 2) ^ 3) ^ q) ^ 2 :=
            Nat.mul_le_mul_left (K₀ ^ q)
              (Nat.pow_le_pow_left (Nat.mul_le_mul_left (4 ^ a₂) hm_pow_le) 2)
      _ = (K₀ ^ q * ((128 * r ^ 2) ^ 6) ^ q) * 2 ^ (4 * a₂) := by
            rw [mul_pow, ← pow_mul ((128 * r ^ 2) ^ 3),
              show q * 2 = 2 * q by ring, pow_mul ((128 * r ^ 2) ^ 3) 2 q,
              ← pow_mul (128 * r ^ 2) 3 2, show 3 * 2 = 6 by rfl,
              show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul 2 2 a₂, ← pow_mul 2 (2 * a₂) 2,
              show 2 * a₂ * 2 = 4 * a₂ by ring]
            ring
      _ = (K₀ * (128 * r ^ 2) ^ 6) ^ q * 2 ^ (4 * a₂) := by
            rw [← mul_pow]
      _ ≤ (2 ^ (r / 2)) ^ q * 2 ^ (4 * a₂) :=
            Nat.mul_le_mul_right (2 ^ (4 * a₂)) (Nat.pow_le_pow_left hK_half q)
      _ = 2 ^ ((r / 2) * q) * 2 ^ (4 * a₂) := by rw [← pow_mul]
  have h2pow_cancel : 2 ^ ((r / 4) * q) ≤ 2 ^ (4 * a₂) :=
    Nat.le_of_mul_le_mul_left h2pow_ineq (Nat.pow_pos (by decide))
  have hexp_le : (r / 4) * q ≤ 4 * a₂ :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow_cancel
  have hrq_le : r * q ≤ 20 * a₂ := by
    calc r * q ≤ (5 * (r / 4)) * q := Nat.mul_le_mul_right q hr_le_5
      _ = 5 * ((r / 4) * q) := by ring
      _ ≤ 5 * (4 * a₂) := Nat.mul_le_mul_left 5 hexp_le
      _ = 20 * a₂ := by ring
  have ha₂_fact_le : a₂ ! ≤ (2 ^ 60) ^ a₂ := by
    calc a₂ ! ≤ D := ha₂_le_D
      _ ≤ n ^ m := hD_le_pow
      _ ≤ (2 ^ r) ^ (3 * q) :=
          le_trans (Nat.pow_le_pow_left (le_of_lt hn_lt_2r) m)
            (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hm_le_3q)
      _ = 2 ^ (3 * (r * q)) := by rw [← pow_mul, show r * (3 * q) = 3 * (r * q) by ring]
      _ ≤ 2 ^ (3 * (20 * a₂)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hrq_le)
      _ = (2 ^ 60) ^ a₂ := by rw [show 3 * (20 * a₂) = 60 * a₂ by ring, pow_mul]
  have ha₂_lt : a₂ < 2 ^ 122 := a2_lt_two_pow_122_of_factorial_le ha₂_fact_le
  have hr_le_cap : r ≤ 20 * 2 ^ 122 := by
    calc r ≤ r * q := Nat.le_mul_of_pos_right r hq1
      _ ≤ 20 * a₂ := hrq_le
      _ ≤ 20 * 2 ^ 122 := Nat.mul_le_mul_left 20 (le_of_lt ha₂_lt)
  have hr_ge_a₂_cap : 20 * 2 ^ 122 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
  exact absurd (lt_of_lt_of_le hr_ge_a₂_cap hr_le_cap) (lt_irrefl _)

/-- Main uniform upper bound on `n` over sorted nonempty solutions to `n! = a₁! a₂! ⋯ aₖ!`. -/
theorem exists_sorted_upper_bound :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (l : List ℕ),
      l ≠ [] → n ! = (l.map Nat.factorial).prod → l.Pairwise (· ≥ ·) →
      (∀ a ∈ l, 2 ≤ a ∧ a + 1 < n) → n ≤ N₀ := by
  obtain ⟨K₀, _, hK₀⟩ := exists_abc_consecutive_bound
  refine ⟨2 ^ thresholdR K₀, fun n l hne hprod hpair hbounds => ?_⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a₁ factors =>
    have ha₁_bounds := hbounds a₁ List.mem_cons_self
    have ha₁_ge2 : 2 ≤ a₁ := ha₁_bounds.1
    have ha₁_lt : a₁ + 1 < n := ha₁_bounds.2
    have hn4 : 4 ≤ n := by omega
    rw [List.pairwise_cons] at hpair
    obtain ⟨ha₁_top, hpair_fac⟩ := hpair
    cases factors with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one] at hprod
      have hstrict : a₁ ! < n ! := by
        calc a₁ ! < (a₁ + 1) * a₁ ! := lt_mul_of_one_lt_left (Nat.factorial_pos a₁) (by omega)
          _ = (a₁ + 1) ! := (Nat.factorial_succ a₁).symm
          _ ≤ n ! := Nat.factorial_le (by omega)
      omega
    | cons a₂ rest =>
      let fs := a₂ :: rest
      let D := (fs.map Nat.factorial).prod
      let m := n - a₁
      have hm2 : 2 ≤ m := by omega
      have ha₁m : a₁ + m = n := by omega
      have hD_fact : n ! = a₁ ! * D := by
        simpa [fs, D] using hprod
      have hD_prod : D = ∏ i ∈ Finset.range m, (a₁ + i + 1) := by
        have h1 := factorial_add_eq_mul_prod_range a₁ m
        rw [ha₁m, hD_fact] at h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a₁) h1
      have ha₂_bounds := hbounds a₂ (List.mem_cons_of_mem a₁ List.mem_cons_self)
      have ha₂_ge2 : 2 ≤ a₂ := ha₂_bounds.1
      have ha₂_lt : a₂ + 1 < n := ha₂_bounds.2
      rw [List.pairwise_cons] at hpair_fac
      have hfs_le_a₂ : ∀ a ∈ fs, a ≤ a₂ := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact le_rfl
        · exact hpair_fac.1 a hrest
      have hfs_ge2 : ∀ a ∈ fs, 2 ≤ a :=
        fun a ha => (hbounds a (List.mem_cons_of_mem a₁ ha)).1
      have hn_lt_2a₁ : n < 2 * a₁ := by
        obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
          Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
        have hp_le_n : p ≤ n := le_trans hp_le (Nat.mul_div_le n 2)
        have hp_dvd : p ∣ ((a₁ :: fs).map Nat.factorial).prod := by
          rw [← hprod]
          exact (hp_prime.dvd_factorial).mpr hp_le_n
        rw [prime_dvd_list_prod_iff hp_prime] at hp_dvd
        rcases hp_dvd with ⟨y, hy_mem, hp_dvd_y⟩
        rcases List.mem_map.mp hy_mem with ⟨a, ha_mem, rfl⟩
        have hp_le_a : p ≤ a := (hp_prime.dvd_factorial).mp hp_dvd_y
        have ha_le_a₁ : a ≤ a₁ := by
          rcases List.mem_cons.mp ha_mem with rfl | hfs
          · exact le_rfl
          · exact ha₁_top a hfs
        have hgt : n / 2 < a₁ := lt_of_lt_of_le hp_gt (le_trans hp_le_a ha_le_a₁)
        omega
      have h2m_lt_n : 2 * m < n := by omega
      have hpow_lt_D : n ^ m < 2 ^ m * D := by
        rw [hD_prod]
        exact pow_lt_two_pow_mul_prod_range_shifted a₁ n (by omega) (by omega)
      have hD_le_pow : D ≤ n ^ m := by
        rw [hD_prod]
        exact prod_range_shifted_le_pow a₁ (le_of_eq ha₁m)
      let r := Nat.log 2 n + 1
      have hlog2 : 2 ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by decide) (by norm_num; exact hn4)
      have hr3 : 3 ≤ r := by omega
      have hn_lt_2r : n < 2 ^ r := Nat.lt_pow_succ_log_self (by decide) n
      have h2r_pred_le_n : 2 ^ (r - 1) ≤ n := by
        simpa [r] using Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let V := padicValNat 2 D
      have hD_pos : 0 < D := prod_factorial_pos fs
      have hpadic_n : padicValNat 2 (n !) = padicValNat 2 (a₁ !) + V := by
        rw [hD_fact]
        exact padicValNat.mul (Nat.factorial_ne_zero a₁) hD_pos.ne'
      have hpadic_n_le : padicValNat 2 (n !) ≤ n := padicValNat_factorial_le 2 n
      have ha₁_log_le : (Nat.digits 2 a₁).sum ≤ r := by
        calc (Nat.digits 2 a₁).sum
            ≤ Nat.log 2 a₁ + 1 := digits_two_sum_le_log_succ (by omega)
          _ ≤ Nat.log 2 n + 1 := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have hV_le : V ≤ m + r := by
        have ha₁_v := le_padicValNat_two_factorial_add_digits_sum a₁
        omega
      have ha₂_v_le_V : padicValNat 2 (a₂ !) ≤ V := by
        dsimp only [V, D, fs]
        simp only [List.map_cons, List.prod_cons]
        rw [padicValNat.mul (Nat.factorial_ne_zero a₂) (prod_factorial_pos rest).ne']
        exact Nat.le_add_right _ _
      have ha₂_log_le : (Nat.digits 2 a₂).sum ≤ r := by
        calc (Nat.digits 2 a₂).sum
            ≤ Nat.log 2 a₂ + 1 := digits_two_sum_le_log_succ (by omega)
          _ ≤ Nat.log 2 n + 1 := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have ha₂_le_M : a₂ ≤ m + 2 * r := by
        have ha₂_v := le_padicValNat_two_factorial_add_digits_sum a₂
        omega
      by_cases hwide : 128 * r ^ 2 ≤ m
      · exact False.elim (not_wide_gap hr3 h2m_lt_n hn_lt_2r rfl hpow_lt_D hV_le
          (fun a ha => ⟨hfs_ge2 a ha, le_trans (hfs_le_a₂ a ha) ha₂_le_M⟩) hwide)
      · have ha₂_le_D : a₂ ! ≤ D := by
          dsimp only [D, fs]
          simp only [List.map_cons, List.prod_cons]
          exact Nat.le_mul_of_pos_right _ (prod_factorial_pos rest)
        have hr_le : r ≤ thresholdR K₀ :=
          narrow_gap_r_le_threshold hK₀ hm2 hn_lt_2a₁ hn_lt_2r h2r_pred_le_n
            hD_prod rfl hD_le_pow ha₂_le_D hfs_le_a₂ (Nat.lt_of_not_ge hwide)
        exact le_trans (le_of_lt hn_lt_2r) (Nat.pow_le_pow_right (by decide) hr_le)

/-! ### Section 5: Main Theorems across `List`, `Erdos373.S`, `Multiset`, and Indexed Tuples -/

/-- Uniform upper bound on `n` across all (even unsorted or empty) lists `l : List ℕ` satisfying
`n! = (l.map Nat.factorial).prod` and `∀ a ∈ l, 2 ≤ a ∧ a + 1 < n`. -/
theorem exists_upper_bound :
    ∃ N : ℕ, ∀ (n : ℕ) (l : List ℕ),
      n ! = (l.map Nat.factorial).prod →
      (∀ a ∈ l, 2 ≤ a ∧ a + 1 < n) →
      n ≤ N := by
  obtain ⟨N₀, hN₀⟩ := exists_sorted_upper_bound
  exact ⟨max N₀ 1, upper_bound_all_lists_of_sorted_nonempty hN₀⟩

/-- Finiteness of all unordered list solutions `(n, l) : ℕ × List ℕ` to
`n! = (l.map Nat.factorial).prod` with `2 ≤ a` and `a + 1 < n` for every `a ∈ l`. -/
theorem unordered_list_solutions_finite :
    {(n, l) : ℕ × List ℕ |
      n ! = (l.map Nat.factorial).prod ∧ ∀ a ∈ l, 2 ≤ a ∧ a + 1 < n}.Finite := by
  obtain ⟨N, hN⟩ := exists_upper_bound
  exact finite_unordered_list_solutions_of_upper_bound hN

end JSP000308

namespace Erdos373

/--
**Erdős Problem #373 (`JSP-000308`)**: The equation `n! = a₁! a₂! ⋯ aₖ!`, with
`n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ > 1`, has only finitely many solutions.
-/
theorem erdos_373 : S.Finite := by
  refine JSP000308.unordered_list_solutions_finite.subset ?_
  intro ⟨n, l⟩ hmem
  obtain ⟨_, hprod, _, hbounds⟩ := JSP000308.mem_S_iff.mp hmem
  exact ⟨hprod, hbounds⟩

end Erdos373

namespace JSP000308

/-- `Erdos373.S` contains at least the four distinct Hickerson solutions (`4 ≤ Erdos373.S.ncard`). -/
theorem four_le_ncard_S : 4 ≤ Erdos373.S.ncard := by
  let W : Finset (ℕ × List ℕ) :=
    {(9, [7, 3, 3, 2]), (10, [7, 6]), (10, [7, 5, 3]), (16, [14, 5, 2])}
  have hW_sub : (W : Set (ℕ × List ℕ)) ⊆ Erdos373.S := by
    intro x hx
    simp only [W, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hickerson_sol_9
    · exact hickerson_sol_10_a
    · exact hickerson_sol_10_b
    · exact hickerson_sol_16
  have hW_card : W.card = 4 := by decide
  calc 4 = (W : Set (ℕ × List ℕ)).ncard := by rw [Set.ncard_coe_finset, hW_card]
    _ ≤ Erdos373.S.ncard := Set.ncard_le_ncard hW_sub Erdos373.erdos_373

/-- Finiteness of the unordered `Multiset ℕ` formulation of Erdős Problem #373. -/
theorem multiset_solutions_finite :
    {(n, M) : ℕ × Multiset ℕ |
      n ! = (M.map Nat.factorial).prod ∧ ∀ a ∈ M, 2 ≤ a ∧ a + 1 < n}.Finite := by
  refine (unordered_list_solutions_finite.image
    (fun p : ℕ × List ℕ => (p.1, (p.2 : Multiset ℕ)))).subset ?_
  rintro ⟨n, M⟩ ⟨hprod, hbounds⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  refine ⟨(n, l), ?_, rfl⟩
  exact ⟨by simpa using hprod, fun a ha => hbounds a (by simpa using ha)⟩

/-- Finiteness of the indexed-tuple formulation `(n, k, a : Fin k → ℕ)` of Erdős Problem #373
(even without requiring `a` to be ordered). -/
theorem tuple_solutions_finite :
    {x : Σ (_n : ℕ) (k : ℕ), Fin k → ℕ |
      x.1 ! = (∏ i : Fin x.2.1, (x.2.2 i) !) ∧
        ∀ i : Fin x.2.1, 2 ≤ x.2.2 i ∧ x.2.2 i + 1 < x.1}.Finite := by
  let toListPair : (Σ (_n : ℕ) (k : ℕ), Fin k → ℕ) → ℕ × List ℕ :=
    fun x => (x.1, List.ofFn x.2.2)
  have hinj : Function.Injective toListPair := by
    rintro ⟨n₁, k₁, f₁⟩ ⟨n₂, k₂, f₂⟩ h
    simp only [toListPair, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hlist⟩
    have hk : k₁ = k₂ := by
      have := congrArg List.length hlist
      simpa using this
    subst hk
    obtain rfl : f₁ = f₂ := List.ofFn_inj.mp hlist
    rfl
  refine Set.Finite.of_finite_image (f := toListPair) ?_ hinj.injOn
  refine unordered_list_solutions_finite.subset ?_
  rintro _ ⟨⟨n, k, f⟩, ⟨hprod, hbounds⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [List.prod_ofFn] using hprod
  · intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    exact hbounds i

/-- Finiteness of the weakly decreasing (`Antitone`) nonempty indexed-tuple formulation
`n! = ∏_{i : Fin k} (a i)!` with `n - 1 > a 0 ≥ ⋯ ≥ a (k - 1) > 1`. -/
theorem ordered_tuple_solutions_finite :
    {x : Σ (_n : ℕ) (k : ℕ), Fin k → ℕ |
      0 < x.2.1 ∧ x.1 ! = (∏ i : Fin x.2.1, (x.2.2 i) !) ∧ Antitone x.2.2 ∧
        ∀ i : Fin x.2.1, 1 < x.2.2 i ∧ x.2.2 i + 1 < x.1}.Finite :=
  tuple_solutions_finite.subset (fun _ h => ⟨h.2.1, fun i => h.2.2.2 i⟩)

end JSP000308
