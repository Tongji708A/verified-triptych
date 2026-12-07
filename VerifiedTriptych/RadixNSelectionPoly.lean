import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! Radix-`n` (`n ≥ 2`) Kronecker selection polynomials (Triptych, ePrint 2020/018). -/

namespace VerifiedTriptych.RadixNSelectionPoly

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Indicator of one radix digit: `(1 : R)` on the active digit, else `0`. -/
def digitIndicator {n : ℕ} (digit target : Fin n) : R :=
  if digit = target then (1 : R) else 0

/-- Two-digit Kronecker selection polynomial `p f0 f1 i j = f0 i * f1 j`. -/
def p {n : ℕ} (hn : 2 ≤ n) (f0 f1 : Fin n → R) (i j : Fin n) : R :=
  if h : 2 ≤ n then f0 i * f1 j else absurd hn h

theorem p_eq {n : ℕ} (hn : 2 ≤ n) (f0 f1 : Fin n → R) (i j : Fin n) :
    p hn f0 f1 i j = f0 i * f1 j := by
  unfold p
  rw [dif_pos hn]

lemma mul_sum_aux {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add, ih]

lemma sum_mul_aux {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, ih]

theorem indicator_sum_one {n : ℕ} (target : Fin n) :
    ∑ i : Fin n, digitIndicator i target = (1 : R) := by
  classical
  rw [Finset.sum_eq_single_of_mem (s := univ) target (Finset.mem_univ target)
    (fun b _ hb => ?hzero)]
  · simp [digitIndicator]
  case hzero =>
    simp [digitIndicator, hb]

theorem two_digit_sum_factor {n : ℕ} (f0 f1 : Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, f0 i * f1 j =
      (∑ i : Fin n, f0 i) * (∑ j : Fin n, f1 j) := by
  simp_rw [← mul_sum_aux, ← sum_mul_aux]

theorem three_digit_sum_factor {n : ℕ} (f0 f1 f2 : Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f0 i * f1 j * f2 k =
      (∑ i : Fin n, f0 i) * (∑ j : Fin n, f1 j) * (∑ k : Fin n, f2 k) := by
  calc
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f0 i * f1 j * f2 k
        = ∑ i : Fin n, ∑ j : Fin n, (f0 i * f1 j) * ∑ k : Fin n, f2 k := by
          simp_rw [← mul_sum_aux]
    _ = ∑ i : Fin n, (∑ j : Fin n, f0 i * f1 j) * ∑ k : Fin n, f2 k := by
          simp_rw [← sum_mul_aux]
    _ = ∑ i : Fin n, (f0 i * ∑ j : Fin n, f1 j) * ∑ k : Fin n, f2 k := by
          simp_rw [← mul_sum_aux]
    _ = (∑ i : Fin n, f0 i * ∑ j : Fin n, f1 j) * ∑ k : Fin n, f2 k := by
          simp_rw [← sum_mul_aux]
    _ = ((∑ i : Fin n, f0 i) * ∑ j : Fin n, f1 j) * ∑ k : Fin n, f2 k := by
          simp_rw [← sum_mul_aux]

/-- Each digit vector sums to `x`, so the two-digit Kronecker sum is `x ^ 2`. -/
theorem radix_n_two_digit_sum_x_sq {n : ℕ} (hn : 2 ≤ n) (x : R)
    (f0 f1 : Fin n → R)
    (h0 : ∑ i : Fin n, f0 i = x) (h1 : ∑ j : Fin n, f1 j = x) :
    ∑ i : Fin n, ∑ j : Fin n, (f0 i * f1 j) = x ^ 2 := by
  simp_rw [← p_eq hn, p_eq hn, two_digit_sum_factor, h0, h1, pow_two]

/-- Each digit vector sums to `x`, so the three-digit product sum is `x ^ 3`. -/
theorem radix_n_three_digit_sum_x_cube {n : ℕ} (x : R)
    (f0 f1 f2 : Fin n → R)
    (h0 : ∑ i : Fin n, f0 i = x) (h1 : ∑ j : Fin n, f1 j = x)
    (h2 : ∑ k : Fin n, f2 k = x) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (f0 i * f1 j * f2 k) = x ^ 3 := by
  rw [three_digit_sum_factor, h0, h1, h2]
  ring

/-- Setting the leading entry to `x - ∑ rest` restores a row sum of `x`. -/
theorem derived_zero_entry_enforces_row_sum {n : ℕ} (x : R) (rest : Fin n → R) :
    (x - ∑ i : Fin n, rest i) + ∑ i : Fin n, rest i = x :=
  sub_add_cancel x (∑ i : Fin n, rest i)

/-- Distinct digits are orthogonal under the Kronecker indicator product. -/
theorem kronecker_orthogonal_product_zero {n : ℕ} (d1 d2 target : Fin n)
    (hd : d1 ≠ d2) :
    (if d1 = target then (1 : R) else 0) * (if d2 = target then (1 : R) else 0) = 0 := by
  split_ifs with h1 h2
  · exact absurd (h1.trans h2.symm) hd
  · simp
  · simp
  · simp

theorem indicator_kronecker_orthogonal {n : ℕ} (d1 d2 target : Fin n)
    (hd : d1 ≠ d2) :
    digitIndicator d1 target * digitIndicator d2 target = (0 : R) := by
  unfold digitIndicator
  exact kronecker_orthogonal_product_zero d1 d2 target hd

/-- Indicator rows sum to `1`, so their two-digit Kronecker sum is `1`. -/
theorem indicator_kronecker_sum_one {n : ℕ} (hn : 2 ≤ n) (d0 d1 : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n,
        p hn (fun i => digitIndicator i d0) (fun j => digitIndicator j d1) i j = (1 : R) := by
  simp_rw [p_eq]
  rw [radix_n_two_digit_sum_x_sq hn (1 : R)
      (fun i => digitIndicator i d0) (fun j => digitIndicator j d1)
      (indicator_sum_one d0) (indicator_sum_one d1), one_pow]

end VerifiedTriptych.RadixNSelectionPoly
