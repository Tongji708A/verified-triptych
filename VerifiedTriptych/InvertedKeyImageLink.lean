import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Triptych coupled `(PK, J)` polynomial checks (ePrint 2020/018).

At the active ring index `ℓ`, the key and the linking tag obey
`PK ℓ = sk * G` and `U = sk * J` (equivalently `J` is the inverted key image of `U`).
Selector weights split as `p k = δ_{k,ℓ} x^m + low k`. The same scalar response
`z_sk = x^m * sk + r_blind` cancels the degree-`m` term in both verification equations.
-/

namespace VerifiedTriptych.InvertedKeyImageLink

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Blinded key response: one scalar for both the key equation and the tag equation. -/
def zSk (x_pow sk r_blind : R) : R :=
  x_pow * sk + r_blind

/-- Kronecker weight of the active index at degree `m`, plus a lower-degree remainder. -/
def selector {N : ℕ} (ℓ : Fin N) (x_pow : R) (low : Fin N → R) (k : Fin N) : R :=
  (if k = ℓ then x_pow else 0) + low k

lemma sum_mul_const {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i * a) = (∑ i ∈ s, f i) * a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, ih]

lemma sum_ite_active {N : ℕ} (ℓ : Fin N) (x_pow : R) (body : R → R)
    (h0 : body 0 = 0) (hℓ : body x_pow = x_pow) :
    ∑ k : Fin N, body (if k = ℓ then x_pow else 0) = x_pow := by
  classical
  rw [Finset.sum_eq_single_of_mem (s := univ) ℓ (Finset.mem_univ ℓ)
    (fun b _ hb => ?hzero)]
  · simpa using hℓ
  case hzero =>
    simpa [hb] using h0

/-- Only the active key commitment survives the degree-`m` selector. -/
theorem triptych_pk_commitment_cancel {N : ℕ} (ℓ : Fin N) (x_pow : R) (PK : Fin N → R) :
    ∑ k : Fin N, ((if k = ℓ then x_pow else 0) * PK k) = x_pow * PK ℓ := by
  classical
  rw [Finset.sum_eq_single_of_mem (s := univ) ℓ (Finset.mem_univ ℓ)
    (fun b _ hb => ?hzero)]
  · simp
  case hzero =>
    simp [hb]

/-- The degree-`m` coefficient of every selector row is the active indicator. -/
theorem selector_leading_sum {N : ℕ} (ℓ : Fin N) (x_pow : R) :
    ∑ k : Fin N, (if k = ℓ then x_pow else 0) = x_pow := by
  simpa using sum_ite_active ℓ x_pow id rfl rfl

theorem selector_sum_split {N : ℕ} (ℓ : Fin N) (x_pow : R) (low : Fin N → R) :
    ∑ k : Fin N, selector ℓ x_pow low k =
      x_pow + ∑ k : Fin N, low k := by
  simp only [selector, Finset.sum_add_distrib, selector_leading_sum]

/-- A wrong candidate leaves a tag residual; the real `sk` kills every summand. -/
theorem active_tag_residual_vanishes {N : ℕ} (ℓ : Fin N) (x_pow sk U J : R)
    (hU : U = sk * J) :
    ∑ k : Fin N, (if k = ℓ then x_pow else 0) * (U - sk * J) = 0 := by
  rw [hU, sub_self]
  simp

/-- Key equation and inverted tag share one scalar `x^m * sk`. -/
theorem triptych_inverted_tag_coupling (x_pow sk G J U PKℓ : R)
    (hpk : PKℓ = sk * G) (hU : U = sk * J) :
    (x_pow * PKℓ) * J = (x_pow * U) * G ∧
      (x_pow * sk) * G - x_pow * PKℓ = 0 ∧
        (x_pow * sk) * J - x_pow * U = 0 := by
  refine ⟨?cross, ?keyCancel, ?tagCancel⟩
  · rw [hpk, hU]; ring
  · rw [hpk]; ring
  · rw [hU]; ring

/-- `z_sk = x^m * sk + r_blind` reduces both equations to the same blinding term. -/
theorem shared_response_dual_equation_verify
    (x_pow sk r_blind G J U PKℓ : R)
    (hpk : PKℓ = sk * G) (hU : U = sk * J) :
    let z_sk := zSk x_pow sk r_blind
    z_sk * G - x_pow * PKℓ = r_blind * G ∧
      z_sk * J - x_pow * U = r_blind * J := by
  unfold zSk
  change (x_pow * sk + r_blind) * G - x_pow * PKℓ = r_blind * G ∧
    (x_pow * sk + r_blind) * J - x_pow * U = r_blind * J
  refine ⟨?keyEq, ?tagEq⟩
  · rw [hpk]; ring
  · rw [hU]; ring

/-- `U` does not depend on the ring index, so it factors out of `∑ p_k · U`. -/
theorem sum_p_times_J_splits_constant {N : ℕ} (p : Fin N → R) (U : R) :
    (∑ k : Fin N, p k * U) = (∑ k : Fin N, p k) * U :=
  sum_mul_const univ p U

/-- With lower terms summing to zero, that factored product is exactly `x^m · U`. -/
theorem sum_selector_times_U {N : ℕ} (ℓ : Fin N) (x_pow U : R) (low : Fin N → R)
    (hlow : ∑ k : Fin N, low k = 0) :
    (∑ k : Fin N, selector ℓ x_pow low k) * U = x_pow * U := by
  rw [selector_sum_split, hlow, add_zero]

end VerifiedTriptych.InvertedKeyImageLink
