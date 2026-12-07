import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Triptych special soundness (ePrint 2020/018). If `U = 0` and `pk = sk = 0`,
tags `1` and `2` both satisfy `sk * J = U`, so linkability needs `U ≠ 0` and
`pk ≠ 0`. Newton forms of degree `≤ 2` and `≤ 3` vanish only at the zero
coefficient when challenge gaps are units. `ℤ × ℤ` blocks extraction.
-/

namespace VerifiedTriptych.TriptychSoundnessExtractor

variable {R : Type*} [CommRing R]

lemma eq_zero_of_mul_unit {a a_inv x : R} (hunit : a * a_inv = 1) (hx : x * a = 0) :
    x = 0 := by
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (a * a_inv) := by rw [hunit]
    _ = (x * a) * a_inv := (mul_assoc x a a_inv).symm
    _ = 0 * a_inv := by rw [hx]
    _ = 0 := zero_mul a_inv

lemma mul_units {a ai b bi : R} (ha : a * ai = 1) (hb : b * bi = 1) :
    (a * b) * (bi * ai) = 1 := by
  calc
    (a * b) * (bi * ai) = a * (b * (bi * ai)) := mul_assoc a b (bi * ai)
    _ = a * ((b * bi) * ai) := by rw [← mul_assoc b bi ai]
    _ = a * (1 * ai) := by rw [hb]
    _ = a * ai := by rw [one_mul]
    _ = 1 := ha

lemma mul_three_units {a ai b bi c ci : R}
    (ha : a * ai = 1) (hb : b * bi = 1) (hc : c * ci = 1) :
    (a * b * c) * (ci * bi * ai) = 1 := by
  have hab : (a * b) * (bi * ai) = 1 := mul_units ha hb
  calc
    (a * b * c) * (ci * bi * ai) = ((a * b) * c) * (ci * (bi * ai)) := by
      rw [mul_assoc ci bi ai]
    _ = (a * b) * (c * (ci * (bi * ai))) := mul_assoc (a * b) c (ci * (bi * ai))
    _ = (a * b) * ((c * ci) * (bi * ai)) := by rw [mul_assoc c ci (bi * ai)]
    _ = (a * b) * (1 * (bi * ai)) := by rw [hc]
    _ = (a * b) * (bi * ai) := by rw [one_mul]
    _ = 1 := hab

def newton2 (d0 d1 d2 r0 r1 x : R) : R :=
  d0 + d1 * (x - r0) + d2 * ((x - r0) * (x - r1))

/-- Newton cubic `d0 + d1·(x − r0) + d2·(x − r0)·(x − r1) + d3·(x − r0)·(x − r1)·(x − r2)`. -/
def newton3 (d0 d1 d2 d3 r0 r1 r2 x : R) : R :=
  newton2 d0 d1 d2 r0 r1 x + d3 * ((x - r0) * (x - r1) * (x - r2))

/-- `U = 0` and `pk = sk = 0` open two distinct tags, so linkability fails. -/
theorem zero_U_unlinkable_double_spend_counterexample :
    let U : ℤ := 0; let sk : ℤ := 0; let pk : ℤ := 0; let J1 : ℤ := 1; let J2 : ℤ := 2
    pk = sk ∧ U = 0 ∧ J1 ≠ J2 ∧ sk * J1 = U ∧ sk * J2 = U := by
  decide

/-- Three challenges with pairwise unit gaps extract a quadratic Newton form. -/
theorem triptych_deg2_three_challenge_extract
    (d0 d1 d2 r0 r1 r2 u01 u20 u21 : R)
    (h01 : (r1 - r0) * u01 = 1) (h20 : (r2 - r0) * u20 = 1) (h21 : (r2 - r1) * u21 = 1)
    (e0 : newton2 d0 d1 d2 r0 r1 r0 = 0) (e1 : newton2 d0 d1 d2 r0 r1 r1 = 0)
    (e2 : newton2 d0 d1 d2 r0 r1 r2 = 0) : d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  have h0 : newton2 d0 d1 d2 r0 r1 r0 = d0 := by unfold newton2; ring
  have h1 : newton2 d0 d1 d2 r0 r1 r1 = d0 + d1 * (r1 - r0) := by unfold newton2; ring
  have h2 : newton2 d0 d1 d2 r0 r1 r2 =
      d0 + d1 * (r2 - r0) + d2 * ((r2 - r0) * (r2 - r1)) := by unfold newton2; ring
  have hd0 : d0 = 0 := h0.symm.trans e0
  have hd1 : d1 = 0 := by
    have hlin : d0 + d1 * (r1 - r0) = 0 := h1.symm.trans e1
    rw [hd0, zero_add] at hlin
    exact eq_zero_of_mul_unit h01 hlin
  have hd2 : d2 = 0 := by
    have hz : d0 + d1 * (r2 - r0) + d2 * ((r2 - r0) * (r2 - r1)) = 0 := h2.symm.trans e2
    rw [hd0, hd1, zero_mul, zero_add, zero_add] at hz
    exact eq_zero_of_mul_unit (mul_units h20 h21) hz
  exact ⟨hd0, hd1, hd2⟩

/-- Four challenges with pairwise unit gaps extract a cubic Newton form. -/
theorem triptych_deg3_four_challenge_extract
    (d0 d1 d2 d3 r0 r1 r2 r3 u01 u20 u21 u30 u31 u32 : R)
    (h01 : (r1 - r0) * u01 = 1) (h20 : (r2 - r0) * u20 = 1) (h21 : (r2 - r1) * u21 = 1)
    (h30 : (r3 - r0) * u30 = 1) (h31 : (r3 - r1) * u31 = 1) (h32 : (r3 - r2) * u32 = 1)
    (e0 : newton3 d0 d1 d2 d3 r0 r1 r2 r0 = 0) (e1 : newton3 d0 d1 d2 d3 r0 r1 r2 r1 = 0)
    (e2 : newton3 d0 d1 d2 d3 r0 r1 r2 r2 = 0) (e3 : newton3 d0 d1 d2 d3 r0 r1 r2 r3 = 0) :
    d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 := by
  have h0 : newton3 d0 d1 d2 d3 r0 r1 r2 r0 = d0 := by unfold newton3 newton2; ring
  have h1 : newton3 d0 d1 d2 d3 r0 r1 r2 r1 = d0 + d1 * (r1 - r0) := by unfold newton3 newton2; ring
  have h2 : newton3 d0 d1 d2 d3 r0 r1 r2 r2 =
      d0 + d1 * (r2 - r0) + d2 * ((r2 - r0) * (r2 - r1)) := by unfold newton3 newton2; ring
  have h3 : newton3 d0 d1 d2 d3 r0 r1 r2 r3 = d0 + d1 * (r3 - r0) +
      d2 * ((r3 - r0) * (r3 - r1)) + d3 * ((r3 - r0) * (r3 - r1) * (r3 - r2)) := by unfold newton3 newton2; ring
  have hd0 : d0 = 0 := h0.symm.trans e0
  have hd1 : d1 = 0 := by
    have hlin : d0 + d1 * (r1 - r0) = 0 := h1.symm.trans e1
    rw [hd0, zero_add] at hlin
    exact eq_zero_of_mul_unit h01 hlin
  have hd2 : d2 = 0 := by
    have hz : d0 + d1 * (r2 - r0) + d2 * ((r2 - r0) * (r2 - r1)) = 0 := h2.symm.trans e2
    rw [hd0, hd1, zero_mul, zero_add, zero_add] at hz
    exact eq_zero_of_mul_unit (mul_units h20 h21) hz
  have hd3 : d3 = 0 := by
    have hz : d0 + d1 * (r3 - r0) + d2 * ((r3 - r0) * (r3 - r1)) +
        d3 * ((r3 - r0) * (r3 - r1) * (r3 - r2)) = 0 := h3.symm.trans e3
    rw [hd0, hd1, hd2, zero_mul, zero_mul, zero_add, zero_add, zero_add] at hz
    exact eq_zero_of_mul_unit (mul_three_units h30 h31 h32) hz
  exact ⟨hd0, hd1, hd2, hd3⟩

theorem triptych_nonunit_ring_obstruction :
    let δ : ℤ × ℤ := (1, 0)
    let d1 : ℤ × ℤ := (0, 1)
    d1 * δ = 0 ∧ d1 ≠ 0 ∧ δ ≠ 0 ∧ ∀ u : ℤ × ℤ, δ * u ≠ 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro u hu
  rcases u with ⟨a, b⟩
  simp at hu

end VerifiedTriptych.TriptychSoundnessExtractor
