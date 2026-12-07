import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Basic
/-!
Triptych deterministic double-spend linkability (ePrint 2020/018).
A spend of `sk` publishes linking tag `J` with `sk * J = U`. Two valid
spends of one key emit one tag. A unit tag separates distinct secrets, so
honest public keys `sk * G` never share a tag. Scaling `J` by anything
other than `1` breaks the equation, and a ledger `Finset` rejects a replay.
-/

namespace VerifiedTriptych.DoubleSpendCollision

variable {R : Type*} [CommRing R]

/-- Tag recovered as `sk_inv * U`. -/
def linkingTag (sk_inv U : R) : R := sk_inv * U

/-- A spend opens the public image: `sk * J = U`. -/
def validSpend (sk J U : R) : Prop := sk * J = U

/-- The ledger accepts a tag only when it is absent from the spent set. -/
def acceptsFresh (spentTags : Finset R) (J : R) : Prop := J ∉ spentTags

/-- Left multiplication by a two-sided unit is injective. -/
lemma mul_left_inj_of_unit {a a_inv b c : R} (hinv : a * a_inv = 1)
    (h : a * b = a * c) : b = c := by
  have hcomm : a_inv * a = 1 := by rw [mul_comm, hinv]
  calc
    b = 1 * b := (one_mul b).symm
    _ = (a_inv * a) * b := by rw [hcomm]
    _ = a_inv * (a * b) := mul_assoc a_inv a b
    _ = a_inv * (a * c) := by rw [h]
    _ = (a_inv * a) * c := (mul_assoc a_inv a c).symm
    _ = 1 * c := by rw [hcomm]
    _ = c := one_mul c

/-- Right multiplication by a two-sided unit is injective. -/
lemma mul_right_inj_of_unit {a a_inv b c : R} (hinv : a * a_inv = 1)
    (h : b * a = c * a) : b = c := by
  have hmul : (b * a) * a_inv = (c * a) * a_inv := congrArg (fun t => t * a_inv) h
  calc
    b = b * 1 := (mul_one b).symm
    _ = b * (a * a_inv) := by rw [hinv]
    _ = (b * a) * a_inv := (mul_assoc b a a_inv).symm
    _ = (c * a) * a_inv := hmul
    _ = c * (a * a_inv) := mul_assoc c a a_inv
    _ = c * 1 := by rw [hinv]
    _ = c := mul_one c

/-- Every valid spend of `sk` publishes the canonical tag `sk_inv * U`. -/
theorem linking_tag_unique (sk sk_inv J U : R) (hinv : sk * sk_inv = 1)
    (hspend : validSpend sk J U) : J = linkingTag sk_inv U := by
  unfold validSpend linkingTag at *
  apply mul_left_inj_of_unit hinv
  calc
    sk * J = U := hspend
    _ = 1 * U := (one_mul U).symm
    _ = (sk * sk_inv) * U := by rw [hinv]
    _ = sk * (sk_inv * U) := mul_assoc sk sk_inv U

/-- Two valid spends of one secret collide on the linking tag. -/
theorem triptych_double_spend_forces_tag_collision (sk sk_inv J1 J2 U : R)
    (hinv : sk * sk_inv = 1) (h1 : sk * J1 = U) (h2 : sk * J2 = U) : J1 = J2 := by
  apply mul_left_inj_of_unit hinv
  rw [h1, h2]

/-- Equal unit tags force equal secrets, hence equal public keys `sk * G`. -/
theorem triptych_distinct_keys_distinct_tags
    (sk1 sk2 J1 J2 U j_inv G : R)
    (h1 : sk1 * J1 = U) (h2 : sk2 * J2 = U)
    (hJ : J1 = J2) (hj : J1 * j_inv = 1) :
    sk1 = sk2 ∧ sk1 * G = sk2 * G := by
  have hsame : sk1 * J1 = sk2 * J1 := by
    rw [← hJ] at h2
    exact h1.trans h2.symm
  have hkeys : sk1 = sk2 := mul_right_inj_of_unit hj hsame
  exact ⟨hkeys, congrArg (fun s => s * G) hkeys⟩

/-- Distinct honest secrets cannot publish one and the same unit tag. -/
theorem honest_keys_never_share_tag
    (sk1 sk2 J1 J2 U j_inv G : R)
    (h1 : sk1 * J1 = U) (h2 : sk2 * J2 = U)
    (hj : J1 * j_inv = 1) (hkeys : sk1 ≠ sk2) : J1 ≠ J2 := by
  intro hJ
  exact hkeys (triptych_distinct_keys_distinct_tags sk1 sk2 J1 J2 U j_inv G h1 h2 hJ hj).1

/-- Scaling the tag by `α` multiplies the opened image by the same `α`. -/
theorem rerandomized_image (sk J U α : R) (hU : sk * J = U) :
    sk * (α * J) = α * U := by
  calc
    sk * (α * J) = (sk * α) * J := (mul_assoc sk α J).symm
    _ = (α * sk) * J := by rw [mul_comm sk α]
    _ = α * (sk * J) := mul_assoc α sk J
    _ = α * U := by rw [hU]

/-- A scale of `J` satisfies the original equation only when the scale is `1`. -/
theorem triptych_tag_rerandomize_fails (sk J U α u_inv : R)
    (hU : sk * J = U) (hu : U * u_inv = 1) :
    sk * (α * J) = α * U ∧ (sk * (α * J) = U → α = 1) := by
  refine ⟨rerandomized_image sk J U α hU, ?_⟩
  intro hbad
  have hαU : α * U = U := by
    rw [← rerandomized_image sk J U α hU, hbad]
  have hmul : (α * U) * u_inv = U * u_inv := congrArg (fun t => t * u_inv) hαU
  rw [mul_assoc, hu, mul_one] at hmul
  exact hmul

omit [CommRing R] in
/-- Membership in a spent-tag set depends only on the tag value. -/
theorem ledger_tag_set_rejects_duplicate (spentTags : Finset R) (J1 J2 : R)
    (hJ : J1 = J2) (hmem : J1 ∈ spentTags) : J2 ∈ spentTags := by
  simpa [hJ] using hmem

omit [CommRing R] in
/-- A recorded tag is refused as a fresh spend. -/
theorem replay_not_fresh (spentTags : Finset R) (J1 J2 : R)
    (hJ : J1 = J2) (hmem : J1 ∈ spentTags) : ¬ acceptsFresh spentTags J2 := by
  intro hfresh
  exact hfresh (ledger_tag_set_rejects_duplicate spentTags J1 J2 hJ hmem)
end VerifiedTriptych.DoubleSpendCollision
