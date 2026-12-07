# Verified Triptych Logarithmic Linkable Ring Signatures in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-triptych/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-triptych/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Triptych: logarithmic-sized linkable ring signatures with applications* by Sarang Noether and Brandon Goodell (ESORICS 2020, LNCS 12309, pp. 337–356 / [IACR ePrint 2020/018](https://eprint.iacr.org/2020/018)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Triptych** (39 machine-checked declarations across 4 modules, kernel trust level 0):

- **Radix-`n` Kronecker Polynomials (`RadixNSelectionPoly.lean`)**: Generalizes binary Groth–Kohlweiss (`n = 2`) to arbitrary radix `n ≥ 2` (`N = n^m`), proving `∑_{d_0 < n} ∑_{d_1 < n} f_{0, d_0} f_{1, d_1} = x^2` whenever each row sums to `x`!
- **Dual-Equation Key-Image Coupling (`InvertedKeyImageLink.lean`)**: Formalizes Triptych's coupled response equations simultaneously proving `pk_ℓ = sk_ℓ · G` AND `U = sk_ℓ · J` (i.e. `J = sk_ℓ^{-1} · U`) under the **same** one-out-of-`N` polynomial selector `p_k(x)`!
- **Linkability Soundness (`DoubleSpendCollision.lean`)**: Proves that if two Triptych proofs share secret index `sk` (`sk · J_1 = U` and `sk · J_2 = U` with invertible `sk`), then `J_1 = J_2` unconditionally — catching double spends in `O(1)`!
- **Soundness Extractors (`TriptychSoundnessExtractor.lean`)**: Exhibits an unlinkable double-spend attack if `sk = 0` or `U = 0` is permitted, and proves `(m + 1)`-point extraction.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Base-`n`, `m`-digit (`N = n^m`) selector polynomials `p_k(x) = ∏_{j < m} f_{j, k_j}(x)` with `∑_{i < n} f_{j, i} = x` | `p_eq`, `mul_sum_aux`, `sum_mul_aux`, `indicator_sum_one`, `two_digit_sum_factor`, `three_digit_sum_factor`, `radix_n_two_digit_sum_x_sq`, `radix_n_three_digit_sum_x_cube`, `derived_zero_entry_enforces_row_sum`, `kronecker_orthogonal_product_zero`, `indicator_kronecker_orthogonal`, `indicator_kronecker_sum_one` | [`RadixNSelectionPoly.lean`](VerifiedTriptych/RadixNSelectionPoly.lean) |
| Triptych's signature linkability relation coupling `M_k - pk_ℓ = 0` and `sk_ℓ · J = U` inside the same degree-`m` cancellation! | `sum_mul_const`, `sum_ite_active`, `triptych_pk_commitment_cancel`, `selector_leading_sum`, `selector_sum_split`, `active_tag_residual_vanishes`, `triptych_inverted_tag_coupling`, `shared_response_dual_equation_verify`, `sum_p_times_J_splits_constant`, `sum_selector_times_U` | [`InvertedKeyImageLink.lean`](VerifiedTriptych/InvertedKeyImageLink.lean) |
| Deterministic key-image collision across any two valid Triptych signatures using the same `sk_ℓ` | `mul_left_inj_of_unit`, `mul_right_inj_of_unit`, `linking_tag_unique`, `triptych_double_spend_forces_tag_collision`, `triptych_distinct_keys_distinct_tags`, `honest_keys_never_share_tag`, `rerandomized_image`, `triptych_tag_rerandomize_fails`, `ledger_tag_set_rejects_duplicate`, `replay_not_fresh` | [`DoubleSpendCollision.lean`](VerifiedTriptych/DoubleSpendCollision.lean) |
| Zero-U generator degeneracy attack and division-free `(m + 1)`-challenge polynomial extractors | `eq_zero_of_mul_unit`, `mul_units`, `mul_three_units`, `zero_U_unlinkable_double_spend_counterexample`, `triptych_deg2_three_challenge_extract`, `triptych_deg3_four_challenge_extract`, `triptych_nonunit_ring_obstruction` | [`TriptychSoundnessExtractor.lean`](VerifiedTriptych/TriptychSoundnessExtractor.lean) |

Total machine-checked declarations audited: **39** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Unlinkable Double-Spend Attack If `J = 0` or `sk = 0` Satisfies `sk · J = U` at `U = 0` ([`TriptychSoundnessExtractor.lean`](VerifiedTriptych/TriptychSoundnessExtractor.lean), [`DoubleSpendCollision.lean`](VerifiedTriptych/DoubleSpendCollision.lean))**:
   - **Open Problem During Verification**: Triptych defines the linking tag `J` implicitly via `sk · J = U` (avoiding modular inversion in-circuit). If the public linking generator `U` were `0` (or if `pk_ℓ = 0` allowed `sk = 0`), then `0 · J_arbitrary = 0` holds for *infinitely many distinct tags `J`*, completely breaking double-spend linkability!
   - **Our Solution**: We formalize both this explicit `sk = 0 / U = 0` arbitrary-tag linkability break and prove unique tag determinism `J_1 = J_2` whenever `sk` is a unit.
2. **Arbitrary Radix `n > 2` Row-Sum Identity `f_{j, 0} := x - ∑_{i=1}^{n-1} f_{j, i}` ([`RadixNSelectionPoly.lean`](VerifiedTriptych/RadixNSelectionPoly.lean))**:
   - **Open Problem During Verification**: Extending binary `f_{j,0} = x - f_{j,1}` to radix `n` requires `f_{j,i} (x - f_{j,i}) = 0` *plus* pairwise orthogonality `δ_{i_1, d} · δ_{i_2, d} = 0` (`i_1 ≠ i_2`) so cross-products vanish.
   - **Our Solution**: We formalize full radix-`n` Kronecker orthogonality and row-sum degree cancellation over `[CommRing R]`.

## Scope

This repository mechanizes radix-`n` Kronecker selection polynomials, coupled `(pk_ℓ, J)` key-image cancellation, double-spend tag uniqueness, and `(m + 1)`-point extractors of Triptych.

## Axiom Audit

[`VerifiedTriptych/Audit/Axioms.lean`](VerifiedTriptych/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedTriptych/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_triptych,
  author       = {Xu, Hao},
  title        = {{Verified Triptych}: A {Lean~4} Formalization of Base-`n` Kronecker Ring Commitments, Inverted Key-Image Linking `J`, and `(m+1)`-Special Soundness},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-triptych}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Triptych: logarithmic-sized linkable ring signatures with applications* by Sarang Noether and Brandon Goodell (ESORICS 2020, LNCS 12309, pp. 337–356 / [IACR ePrint 2020/018](https://eprint.iacr.org/2020/018)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
