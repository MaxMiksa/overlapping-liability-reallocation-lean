# Who Bears the Last Uncollectible Dollar? Overlapping Liability, Reallocation under Specified Rules, and Minimal Judgment Information

[![Lean verification](https://github.com/MaxMiksa/overlapping-liability-reallocation-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/MaxMiksa/overlapping-liability-reallocation-lean/actions/workflows/ci.yml)

Lean 4 formalization of the paper by **Zheyuan Kong**.

100% end-to-end formalization of all 6 main theorems, Theorem K statutory dichotomy, four-loss shared-shortfall strict saving (2 < 3 across both raw and idle-cell menus, plus exact 5-of-6 visible-pair classification), and setoff comparative-statics action threshold including par-recovery vanishing incentive (46 modules, 1,001 theorems, 1,581 audited declarations) depending solely on standard Lean axioms [propext, Classical.choice, Quot.sound].

Formalization verifies all mathematical propositions conditional on specified statutory and reallocation rules; it does not establish cross-jurisdictional statutory authority or factual docket records.

## Proof architecture

![Proof architecture](docs/proof-architecture.svg)

**How the pieces fit together (in plain terms):**
1. **Payment Box & Recovery Envelopes (Theorem 1)** (`LedgerAndEnvelopes.lean`, `WholeOrder.lean`): Characterizes attainable individual recovery bounds under greedy and finite-installment protocols, plus nested and proportional release rules.
2. **Contribution Clearing Lattice (Theorem 2)** (`ClearingAndReallocation.lean`, `EligibleWater.lean`, `FeedbackImage.lean`): Proves Knaster-Tarski fixed-point structure, unique net cash outlays B, zero-weight waterfilling guards, and the reopened feedback non-lattice witness.
3. **Statutory Reallocation Dichotomy & Action Threshold (Theorem K)** (`StatutoryDichotomy.lean`, `CapPriority.lean`, `KCNetwork.lean`, `ActionCheck.lean`): Proves the exact single shared-payer survival dichotomy, PSLRA dual-denominator cap sensitivity, and single-party setoff action threshold.
4. **Harmonic Absorption & Stability (Theorem 3)** (`AbsorptionAndStability.lean`, `StrictSupport.lean`, `SettlementContinuity.lean`): Establishes minimal default subblock invertibility, unique strict-support certificates, and the condition-number-free factor-3 L1 stability bound.
5. **Chord Visibility, Minimal Disclosure & Impossibility (Theorems 4–6)** (`ChordCore.lean`, `ChordDisclosure.lean`, `MinimalDisclosureAndApps.lean`, `FourLossShared.lean`, `CycleOracle.lean`): Links general single-valued chord visibility to hitting-set minimal disclosure, proves 2 < 3 strict saving in a unified 4-loss shortfall instance, establishes value-oracle lower bounds, and proves immediacy-neutrality-efficiency impossibility.

## Reproduce the verification

With `elan` installed, run from the repository root (Lean v4.19.0 and Mathlib v4.19.0):

```sh
lake exe cache get && lake build && lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the types and prints the axiom dependencies of all 1,581 audited declarations (1,001 theorems and 580 supporting declarations; the table below highlights 9 representative entry points). The two default build targets are `OverlappingLiability` and `Audit`.

## Paper result ↔ Lean declaration and file

| Paper result | Lean declaration | File and line |
|---|---|---|
| Theorem 1 (Attainable individual recovery envelopes) | `LedgerAndEnvelopes.T1` | [LedgerAndEnvelopes.lean:1412](OverlappingLiability/LedgerAndEnvelopes.lean#L1412) |
| Theorem 2 (Contribution clearing lattice & unique net outlay) | `ClearingAndReallocation.Net.t2` | [ClearingAndReallocation.lean:967](OverlappingLiability/ClearingAndReallocation.lean#L967) |
| Theorem K (Single shared-payer survival dichotomy) | `StatutoryDichotomy.K2_survival` | [StatutoryDichotomy.lean:164](OverlappingLiability/StatutoryDichotomy.lean#L164) |
| Single-party setoff action threshold (Δp/3 < c < Δp) | `ActionCheck.separation` | [ActionCheck.lean:40](OverlappingLiability/ActionCheck.lean#L40) |
| Theorem 3 (Factor-3 L1 absorption stability) | `Absorption.stability` | [AbsorptionAndStability.lean:481](OverlappingLiability/AbsorptionAndStability.lean#L481) |
| Theorem 4 (General single-valued chord confluence) | `MinimalDisclosureAndApps.chordT4` | [ChordDisclosure.lean:38](OverlappingLiability/ChordDisclosure.lean#L38) |
| Theorem 5 (Hitting-set minimal judgment information) | `MinimalDisclosureAndApps.chordT5a` | [ChordDisclosure.lean:79](OverlappingLiability/ChordDisclosure.lean#L79) |
| Four-loss shared-shortfall strict saving (2 < 3) | `FourLossShared.strictSaving` | [FourLossShared.lean:236](OverlappingLiability/FourLossShared.lean#L236) |
| Theorem 6 (Impossibility of neutral immediate payment) | `MinimalDisclosureAndApps.t5d` | [MinimalDisclosureAndApps.lean:252](OverlappingLiability/MinimalDisclosureAndApps.lean#L252) |

## AI assistance disclosure

The Lean 4 formalization scripts in this repository were developed with assistance from GPT 6.3 Astra. All statements and proofs are machine-checked by the Lean 4 kernel with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The author independently reviewed and takes full responsibility for the repository and the accompanying manuscript.

## Citation and license

Licensed under [Apache-2.0](LICENSE). Citation metadata is provided in [CITATION.cff](CITATION.cff).
