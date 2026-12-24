# UGC + MIM Hardness ⇒ P = NP - formalization notes

## Main theorem

`Maryam.main_theorem` (Theorem `thm:main`): for every real `c > 0` there is `d₀` such that for every `d ≥ d₀` with `2 ≤ d` and `D = 2 d - 2`:

1. `D (D + 1) / (D² + 1) ≤ 2` and `D (D + 1) / (D² + 1) ≤ c * (D / (log D)²)`;
2. for every `Regular d S` on a finite type `W`, every `M ≥ 0` with `edsWeight M (F0 (lineRel S)) < M`:
   * every `IsEDS` set `F` of the triangle graph of `lineRel S` has `edsWeight M F ≥ (|E| - mim S) / D` and some `IsEDS` set has weight at most `(|E| - mim S) / D`, where `E = Edge S`;
   * for every `IsMaximalInducedMatching J` there is an `IsEDS` set `F` without edges `border` with `edsWeight M F ≤ D (D + 1) / (D² + 1) * edsWeight M F'` for every `IsEDS` set `F'`.

3. (independent of `c`) for all propositions `UGC` and `PEqNP`: if `UGC` holds and `MIMHardness UGC PEqNP` holds, then `PEqNP`.

`Maryam.regular_asymptotic` is the same statement as 1 and 2 for the maximal 2-packings of a `D`-regular graph.

## Part 3

`UGC` is the Unique Games Conjecture and `PEqNP` is the statement `P = NP` (Paper: Section `sec:hyp`); they are parameters of the statement. Running times are not modelled.

* `EDSGuarantee d ρ` (Definition `def:guarantee`): for every `Regular d S` on a finite type `W`, every `M ≥ 0` with `edsWeight M (F0 (lineRel S)) < M` and every `IsMaximalInducedMatching J`, some `IsEDS` set `F` without edges `border` has `edsWeight M F ≤ (|E| - |J|) / (2 d - 2)`, and `(|E| - |J|) / (2 d - 2) ≤ ρ * edsWeight M F'` for every `IsEDS` set `F'`.
* `Maryam.eds_guarantee` (Proposition `prop:guarantee`): for `2 ≤ d` and `D = 2 d - 2`, `EDSGuarantee d (D (D + 1) / (D² + 1))` holds.
* `Approx d r` (polynomial-time `r`-approximation for `d`, Section `sec:hyp`): for every `Regular d S` on a finite type `W` and every `M ≥ 0` with `edsWeight M (F0 (lineRel S)) < M`, some `IsEDS` set `F` has `edsWeight M F ≤ r * edsWeight M F'` for every `IsEDS` set `F'`.
* `Maryam.guarantee_approx` (Theorem `thm:approx`): every `ρ` with `EDSGuarantee d ρ` gives `Approx d ρ`, using a maximal induced matching (`Maryam.exists_maximal_induced_matching`).
* `MIMHardness UGC PEqNP` (Hypothesis `hyp:hard`): if `UGC` holds there are `c₀ > 0` and `d₁` such that for every `d ≥ d₁` and every real `r` with `1 ≤ r ≤ c₀ * (d / (log d)²)`, `Approx d r` implies `PEqNP`.

## Modules

* `Semantics`: `Edge`, `deg`, `HEdge`, `HEdge.weight`, `HEdge.touches`, `IsEDS`, `covered`, `edsWeight`.
* `Reduction`: `isEDS_iff`, `free_spec`, `reduction_spec` (Theorem `thm:char`).
* `Cost`: `F0_isEDS`, `border_weight`, `optimum_borderless` (Theorem `thm:basic`), `lower_spec`, `upper_spec`, `pay_eq`.
* `Packing`: `nb`, `closed`, `Indep`, `IsPacking`, `IsMaximalPacking`, `pack`, `ball`.
* `Regular`: `Regular`, `cost_eq_reg`, `cost_packing_reg`, `dp_le_reg`, `exists_packing_le_reg`, `regular_main_theorem` (Theorem `thm:regular`), `maximal_ratio_le_two`, `maximal_ratio_small`.
* `LineGraph`: `Touch`, `IsInducedMatching`, `IsMaximalInducedMatching`, `mim`, `lineRel`, `lineRel_regular`, `packing_iff`, `maximal_iff`, `pack_lineRel`, `induced_matching_main_theorem`.
* `Main`: `regular_asymptotic`, `EDSGuarantee`, `Approx`, `MIMHardness`, `eds_guarantee`, `exists_maximal_induced_matching`, `guarantee_approx`, `one_le_maximal_ratio`, `two_le_threshold`, `main_theorem`.

## Public statement

`Challenge.lean` imports only Mathlib and contains the definitions and proofs of all modules together with `Maryam.Public.main_theorem`; `Solution.lean` proves the same statement from the modules.
