# Hardness of MIM on Regular Graphs - formalization notes

## Main theorem

`Maryam.mim_hardness_theorem` (Theorem `thm:main`): for every real `c > 0` there is `d₀` such that for every `d ≥ d₀` with `2 ≤ d` and `D = 2 d - 2`:

1. `D (D + 1) / (D² + 1) ≤ 2` and `D (D + 1) / (D² + 1) ≤ c * (D / (log D)²)`;
2. for every `Regular d S` on a finite type `W`, every `M ≥ 0` with `edsWeight M (F0 (lineRel S)) < M`:
   * every `IsEDS` set `F` of the triangle graph of `lineRel S` has `edsWeight M F ≥ (|E| - mim S) / D` and some `IsEDS` set has weight at most `(|E| - mim S) / D`, where `E = Edge S`;
   * for every `IsMaximalInducedMatching J` there is an `IsEDS` set `F` without edges `border` with `edsWeight M F ≤ D (D + 1) / (D² + 1) * edsWeight M F'` for every `IsEDS` set `F'`.

3. (independent of `c`) for all propositions `PEqNP` and `RPEqNP` and all predicates `MIMApprox` and `ISApprox` with `ISReduction MIMApprox ISApprox`:
   * if `TrevisanHardness ISApprox PEqNP` holds, there are `C > 0` and `d₂` such that for every `d ≥ d₂` and every real `r` with `1 ≤ r ≤ d / 2 ^ (C * √(log d))`, `MIMApprox d r` implies `PEqNP`;
   * if `BhangaleKhotHardness ISApprox RPEqNP` holds, there are `c₀ > 0` and `d₃` such that for every `d ≥ d₃` and every real `r` with `1 ≤ r ≤ c₀ * (d / (log d)²)`, `MIMApprox d r` implies `RPEqNP`.

`Maryam.regular_asymptotic` is the same statement as 1 and 2 for the maximal 2-packings of a `D`-regular graph.

## Part 3

`PEqNP` is the statement `P = NP` and `RPEqNP` the statement `RP = NP` (Paper: Section `sec:hyp` and Theorem `thm:main`); they are parameters of the statement. Running times are not modelled.

* `EDSGuarantee d ρ` (Definition `def:guarantee`): for every `Regular d S` on a finite type `W`, every `M ≥ 0` with `edsWeight M (F0 (lineRel S)) < M` and every `IsMaximalInducedMatching J`, some `IsEDS` set `F` without edges `border` has `edsWeight M F ≤ (|E| - |J|) / (2 d - 2)`, and `(|E| - |J|) / (2 d - 2) ≤ ρ * edsWeight M F'` for every `IsEDS` set `F'`.
* `Maryam.eds_guarantee` (Proposition `prop:guarantee`): for `2 ≤ d` and `D = 2 d - 2`, `EDSGuarantee d (D (D + 1) / (D² + 1))` holds.
* `EDSApprox d r` (polynomial-time `r`-approximation of the minimum weight for `d`, Section `sec:hyp`): for every `Regular d S` on a finite type `W` and every `M ≥ 0` with `edsWeight M (F0 (lineRel S)) < M`, some `IsEDS` set `F` has `edsWeight M F ≤ r * edsWeight M F'` for every `IsEDS` set `F'`.
* `Maryam.guarantee_approx` (Theorem `thm:approx`): every `ρ` with `EDSGuarantee d ρ` gives `EDSApprox d ρ`, using a maximal induced matching (`Maryam.exists_maximal_induced_matching`).
* `ISReduction MIMApprox ISApprox` (Theorem `thm:reduction`, a hypothesis in Lean): for `1 ≤ k`, `2 k + 1 ≤ d` and `1 ≤ r`, `MIMApprox d r` (a polynomial-time `r`-approximation of MIM on `d`-regular graphs) gives `ISApprox k (2 r)` (a polynomial-time `2 r`-approximation of the maximum independent set problem on graphs of maximum degree at most `k`).
* `TrevisanHardness ISApprox PEqNP` (Trevisan, STOC 2001, a hypothesis in Lean): there are `A > 0` and `k₀` such that for every `k ≥ k₀` and every `r` with `1 ≤ r ≤ k / 2 ^ (A * √(log k))`, `ISApprox k r` implies `PEqNP`.
* `BhangaleKhotHardness ISApprox RPEqNP` (Bhangale and Khot, Theory of Computing 2022, Theorem 1.3, with Ko, Information Processing Letters 1982; a hypothesis in Lean): there are `a > 0` and `k₀` such that for every `k ≥ k₀` and every `r` with `1 ≤ r ≤ a * (k / (log k)²)`, `ISApprox k r` implies `RPEqNP`.
* `Maryam.mim_hardness_det`: from `ISReduction` and `TrevisanHardness`, with `C = A + 1`, `d₂ = max (2 k₀ + 1) ⌈exp 9⌉` and `k = (d - 1) / 2`.
* `Maryam.mim_hardness_rand`: from `ISReduction` and `BhangaleKhotHardness`, with `c₀ = a / 6`, `d₃ = max (2 k₀ + 1) 6` and `k = (d - 1) / 2`.

## Modules

* `Semantics`: `Edge`, `deg`, `HEdge`, `HEdge.weight`, `HEdge.touches`, `IsEDS`, `covered`, `edsWeight`.
* `Reduction`: `isEDS_iff`, `free_spec`, `reduction_spec` (Theorem `thm:char`).
* `Cost`: `F0_isEDS`, `border_weight`, `optimum_borderless` (Theorem `thm:basic`), `lower_spec`, `upper_spec`, `pay_eq`.
* `Packing`: `nb`, `closed`, `Indep`, `IsPacking`, `IsMaximalPacking`, `pack`, `ball`.
* `Regular`: `Regular`, `cost_eq_reg`, `cost_packing_reg`, `dp_le_reg`, `exists_packing_le_reg`, `regular_main_theorem` (Theorem `thm:regular`), `maximal_ratio_le_two`, `maximal_ratio_small`.
* `LineGraph`: `Touch`, `IsInducedMatching`, `IsMaximalInducedMatching`, `mim`, `lineRel`, `lineRel_regular`, `packing_iff`, `maximal_iff`, `pack_lineRel`, `induced_matching_main_theorem`.
* `Main`: `regular_asymptotic`, `EDSGuarantee`, `EDSApprox`, `eds_guarantee`, `exists_maximal_induced_matching`, `guarantee_approx`, `ISReduction`, `TrevisanHardness`, `BhangaleKhotHardness`, `mim_hardness_det`, `mim_hardness_rand`, `mim_hardness_theorem`.

## Public statement

`Challenge.lean` imports only Mathlib and contains the definitions and proofs of all modules together with `Maryam.Public.mim_hardness_theorem`; `Solution.lean` proves the same statement from the modules.
