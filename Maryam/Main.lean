module

public import Maryam.LineGraph

@[expose] public section

/-!
# Hardness of MIM on regular graphs: the main theorem

For every `c > 0` there is `d₀` such that for every `d ≥ d₀` and `D = 2 d - 2`:

1. `D (D + 1) / (D² + 1) ≤ 2` and `D (D + 1) / (D² + 1) ≤ c * (D / (log D)²)`;
2. for every `d`-regular graph `G` with edge set `E`, every `M ≥ 0` larger than the weight of `F0`
   of the triangle graph of the line graph of `G`:
   * the minimum weight of an edge dominating set of that triangle graph is `(|E| - mim G) / D`,
     where `mim G` is the largest size of an induced matching of `G`;
   * for every maximal induced matching `J` of `G` there is an edge dominating set `F` without
     edges `border` whose weight is at most `D (D + 1) / (D² + 1)` times the minimum.

In addition, with running times not modelled, let `PEqNP` be the statement `P = NP`, `RPEqNP` the
statement `RP = NP`, `MIMApprox d r` the statement that the maximum induced matching problem on
`d`-regular graphs has a polynomial-time `r`-approximation and `ISApprox k r` the statement that
the maximum independent set problem on graphs of maximum degree at most `k` has a polynomial-time
`r`-approximation. If `MIMApprox d r` gives `ISApprox k (2 r)` for `1 ≤ k` and `2 k + 1 ≤ d`
(`ISReduction`), then:

3. if the theorem of Trevisan holds (`TrevisanHardness`), there are `C > 0` and `d₂` such that for
   every `d ≥ d₂` and every `r` with `1 ≤ r ≤ d / 2 ^ (C * √(log d))`, `MIMApprox d r` gives
   `PEqNP`; if the theorem of Bhangale and Khot holds (`BhangaleKhotHardness`), there are `c₀ > 0`
   and `d₃` such that for every `d ≥ d₃` and every `r` with `1 ≤ r ≤ c₀ * (d / (log d)²)`,
   `MIMApprox d r` gives `RPEqNP`.

`regular_asymptotic` is the same statement as 1 and 2 for the maximal 2-packings of a `D`-regular
graph.
-/

namespace Maryam

open scoped Classical

theorem regular_asymptotic (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ((d : ℝ) * (d + 1) / ((d : ℝ) * d + 1) ≤ 2 ∧
        (d : ℝ) * (d + 1) / ((d : ℝ) * d + 1) ≤ c * ((d : ℝ) / Real.log d ^ 2)) ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (S : W → W → Prop) [DecidableRel S],
        Regular d S → ∀ {M : ℚ}, 0 ≤ M → edsWeight M (F0 S) < M →
        ∀ J : Finset W, IsMaximalPacking S J →
          ∃ F : Finset (HEdge S), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
            ∀ F' : Finset (HEdge S), IsEDS F' →
              edsWeight M F ≤ ((d : ℚ) * (d + 1) / ((d : ℚ) * d + 1)) * edsWeight M F' := by
  obtain ⟨d₀, hd₀⟩ := maximal_ratio_small c hc
  refine ⟨d₀, fun d hd => ⟨⟨?_, hd₀ d hd⟩, ?_⟩⟩
  · have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  · intro W _ _ S _ hG M hM0 hM J hJ
    obtain ⟨F, hF, hb, hr⟩ := (regular_main_theorem hG hM0 hM).2.2 J hJ
    exact ⟨F, hF, hb, hr⟩

/-- The guarantee of the edge dominating set built from a maximal induced matching: for every
`d`-regular graph `S`, every `M ≥ 0` larger than the weight of `F0` of the triangle graph of the line
graph of `S`, and every maximal induced matching `J` of `S`, with `D = 2 d - 2`, there is an edge
dominating set without edges `border` of weight at most `(|E| - |J|) / D`, and `(|E| - |J|) / D` is
at most `ρ` times the weight of every edge dominating set. -/
def EDSGuarantee (d : ℕ) (ρ : ℚ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (S : W → W → Prop) [DecidableRel S],
    Regular d S → ∀ {M : ℚ}, 0 ≤ M → edsWeight M (F0 (lineRel S)) < M →
    ∀ J : Finset (Edge S), IsMaximalInducedMatching J →
      (∃ F : Finset (HEdge (lineRel S)), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        edsWeight M F ≤ ((Fintype.card (Edge S) : ℚ) - J.card) / ((2 * d - 2 : ℕ) : ℚ)) ∧
      ∀ F' : Finset (HEdge (lineRel S)), IsEDS F' →
        ((Fintype.card (Edge S) : ℚ) - J.card) / ((2 * d - 2 : ℕ) : ℚ) ≤ ρ * edsWeight M F'

/-- `EDSApprox d r`: for every `d`-regular graph `S` and every `M ≥ 0` larger than the weight of `F0`
of the triangle graph of the line graph of `S`, an edge dominating set of that triangle graph of
weight at most `r` times the weight of every edge dominating set is returned (running times are
not modelled). -/
def EDSApprox (d : ℕ) (r : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (S : W → W → Prop) [DecidableRel S],
    Regular d S → ∀ {M : ℚ}, 0 ≤ M → edsWeight M (F0 (lineRel S)) < M →
    ∃ F : Finset (HEdge (lineRel S)), IsEDS F ∧
      ∀ F' : Finset (HEdge (lineRel S)), IsEDS F' → (edsWeight M F : ℝ) ≤ r * edsWeight M F'

/-- A maximal induced matching of a `d`-regular graph gives the guarantee
`D (D + 1) / (D² + 1)` with `D = 2 d - 2`. -/
theorem eds_guarantee (d : ℕ) (hd : 2 ≤ d) :
    EDSGuarantee d (((2 * d - 2 : ℕ) : ℚ) * (((2 * d - 2 : ℕ) : ℚ) + 1) /
      (((2 * d - 2 : ℕ) : ℚ) * ((2 * d - 2 : ℕ) : ℚ) + 1)) := by
  intro W _ _ S _ hG M hM0 hM J hJ
  have hG' := lineRel_regular hG hd
  have hJ' : IsMaximalPacking (lineRel S) J := (maximal_iff J).2 hJ
  have hc := cost_packing_reg' hG' hJ'.1
  refine ⟨?_, fun F' hF' => ?_⟩
  · obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep_reg hG' hJ'.1)
    exact ⟨F, hF, hb, by rw [← hc]; exact hw⟩
  · have h1 := maximal_ratio_reg hG' hJ'
    have h2 := (regular_optimum_global hG' hM0 hM).1 F' hF'
    have hq : 0 ≤ ((2 * d - 2 : ℕ) : ℚ) * (((2 * d - 2 : ℕ) : ℚ) + 1) /
        (((2 * d - 2 : ℕ) : ℚ) * ((2 * d - 2 : ℕ) : ℚ) + 1) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hq
    rw [← hc]
    linarith

/-- Every graph has a maximal induced matching. -/
theorem exists_maximal_induced_matching {W : Type} [Fintype W] [DecidableEq W]
    (S : W → W → Prop) [DecidableRel S] : ∃ J : Finset (Edge S), IsMaximalInducedMatching J := by
  obtain ⟨J, hJ, hc⟩ := exists_pack (R := lineRel S)
  refine ⟨J, (maximal_iff J).1 ⟨hJ, fun v hv hP => ?_⟩⟩
  have h1 := le_pack hP
  rw [Finset.card_insert_of_notMem hv, hc] at h1
  omega

/-- Every guarantee `ρ` for `d` gives `EDSApprox d ρ`: a maximal induced matching `J` gives an edge
dominating set of weight at most `(|E| - |J|) / D`, which is at most `ρ` times the minimum. -/
theorem guarantee_approx (d : ℕ) (ρ : ℚ) (h : EDSGuarantee d ρ) : EDSApprox d (ρ : ℝ) := by
  intro W _ _ S _ hG M hM0 hM
  obtain ⟨J, hJ⟩ := exists_maximal_induced_matching S
  obtain ⟨⟨F, hF, -, hw⟩, hρ⟩ := h W S hG hM0 hM J hJ
  refine ⟨F, hF, fun F' hF' => ?_⟩
  have h2 : edsWeight M F ≤ ρ * edsWeight M F' := le_trans hw (hρ F' hF')
  exact_mod_cast h2

/-- The reduction of the maximum independent set problem to the maximum induced matching problem:
for `1 ≤ k`, `2 k + 1 ≤ d` and `1 ≤ r`, `MIMApprox d r` (a polynomial-time `r`-approximation of the
maximum induced matching problem on `d`-regular graphs) gives `ISApprox k (2 r)` (a polynomial-time
`2 r`-approximation of the maximum independent set problem on graphs of maximum degree at most
`k`). Running times are not modelled. -/
def ISReduction (MIMApprox ISApprox : ℕ → ℝ → Prop) : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 2 * k + 1 ≤ d → ∀ r : ℝ, 1 ≤ r → MIMApprox d r → ISApprox k (2 * r)

/-- The theorem of Trevisan: there are `A > 0` and `k₀` such that for every `k ≥ k₀` and every `r`
with `1 ≤ r ≤ k / 2 ^ (A * √(log k))`, a polynomial-time `r`-approximation of the maximum
independent set problem on graphs of maximum degree at most `k` (`ISApprox k r`) gives `PEqNP`
(`P = NP`). -/
def TrevisanHardness (ISApprox : ℕ → ℝ → Prop) (PEqNP : Prop) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ r : ℝ, 1 ≤ r →
    r ≤ k / 2 ^ (A * Real.sqrt (Real.log k)) → ISApprox k r → PEqNP

/-- The theorem of Bhangale and Khot, with the theorem of Ko: there are `a > 0` and `k₀` such that
for every `k ≥ k₀` and every `r` with `1 ≤ r ≤ a * (k / (log k)²)`, a polynomial-time
`r`-approximation of the maximum independent set problem on graphs of maximum degree at most `k`
(`ISApprox k r`) gives `RPEqNP` (`RP = NP`). -/
def BhangaleKhotHardness (ISApprox : ℕ → ℝ → Prop) (RPEqNP : Prop) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ r : ℝ, 1 ≤ r →
    r ≤ a * (k / Real.log k ^ 2) → ISApprox k r → RPEqNP

/-- The range `1 ≤ r ≤ d / 2 ^ (C * √(log d))` with `C = A + 1`, from the theorem of Trevisan and
the reduction with `k = (d - 1) / 2`. -/
theorem mim_hardness_det {PEqNP : Prop} {MIMApprox ISApprox : ℕ → ℝ → Prop}
    (hR : ISReduction MIMApprox ISApprox) (hT : TrevisanHardness ISApprox PEqNP) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d → ∀ r : ℝ, 1 ≤ r →
      r ≤ d / 2 ^ (C * Real.sqrt (Real.log d)) → MIMApprox d r → PEqNP := by
  obtain ⟨A, hA, k₀, hk₀⟩ := hT
  refine ⟨A + 1, by linarith, max (2 * k₀ + 1) ⌈Real.exp 9⌉₊, ?_⟩
  intro d hd r hr1 hr2 happ
  have hd1 : 2 * k₀ + 1 ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : ⌈Real.exp 9⌉₊ ≤ d := le_trans (le_max_right _ _) hd
  have hexp : Real.exp 9 ≤ (d : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hd2)
  have hd4 : 4 ≤ d := by
    have h10 : (9 : ℝ) + 1 ≤ Real.exp 9 := Real.add_one_le_exp 9
    have h4 : (4 : ℝ) ≤ d := by linarith
    exact_mod_cast h4
  set k := (d - 1) / 2 with hk
  have hk1 : 1 ≤ k := by omega
  have hkd : 2 * k + 1 ≤ d := by omega
  have hkk : k₀ ≤ k := by omega
  have hdk : d ≤ 4 * k := by omega
  refine hk₀ k hkk (2 * r) (by linarith) ?_ (hR k d hk1 hkd r hr1 happ)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast (by omega : k ≤ d)
  have hlog : Real.log k ≤ Real.log d := Real.log_le_log hkpos hkdR
  have hsq : Real.sqrt (Real.log k) ≤ Real.sqrt (Real.log d) := Real.sqrt_le_sqrt hlog
  have hlog9 : 9 ≤ Real.log d := by
    have h := Real.log_le_log (Real.exp_pos 9) hexp
    rwa [Real.log_exp] at h
  have hs3 : (3 : ℝ) ≤ Real.sqrt (Real.log d) := by
    have h3 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h3]
    exact Real.sqrt_le_sqrt hlog9
  have hP : 0 < (2 : ℝ) ^ (A * Real.sqrt (Real.log k)) := Real.rpow_pos_of_pos (by norm_num) _
  have hQ : 0 < (2 : ℝ) ^ (A * Real.sqrt (Real.log d)) := Real.rpow_pos_of_pos (by norm_num) _
  have hT0 : 0 < (2 : ℝ) ^ Real.sqrt (Real.log d) := Real.rpow_pos_of_pos (by norm_num) _
  have hPQ : (2 : ℝ) ^ (A * Real.sqrt (Real.log k)) ≤ (2 : ℝ) ^ (A * Real.sqrt (Real.log d)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hsq hA.le)
  have hT8 : (8 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.log d) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs3
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hsplit : (2 : ℝ) ^ ((A + 1) * Real.sqrt (Real.log d)) =
      (2 : ℝ) ^ (A * Real.sqrt (Real.log d)) * (2 : ℝ) ^ Real.sqrt (Real.log d) := by
    rw [show (A + 1) * Real.sqrt (Real.log d) = A * Real.sqrt (Real.log d) +
      Real.sqrt (Real.log d) by ring, Real.rpow_add (by norm_num)]
  rw [hsplit, le_div_iff₀ (mul_pos hQ hT0)] at hr2
  rw [le_div_iff₀ hP]
  have hdk' : (d : ℝ) ≤ 4 * k := by exact_mod_cast hdk
  have hr0 : 0 ≤ r := by linarith
  have hrQ : 0 ≤ r * (2 : ℝ) ^ (A * Real.sqrt (Real.log d)) := mul_nonneg hr0 hQ.le
  nlinarith [mul_le_mul_of_nonneg_left hT8 hrQ, mul_le_mul_of_nonneg_left hPQ hr0]

/-- The range `1 ≤ r ≤ c₀ * (d / (log d)²)` with `c₀ = a / 6`, from the theorem of Bhangale and
Khot and the reduction with `k = (d - 1) / 2`. -/
theorem mim_hardness_rand {RPEqNP : Prop} {MIMApprox ISApprox : ℕ → ℝ → Prop}
    (hR : ISReduction MIMApprox ISApprox) (hB : BhangaleKhotHardness ISApprox RPEqNP) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ d₃ : ℕ, ∀ d : ℕ, d₃ ≤ d → ∀ r : ℝ, 1 ≤ r →
      r ≤ c₀ * (d / Real.log d ^ 2) → MIMApprox d r → RPEqNP := by
  obtain ⟨a, ha, k₀, hk₀⟩ := hB
  refine ⟨a / 6, by positivity, max (2 * k₀ + 1) 6, ?_⟩
  intro d hd r hr1 hr2 happ
  have hd1 : 2 * k₀ + 1 ≤ d := le_trans (le_max_left _ _) hd
  have hd6 : 6 ≤ d := le_trans (le_max_right _ _) hd
  set k := (d - 1) / 2 with hk
  have hk1 : 1 ≤ k := by omega
  have hkd : 2 * k + 1 ≤ d := by omega
  have hkk : k₀ ≤ k := by omega
  have hdk : d ≤ 3 * k := by omega
  refine hk₀ k hkk (2 * r) (by linarith) ?_ (hR k d hk1 hkd r hr1 happ)
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast (by omega : k ≤ d)
  have hlk : 0 < Real.log k := Real.log_pos hkR
  have hlkd : Real.log k ≤ Real.log d := Real.log_le_log (by linarith) hkdR
  have hLk : 0 < Real.log k ^ 2 := by positivity
  have hL : 0 < Real.log d ^ 2 := by nlinarith
  have hLL : Real.log k ^ 2 ≤ Real.log d ^ 2 := by nlinarith
  have hdkR : (d : ℝ) ≤ 3 * k := by exact_mod_cast hdk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have e1 : (k : ℝ) / Real.log d ^ 2 ≤ k / Real.log k ^ 2 :=
    div_le_div_of_nonneg_left hk0 hLk hLL
  have hu : (d : ℝ) / Real.log d ^ 2 ≤ 3 * ((k : ℝ) / Real.log d ^ 2) := by
    rw [div_le_iff₀ hL, mul_assoc, div_mul_cancel₀ _ hL.ne']
    exact hdkR
  have e2 := mul_le_mul_of_nonneg_left hu ha.le
  have e3 := mul_le_mul_of_nonneg_left e1 ha.le
  nlinarith

theorem mim_hardness_theorem (c : ℝ) (hc : 0 < c) :
    (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 2 ≤ d → ∀ D : ℕ, D = 2 * d - 2 →
      ((D : ℝ) * (D + 1) / ((D : ℝ) * D + 1) ≤ 2 ∧
        (D : ℝ) * (D + 1) / ((D : ℝ) * D + 1) ≤ c * ((D : ℝ) / Real.log D ^ 2)) ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (S : W → W → Prop) [DecidableRel S],
        Regular d S → ∀ {M : ℚ}, 0 ≤ M → edsWeight M (F0 (lineRel S)) < M →
        ((∀ F : Finset (HEdge (lineRel S)), IsEDS F →
            ((Fintype.card (Edge S) : ℚ) - mim S) / D ≤ edsWeight M F) ∧
          ∃ F : Finset (HEdge (lineRel S)), IsEDS F ∧
            edsWeight M F ≤ ((Fintype.card (Edge S) : ℚ) - mim S) / D) ∧
        ∀ J : Finset (Edge S), IsMaximalInducedMatching J →
          ∃ F : Finset (HEdge (lineRel S)), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
            ∀ F' : Finset (HEdge (lineRel S)), IsEDS F' →
              edsWeight M F ≤ ((D : ℚ) * (D + 1) / ((D : ℚ) * D + 1)) * edsWeight M F') ∧
    ∀ (PEqNP RPEqNP : Prop) (MIMApprox ISApprox : ℕ → ℝ → Prop),
      ISReduction MIMApprox ISApprox →
      (TrevisanHardness ISApprox PEqNP →
        ∃ C : ℝ, 0 < C ∧ ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d → ∀ r : ℝ, 1 ≤ r →
          r ≤ d / 2 ^ (C * Real.sqrt (Real.log d)) → MIMApprox d r → PEqNP) ∧
      (BhangaleKhotHardness ISApprox RPEqNP →
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ d₃ : ℕ, ∀ d : ℕ, d₃ ≤ d → ∀ r : ℝ, 1 ≤ r →
          r ≤ c₀ * (d / Real.log d ^ 2) → MIMApprox d r → RPEqNP) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨d₀, hd₀⟩ := maximal_ratio_small c hc
    refine ⟨d₀, fun d hd hd2 D hD => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((D : ℝ) - 1)]
    · exact hd₀ D (by omega)
    · intro W _ _ S _ hG M hM0 hM
      have h := induced_matching_main_theorem hG hd2 hD hM0 hM
      exact ⟨⟨h.1.1, h.1.2.1⟩, h.2.2⟩
  · intro PEqNP RPEqNP MIMApprox ISApprox hR
    exact ⟨mim_hardness_det hR, mim_hardness_rand hR⟩

end Maryam
