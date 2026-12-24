module

public import Maryam.LineGraph

@[expose] public section

/-!
# The main theorem

For every `c > 0` there is `d₀` such that for every `d ≥ d₀` and `D = 2 d - 2`:

1. `D (D + 1) / (D² + 1) ≤ 2` and `D (D + 1) / (D² + 1) ≤ c * (D / (log D)²)`;
2. for every `d`-regular graph `G` with edge set `E`, every `M ≥ 0` larger than the weight of `F0`
   of the triangle graph of the line graph of `G`:
   * the minimum weight of an edge dominating set of that triangle graph is `(|E| - mim G) / D`,
     where `mim G` is the largest size of an induced matching of `G`;
   * for every maximal induced matching `J` of `G` there is an edge dominating set `F` without
     edges `border` whose weight is at most `D (D + 1) / (D² + 1)` times the minimum.

In addition, with running times not modelled, for every statement `UGC` (the Unique Games
Conjecture) and `PEqNP` (`P = NP`), where `Approx d r` says that for every `d`-regular graph an
edge dominating set of the triangle graph of its line graph of weight at most `r` times the
minimum is returned:

3. if `UGC` holds and the hardness hypothesis `MIMHardness` holds (if `UGC` holds, there are
   `c₀ > 0` and `d₁` such that for every `d ≥ d₁` and every `r` with
   `1 ≤ r ≤ c₀ * (d / (log d)²)`, `Approx d r` gives `PEqNP`), then `PEqNP`.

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

/-- `Approx d r`: for every `d`-regular graph `S` and every `M ≥ 0` larger than the weight of `F0`
of the triangle graph of the line graph of `S`, an edge dominating set of that triangle graph of
weight at most `r` times the weight of every edge dominating set is returned (running times are
not modelled). -/
def Approx (d : ℕ) (r : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (S : W → W → Prop) [DecidableRel S],
    Regular d S → ∀ {M : ℚ}, 0 ≤ M → edsWeight M (F0 (lineRel S)) < M →
    ∃ F : Finset (HEdge (lineRel S)), IsEDS F ∧
      ∀ F' : Finset (HEdge (lineRel S)), IsEDS F' → (edsWeight M F : ℝ) ≤ r * edsWeight M F'

/-- The hardness hypothesis for the maximum induced matching problem on `d`-regular graphs.
`UGC` is the Unique Games Conjecture and `PEqNP` is the statement `P = NP`. If `UGC` holds, there
are `c₀ > 0` and `d₁` such that for every `d ≥ d₁` and every `r` with
`1 ≤ r ≤ c₀ * (d / (log d)²)`, `Approx d r` gives `PEqNP`. -/
def MIMHardness (UGC PEqNP : Prop) : Prop :=
  UGC → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → ∀ r : ℝ,
    1 ≤ r → r ≤ c₀ * ((d : ℝ) / Real.log d ^ 2) → Approx d r → PEqNP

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

/-- Every guarantee `ρ` for `d` gives `Approx d ρ`: a maximal induced matching `J` gives an edge
dominating set of weight at most `(|E| - |J|) / D`, which is at most `ρ` times the minimum. -/
theorem guarantee_approx (d : ℕ) (ρ : ℚ) (h : EDSGuarantee d ρ) : Approx d (ρ : ℝ) := by
  intro W _ _ S _ hG M hM0 hM
  obtain ⟨J, hJ⟩ := exists_maximal_induced_matching S
  obtain ⟨⟨F, hF, -, hw⟩, hρ⟩ := h W S hG hM0 hM J hJ
  refine ⟨F, hF, fun F' hF' => ?_⟩
  have h2 : edsWeight M F ≤ ρ * edsWeight M F' := le_trans hw (hρ F' hF')
  exact_mod_cast h2

/-- The ratio `D (D + 1) / (D² + 1)` is at least `1` for `1 ≤ D`. -/
theorem one_le_maximal_ratio (D : ℕ) (hD : 1 ≤ D) :
    (1 : ℚ) ≤ (D : ℚ) * (D + 1) / ((D : ℚ) * D + 1) := by
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast hD
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- For every `c > 0`, the number `2` is at most `c * (d / (log d)²)` for all sufficiently large
`d`. -/
theorem two_le_threshold (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → (2 : ℝ) ≤ c * ((d : ℝ) / Real.log d ^ 2) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (half_pos hc)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1 < x := Filter.eventually_gt_atTop 1
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (h.and h2))
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨hl, h1⟩ := hd₀ d hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg hd0] at hl
  have hlog : 0 < Real.log d := Real.log_pos h1
  have hpos : 0 < Real.log d ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  nlinarith

theorem main_theorem (c : ℝ) (hc : 0 < c) :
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
    ∀ (UGC PEqNP : Prop), UGC → MIMHardness UGC PEqNP → PEqNP := by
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
  · intro UGC PEqNP hU hH
    obtain ⟨c₀, hc₀, d₁, hd₁⟩ := hH hU
    obtain ⟨d₂, hd₂⟩ := two_le_threshold c₀ hc₀
    obtain ⟨d, hdd₁, hdd₂, hd2⟩ : ∃ d : ℕ, d₁ ≤ d ∧ d₂ ≤ d ∧ 2 ≤ d :=
      ⟨max (max d₁ d₂) 2, le_trans (le_max_left _ _) (le_max_left _ _),
        le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
    have happ := guarantee_approx d _ (eds_guarantee d hd2)
    refine hd₁ d hdd₁ _ ?_ (le_trans (b := (2 : ℝ)) ?_ (hd₂ d hdd₂)) happ
    · exact_mod_cast one_le_maximal_ratio (2 * d - 2) (by omega)
    · exact_mod_cast maximal_ratio_le_two (2 * d - 2)

end Maryam
