module

public import Maryam

public section

namespace Maryam.Public

open scoped Classical
open Maryam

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
    ∀ (UGC PEqNP : Prop) (Approx : ℕ → ℝ → Prop),
      UGC → MIMHardness UGC PEqNP Approx → EDSTransfer Approx → PEqNP :=
  Maryam.main_theorem c hc

end Maryam.Public
