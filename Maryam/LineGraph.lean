module

public import Maryam.Regular

@[expose] public section

/-!
# Induced matchings of regular graphs

The line graph of a `d`-regular graph is `(2 d - 2)`-regular, and a set of edges is an induced
matching exactly when it is a 2-packing of the line graph. So the results for regular graphs apply
to the line graph of a regular graph, and the largest 2-packing of the line graph is the largest induced matching.
-/

open scoped Classical

namespace Maryam

section LineGraph

variable {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R] {d : ℕ}

/-- `x` is an endpoint of the edge `e`. -/
def IsEnd (e : Edge R) (x : V) : Prop := e.1.1 = x ∨ e.1.2 = x

/-- Two different edges with a common endpoint. -/
def Touch (e f : Edge R) : Prop := e ≠ f ∧ ∃ x, IsEnd e x ∧ IsEnd f x

theorem touch_symm {e f : Edge R} (h : Touch e f) : Touch f e :=
  ⟨h.1.symm, by obtain ⟨x, hx1, hx2⟩ := h.2; exact ⟨x, hx2, hx1⟩⟩

/-- A set of edges is an induced matching if no two of its edges have a common endpoint or are
joined by an edge. -/
def IsInducedMatching (J : Finset (Edge R)) : Prop :=
  ∀ e ∈ J, ∀ f ∈ J, e ≠ f → ¬ Touch e f ∧ ¬ ∃ g, Touch e g ∧ Touch g f

/-- An induced matching to which no edge can be added. -/
def IsMaximalInducedMatching (J : Finset (Edge R)) : Prop :=
  IsInducedMatching J ∧ ∀ f, f ∉ J → ¬ IsInducedMatching (insert f J)

/-- The largest size of an induced matching. -/
noncomputable def mim (R : V → V → Prop) [DecidableRel R] : ℕ :=
  ((Finset.univ : Finset (Finset (Edge R))).filter (fun J => IsInducedMatching J)).sup Finset.card

/-- The line graph, with the edges written in the order given by a fixed numbering of the edges. -/
noncomputable def lineRel (R : V → V → Prop) [DecidableRel R] (e f : Edge R) : Prop :=
  Touch e f ∧ Fintype.equivFin (Edge R) e < Fintype.equivFin (Edge R) f

theorem lineRel_loopless (e : Edge R) : ¬ lineRel R e e := fun h => h.1.1 rfl

theorem lineRel_anti (e f : Edge R) : lineRel R e f → ¬ lineRel R f e :=
  fun h h' => lt_asymm h.2 h'.2

theorem adj_lineRel (e f : Edge R) : Adj (lineRel R) e f ↔ Touch e f := by
  constructor
  · rintro (h | h)
    · exact h.1
    · exact touch_symm h.1
  · intro h
    have hne : Fintype.equivFin (Edge R) e ≠ Fintype.equivFin (Edge R) f :=
      fun he => h.1 ((Fintype.equivFin (Edge R)).injective he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨touch_symm h, hgt⟩

theorem card_touch (hG : Regular d R) (hd : 2 ≤ d) (e : Edge R) :
    (Finset.univ.filter (fun g => Touch e g)).card = 2 * d - 2 := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  set A : Finset (Edge R) := Finset.univ.filter (fun g => IsEnd g a) with hA
  set B : Finset (Edge R) := Finset.univ.filter (fun g => IsEnd g b) with hB
  have hcA : A.card = d := by
    rw [← hG.deg_eq a]; unfold deg; apply congrArg Finset.card; ext g
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩,
      fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩
  have hcB : B.card = d := by
    rw [← hG.deg_eq b]; unfold deg; apply congrArg Finset.card; ext g
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩,
      fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩
  set e0 : Edge R := ⟨(a, b), hab⟩ with he0
  have hinter : A ∩ B = {e0} := by
    ext g
    simp only [hA, hB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨p, q⟩, hpq⟩ := g
      simp only [IsEnd] at h1 h2
      have hne : a ≠ b := fun h => hG.loopless a (h ▸ hab)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.symm.trans h2)).elim
      · exact Subtype.ext (Prod.ext h1 h2)
      · have : R b a := by rw [← h1, ← h2]; exact hpq
        exact absurd this (hG.anti _ _ hab)
      · exact (hne (h1.symm.trans h2)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hunion : (A ∪ B).card = 2 * d - 1 := by
    have := Finset.card_union_add_card_inter A B
    rw [hinter, hcA, hcB, Finset.card_singleton] at this
    omega
  have hmem : e0 ∈ A ∪ B :=
    Finset.mem_union_left _ (by rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl rfl⟩)
  have hset : Finset.univ.filter (fun g => Touch e0 g) = (A ∪ B).erase e0 := by
    ext g
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_union, hA, hB, Finset.mem_filter,
      Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, x, hx1, hx2⟩
      refine ⟨fun h => hne h.symm, ?_⟩
      have : x = a ∨ x = b := by simpa [IsEnd, he0, eq_comm] using hx1
      rcases this with rfl | rfl
      · exact Or.inl hx2
      · exact Or.inr hx2
    · rintro ⟨hne, h | h⟩
      · exact ⟨fun h' => hne h'.symm, a, Or.inl rfl, h⟩
      · exact ⟨fun h' => hne h'.symm, b, Or.inr rfl, h⟩
  rw [hset, Finset.card_erase_of_mem hmem, hunion]
  omega

theorem lineRel_regular (hG : Regular d R) (hd : 2 ≤ d) : Regular (2 * d - 2) (lineRel R) := by
  refine ⟨lineRel_loopless, lineRel_anti, fun e => ?_, by omega⟩
  rw [← card_nb_eq_deg lineRel_loopless lineRel_anti e]
  have : nb (lineRel R) e = Finset.univ.filter (fun g => Touch e g) := by
    ext g
    simp [mem_nb, adj_lineRel]
  rw [this]
  exact card_touch hG hd e

theorem packing_iff (J : Finset (Edge R)) :
    IsPacking (lineRel R) J ↔ IsInducedMatching J := by
  have key : ∀ e f : Edge R, e ≠ f →
      (Disjoint (closed (lineRel R) e) (closed (lineRel R) f) ↔
        (¬ Touch e f ∧ ¬ ∃ g, Touch e g ∧ Touch g f)) := by
    intro e f hef
    rw [Finset.disjoint_left]
    constructor
    · intro h
      refine ⟨fun ht => ?_, fun ⟨g, hg1, hg2⟩ => ?_⟩
      · exact h (mem_closed.2 (Or.inr ((adj_lineRel e f).2 ht))) (mem_closed.2 (Or.inl rfl))
      · exact h (mem_closed.2 (Or.inr ((adj_lineRel e g).2 hg1)))
          (mem_closed.2 (Or.inr ((adj_lineRel f g).2 (touch_symm hg2))))
    · rintro ⟨h1, h2⟩ g hg1 hg2
      rcases mem_closed.1 hg1 with rfl | h1'
      · rcases mem_closed.1 hg2 with h | h'
        · exact hef h
        · exact h1 (touch_symm ((adj_lineRel _ _).1 h'))
      · rcases mem_closed.1 hg2 with rfl | h'
        · exact h1 ((adj_lineRel _ _).1 h1')
        · exact h2 ⟨g, (adj_lineRel _ _).1 h1', touch_symm ((adj_lineRel _ _).1 h')⟩
  constructor
  · intro h e he f hf hef
    exact (key e f hef).1 (h e he f hf hef)
  · intro h e he f hf hef
    exact (key e f hef).2 (h e he f hf hef)

theorem maximal_iff (J : Finset (Edge R)) :
    IsMaximalPacking (lineRel R) J ↔ IsMaximalInducedMatching J := by
  unfold IsMaximalPacking IsMaximalInducedMatching
  simp only [packing_iff]

theorem pack_lineRel : pack (lineRel R) = mim R := by
  unfold pack mim
  congr 1
  apply Finset.filter_congr
  intro J _
  exact packing_iff J

/-- The triangle graph of the line graph of a `d`-regular graph, whose degree is `D = 2 d - 2`. -/
theorem induced_matching_main_theorem (hG : Regular d R) (hd : 2 ≤ d) {D : ℕ}
    (hD : D = 2 * d - 2) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : edsWeight M (F0 (lineRel R)) < M) :
    ((∀ F : Finset (HEdge (lineRel R)), IsEDS F →
        ((Fintype.card (Edge R) : ℚ) - mim R) / D ≤ edsWeight M F) ∧
      (∃ F : Finset (HEdge (lineRel R)), IsEDS F ∧
        edsWeight M F ≤ ((Fintype.card (Edge R) : ℚ) - mim R) / D) ∧
      (∀ F : Finset (HEdge (lineRel R)), IsEDS F →
        (Fintype.card (Edge R) : ℚ) / (D + 1) ≤ edsWeight M F)) ∧
    (∀ J : Finset (Edge R), IsInducedMatching J → ∀ c : ℚ, 1 ≤ c → (mim R : ℚ) ≤ c * J.card →
      ∃ F : Finset (HEdge (lineRel R)), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge (lineRel R)), IsEDS F' →
          edsWeight M F ≤ ((D : ℚ) + 1 - 1 / c) / D * edsWeight M F') ∧
    (∀ J : Finset (Edge R), IsMaximalInducedMatching J →
      ∃ F : Finset (HEdge (lineRel R)), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge (lineRel R)), IsEDS F' →
          edsWeight M F ≤ ((D : ℚ) * (D + 1) / ((D : ℚ) * D + 1)) * edsWeight M F') := by
  subst hD
  have h := regular_main_theorem (lineRel_regular hG hd) hM0 hM
  rw [pack_lineRel] at h
  refine ⟨h.1, fun J hJ => h.2.1 J ((packing_iff J).2 hJ), fun J hJ => h.2.2 J ?_⟩
  exact (maximal_iff J).2 hJ

end LineGraph

end Maryam
