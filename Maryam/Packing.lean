module

public import Maryam.Cost

@[expose] public section

/-!
# 2-packings

The neighbours `nb R u` of a vertex `u`, its closed neighbourhood `closed R u`, the independent sets
`Indep`, the 2-packings `IsPacking` (sets of vertices with pairwise disjoint closed neighbourhoods),
the maximal 2-packings `IsMaximalPacking`, the largest size `pack R` of a 2-packing and the ball
`ball R y` of the vertices at distance at most two from `y`.
-/

open scoped Classical

namespace Maryam

section Packing

variable {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R]

/-- The neighbours of `u`. -/
noncomputable def nb (R : V → V → Prop) (u : V) : Finset V := Finset.univ.filter (fun y => Adj R u y)

/-- `u` and its neighbours. -/
noncomputable def closed (R : V → V → Prop) (u : V) : Finset V := insert u (nb R u)

/-- No two vertices of `I` are joined by an edge. -/
def Indep (R : V → V → Prop) (I : Finset V) : Prop := ∀ x ∈ I, ∀ y ∈ I, ¬ R x y

/-- A 2-packing: the sets `closed x` of the vertices of `J` are pairwise disjoint. -/
def IsPacking (R : V → V → Prop) (J : Finset V) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (closed R x) (closed R y)

/-- A 2-packing to which no vertex can be added. -/
def IsMaximalPacking (R : V → V → Prop) (J : Finset V) : Prop :=
  IsPacking R J ∧ ∀ v, v ∉ J → ¬ IsPacking R (insert v J)

/-- The largest size of a 2-packing. -/
noncomputable def pack (R : V → V → Prop) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter (fun J => IsPacking R J)).sup Finset.card

theorem adj_symm {a b : V} (h : Adj R a b) : Adj R b a := Or.symm h

theorem mem_nb {u y : V} : y ∈ nb R u ↔ Adj R u y := by simp [nb]

theorem mem_closed {u y : V} : y ∈ closed R u ↔ y = u ∨ Adj R u y := by
  simp [closed, mem_nb]
theorem disjoint_biUnion {I : Finset V} (hI : Indep R I) : Disjoint I (I.biUnion (nb R)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hx'
  rcases mem_nb.1 hxy with h | h
  · exact hI y hy x hx h
  · exact hI x hx y hy h

theorem le_pack {J : Finset V} (hJ : IsPacking R J) : J.card ≤ pack R :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩)

theorem exists_pack : ∃ J : Finset V, IsPacking R J ∧ J.card = pack R := by
  have hne : ((Finset.univ : Finset (Finset V)).filter (fun J => IsPacking R J)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => by simp at hx⟩⟩
  obtain ⟨J, hJ, hs⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨J, (Finset.mem_filter.1 hJ).2, hs.symm⟩

theorem exists_close {J : Finset V} (hJ : IsMaximalPacking R J) {v : V} (hv : v ∉ J) :
    ∃ y ∈ J, ¬ Disjoint (closed R v) (closed R y) := by
  have h := hJ.2 v hv
  unfold IsPacking at h
  push Not at h
  obtain ⟨a, ha, b, hb, hab, hnd⟩ := h
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact ⟨b, hb, hnd⟩
  · exact ⟨a, ha, fun h => hnd h.symm⟩
  · exact absurd (hJ.1 a ha b hb hab) hnd

/-- The vertices at distance at most two from `y`. -/
noncomputable def ball (R : V → V → Prop) (y : V) : Finset V :=
  insert y (nb R y ∪ (nb R y).biUnion (fun a => (nb R a).erase y))

theorem mem_ball {v y : V} (h : ¬ Disjoint (closed R v) (closed R y)) : v ∈ ball R y := by
  obtain ⟨z, hzv, hzy⟩ := Finset.not_disjoint_iff.1 h
  unfold ball
  rcases mem_closed.1 hzv with hv | hv <;> rcases mem_closed.1 hzy with hy | hy
  · subst hv; subst hy; exact Finset.mem_insert_self _ _
  · subst hv
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_nb.2 hy))
  · subst hy
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_nb.2 (adj_symm hv)))
  · by_cases hvy : v = y
    · subst hvy; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨z, mem_nb.2 hy, Finset.mem_erase.2 ⟨hvy, mem_nb.2 (adj_symm hv)⟩⟩))

theorem border_free_F0 : ∀ e : Edge R, HEdge.border e ∉ F0 R := by
  intro e h
  simp [F0] at h


end Packing

end Maryam
