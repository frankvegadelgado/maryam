module

public import Mathlib

@[expose] public section

section ModSemantics

/-!
# The triangle graph of a graph, with one vertex for every edge

A graph on the vertices `V` is given by a relation `R`: `R u v` says that the edge `uv` is written
with `u` first; an edge is a pair `(u, v)` with `R u v`. The degree of `u` is the number of edges
at `u`.

The triangle graph `H(G)` has the vertices `inl x` (the vertices `x` of `G`) and `inr e` (a new
vertex `w_e` for every edge `e`). For every edge `e = (u, v)` its edges are

* `border e`: the edge `u - v`, of weight `M`;
* `lft e`: the edge `u - w_e`, of weight `1/deg v`;
* `rgt e`: the edge `w_e - v`, of weight `1/deg u`.

A set `F` of edges of `H(G)` is an edge dominating set if every edge of `H(G)` shares an endpoint
with an edge of `F`.
-/

namespace Maryam

variable {V : Type*}

/-- The edges of the graph: the pairs `(u, v)` with `R u v`. -/
abbrev Edge (R : V → V → Prop) := {p : V × V // R p.1 p.2}

/-- The number of edges at `u`. -/
def deg [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (u : V) : ℕ :=
  (Finset.univ.filter (fun e : Edge R => e.1.1 = u ∨ e.1.2 = u)).card

/-- The edges of the triangle graph. -/
inductive HEdge (R : V → V → Prop) : Type _ where
  | border (e : Edge R) : HEdge R
  | lft (e : Edge R) : HEdge R
  | rgt (e : Edge R) : HEdge R

/-- The weight of an edge of the triangle graph, where `M` is the weight of the edges `border`. -/
def HEdge.weight [Fintype V] [DecidableEq V] {R : V → V → Prop} [DecidableRel R] (M : ℚ) :
    HEdge R → ℚ
  | .border _ => M
  | .lft e => 1 / (deg R e.1.2 : ℚ)
  | .rgt e => 1 / (deg R e.1.1 : ℚ)

/-- The endpoints of an edge of the triangle graph. -/
def HEdge.touches {R : V → V → Prop} : HEdge R → V ⊕ Edge R → Prop
  | .border e, x => x = Sum.inl e.1.1 ∨ x = Sum.inl e.1.2
  | .lft e, x => x = Sum.inl e.1.1 ∨ x = Sum.inr e
  | .rgt e, x => x = Sum.inr e ∨ x = Sum.inl e.1.2

/-- `F` is an edge dominating set: every edge shares an endpoint with an edge of `F`. -/
def IsEDS {R : V → V → Prop} (F : Finset (HEdge R)) : Prop :=
  ∀ h : HEdge R, ∃ f ∈ F, ∃ x, h.touches x ∧ f.touches x

/-- The vertices of the triangle graph that are endpoints of edges of `F`. -/
def covered {R : V → V → Prop} (F : Finset (HEdge R)) : Set (V ⊕ Edge R) :=
  {x | ∃ f ∈ F, f.touches x}

/-- The total weight of a set of edges. -/
def edsWeight [Fintype V] [DecidableEq V] {R : V → V → Prop} [DecidableRel R] (M : ℚ)
    (F : Finset (HEdge R)) : ℚ :=
  ∑ f ∈ F, f.weight M

end Maryam

end ModSemantics

section ModReduction

/-!
# The edge dominating sets of the triangle graph

`reduction_spec`: a set `F` of edges of the triangle graph is an edge dominating set exactly when
the set of endpoints of `F` contains an endpoint of every edge `u - v`, of every edge `u - w_e`
and of every edge `w_e - v`; and then the vertices of `G` that are not endpoints of `F` form an
independent set, and for an edge `e = (u, v)` the edge `w_e - v` is in `F` when `u` is not an
endpoint of `F`, and the edge `u - w_e` is in `F` when `v` is not an endpoint of `F`.
-/

namespace Maryam

variable {V : Type*} {R : V → V → Prop}

theorem isEDS_iff (F : Finset (HEdge R)) :
    IsEDS F ↔
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inr e ∈ covered F) ∧
      (∀ e : Edge R, Sum.inr e ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) := by
  constructor
  · intro hF
    refine ⟨?_, ?_, ?_⟩
    · intro e
      obtain ⟨f, hf, x, hx, hfx⟩ := hF (HEdge.border e)
      rcases hx with rfl | rfl
      · exact Or.inl ⟨f, hf, hfx⟩
      · exact Or.inr ⟨f, hf, hfx⟩
    · intro e
      obtain ⟨f, hf, x, hx, hfx⟩ := hF (HEdge.lft e)
      rcases hx with rfl | rfl
      · exact Or.inl ⟨f, hf, hfx⟩
      · exact Or.inr ⟨f, hf, hfx⟩
    · intro e
      obtain ⟨f, hf, x, hx, hfx⟩ := hF (HEdge.rgt e)
      rcases hx with rfl | rfl
      · exact Or.inl ⟨f, hf, hfx⟩
      · exact Or.inr ⟨f, hf, hfx⟩
  · rintro ⟨h1, h2, h3⟩ h
    cases h with
    | border e =>
      rcases h1 e with ⟨f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨f, hf, _, Or.inl rfl, hfx⟩
      · exact ⟨f, hf, _, Or.inr rfl, hfx⟩
    | lft e =>
      rcases h2 e with ⟨f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨f, hf, _, Or.inl rfl, hfx⟩
      · exact ⟨f, hf, _, Or.inr rfl, hfx⟩
    | rgt e =>
      rcases h3 e with ⟨f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨f, hf, _, Or.inl rfl, hfx⟩
      · exact ⟨f, hf, _, Or.inr rfl, hfx⟩

theorem free_spec {F : Finset (HEdge R)} (hF : IsEDS F) :
    (∀ e : Edge R, ¬ (Sum.inl e.1.1 ∉ covered F ∧ Sum.inl e.1.2 ∉ covered F)) ∧
    (∀ e : Edge R, Sum.inl e.1.1 ∉ covered F → HEdge.rgt e ∈ F) ∧
    (∀ e : Edge R, Sum.inl e.1.2 ∉ covered F → HEdge.lft e ∈ F) := by
  obtain ⟨h1, h2, h3⟩ := (isEDS_iff F).1 hF
  refine ⟨?_, ?_, ?_⟩
  · rintro e ⟨ha, hb⟩
    exact (h1 e).elim ha hb
  · intro e hu
    have hr : Sum.inr e ∈ covered F := (h2 e).resolve_left hu
    obtain ⟨f, hf, hft⟩ := hr
    cases f with
    | border e' => simp [HEdge.touches] at hft
    | lft e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, false_or] at hft
      subst hft
      exact absurd ⟨_, hf, Or.inl rfl⟩ hu
    | rgt e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, or_false] at hft
      subst hft
      exact hf
  · intro e hv
    have hr : Sum.inr e ∈ covered F := (h3 e).resolve_right hv
    obtain ⟨f, hf, hft⟩ := hr
    cases f with
    | border e' => simp [HEdge.touches] at hft
    | lft e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, false_or] at hft
      subst hft
      exact hf
    | rgt e' =>
      simp only [HEdge.touches, reduceCtorEq, Sum.inr.injEq, or_false] at hft
      subst hft
      exact absurd ⟨_, hf, Or.inr rfl⟩ hv

theorem reduction_spec {V : Type*} {R : V → V → Prop} (F : Finset (HEdge R)) :
    (IsEDS F ↔
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∈ covered F ∨ Sum.inr e ∈ covered F) ∧
      (∀ e : Edge R, Sum.inr e ∈ covered F ∨ Sum.inl e.1.2 ∈ covered F)) ∧
    (IsEDS F →
      (∀ e : Edge R, ¬ (Sum.inl e.1.1 ∉ covered F ∧ Sum.inl e.1.2 ∉ covered F)) ∧
      (∀ e : Edge R, Sum.inl e.1.1 ∉ covered F → HEdge.rgt e ∈ F) ∧
      (∀ e : Edge R, Sum.inl e.1.2 ∉ covered F → HEdge.lft e ∈ F)) :=
  ⟨isEDS_iff F, free_spec⟩

end Maryam

end ModReduction

section ModCost

/-!
# The weight of the edge dominating sets of the triangle graph

Write `Adj u v` for `R u v ∨ R v u`. For a set `I` of vertices of `G` let

* `pay I` be the sum of `1/deg u` over the edges `e = (u, v)` with `u ∈ I`, plus the sum of
  `1/deg v` over the edges `e = (u, v)` with `v ∈ I`;
* `rest I` be the set of vertices `u` of positive degree with `u ∉ I` and no `y ∈ I` with `Adj u y`;
* `c0 u = 1 / (max of deg y over the y with Adj u y)`;
* `cost I = pay I + ∑_{u ∈ rest I} c0 u`.

* `lower_spec`: an edge dominating set without edges `border` has weight at least `cost I` for an
  independent set `I` of vertices of `G` (the vertices that are not endpoints of it).
* `upper_spec`: for every independent set `I` there is an edge dominating set without edges
  `border` of weight at most `cost I`.
* `pay_eq`: for a graph without loops, `pay I` is the number of vertices of `I` of positive degree.
* `F0_isEDS`, `optimum_borderless`: the edges `lft` and `rgt` form an edge dominating set, and if
  `M` is larger than its weight, an edge dominating set of at most that weight has no edge `border`.
-/

namespace Maryam

open scoped Classical

section Cost

variable {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R]

/-- Adjacency of two vertices of `G`. -/
def Adj (R : V → V → Prop) (u v : V) : Prop := R u v ∨ R v u

/-- The vertex of `G` at the other end of the edge of `G` that an edge `lft` or `rgt` is on. -/
def HEdge.partner : HEdge R → V
  | .border e => e.1.1
  | .lft e => e.1.2
  | .rgt e => e.1.1

/-- The vertex of `G` that an edge `lft` or `rgt` is attached to. -/
def HEdge.tgt : HEdge R → V
  | .border e => e.1.1
  | .lft e => e.1.1
  | .rgt e => e.1.2

/-- Edges of `H(G)` that are not `border`. -/
def HEdge.IsBorder : HEdge R → Prop
  | .border _ => True
  | _ => False

theorem weight_nonneg {M : ℚ} (hM : 0 ≤ M) (f : HEdge R) : 0 ≤ f.weight M := by
  cases f <;> simp [HEdge.weight, hM]

theorem weight_eq {M : ℚ} {f : HEdge R} (hf : ¬ f.IsBorder) :
    f.weight M = 1 / (deg R f.partner : ℚ) := by
  cases f <;> simp_all [HEdge.weight, HEdge.partner, HEdge.IsBorder]

theorem adj_tgt {f : HEdge R} (hf : ¬ f.IsBorder) : Adj R f.tgt f.partner := by
  cases f with
  | border e => exact absurd trivial hf
  | lft e => exact Or.inl e.2
  | rgt e => exact Or.inr e.2

theorem deg_pos_of_adj {a b : V} (h : Adj R a b) : 0 < deg R a := by
  unfold deg
  rcases h with h | h
  · exact Finset.card_pos.2 ⟨⟨(a, b), h⟩, by simp⟩
  · exact Finset.card_pos.2 ⟨⟨(b, a), h⟩, by simp⟩

theorem sum_le_weight {α : Type*} {M : ℚ} (hM : 0 ≤ M) {F : Finset (HEdge R)}
    (τ : HEdge R → α) (s : Finset α) (w : α → ℚ)
    (hw : ∀ x ∈ s, ∃ f ∈ F, τ f = x ∧ w x ≤ f.weight M) :
    ∑ x ∈ s, w x ≤ edsWeight M F := by
  have h1 : ∀ x ∈ s, w x ≤ ∑ f ∈ F.filter (fun f => τ f = x), f.weight M := by
    intro x hx
    obtain ⟨f, hf, hτ, hle⟩ := hw x hx
    refine le_trans hle ?_
    exact Finset.single_le_sum (f := fun f : HEdge R => f.weight M)
      (fun f _ => weight_nonneg hM f) (Finset.mem_filter.2 ⟨hf, hτ⟩)
  calc ∑ x ∈ s, w x ≤ ∑ x ∈ s, ∑ f ∈ F.filter (fun f => τ f = x), f.weight M :=
        Finset.sum_le_sum h1
    _ = ∑ x ∈ s, ∑ f ∈ (F.filter (fun f => τ f ∈ s)).filter (fun f => τ f = x), f.weight M := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        congr 1
        ext f
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    _ = ∑ f ∈ F.filter (fun f => τ f ∈ s), f.weight M :=
        Finset.sum_fiberwise_of_maps_to (s := F.filter (fun f => τ f ∈ s)) (t := s) (g := τ)
          (fun f hf => (Finset.mem_filter.1 hf).2) (fun f : HEdge R => f.weight M)
    _ ≤ edsWeight M F :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun f _ _ => weight_nonneg hM f)

theorem sum_image_le {α β : Type*} (s : Finset α) (g : α → β) (f : β → ℚ)
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  rw [Finset.sum_comp (f := f) (g := g)]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  have : 1 ≤ (s.filter (fun x => g x = g a)).card :=
    Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  rw [nsmul_eq_mul]
  have h1 : (1 : ℚ) ≤ ((s.filter (fun x => g x = g a)).card : ℚ) := by exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_right h1 (hf (g a))]

/-- The largest degree of a vertex adjacent to `u`. -/
noncomputable def nbrMax (R : V → V → Prop) [DecidableRel R] (u : V) : ℕ :=
  (Finset.univ.filter (fun y => Adj R u y)).sup (deg R)

/-- The weight of the cheapest edge `lft` or `rgt` attached to `u`. -/
noncomputable def c0 (R : V → V → Prop) [DecidableRel R] (u : V) : ℚ := 1 / (nbrMax R u : ℚ)

/-- What the vertices of `I` pay. -/
noncomputable def pay (R : V → V → Prop) [DecidableRel R] (I : Finset V) : ℚ :=
  (∑ e ∈ Finset.univ.filter (fun e : Edge R => e.1.1 ∈ I), 1 / (deg R e.1.1 : ℚ)) +
    ∑ e ∈ Finset.univ.filter (fun e : Edge R => e.1.2 ∈ I), 1 / (deg R e.1.2 : ℚ)

/-- The vertices that are covered by neither the payments of `I` nor `I`. -/
noncomputable def rest (R : V → V → Prop) [DecidableRel R] (I : Finset V) : Finset V :=
  Finset.univ.filter (fun u => 0 < deg R u ∧ u ∉ I ∧ ∀ y ∈ I, ¬ Adj R u y)

noncomputable def cost (R : V → V → Prop) [DecidableRel R] (I : Finset V) : ℚ :=
  pay R I + ∑ u ∈ rest R I, c0 R u

theorem c0_le {u a : V} (h : Adj R u a) : c0 R u ≤ 1 / (deg R a : ℚ) := by
  have hp : (0 : ℚ) < deg R a := by exact_mod_cast deg_pos_of_adj (a := a) (b := u) (Or.symm h)
  have : deg R a ≤ nbrMax R u :=
    Finset.le_sup (f := deg R) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  exact one_div_le_one_div_of_le hp (by exact_mod_cast this)

theorem lower_spec {M : ℚ} (hM : 0 ≤ M) {F : Finset (HEdge R)} (hF : IsEDS F)
    (hb : ∀ e, HEdge.border e ∉ F) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧ cost R I ≤ edsWeight M F := by
  set I : Finset V := Finset.univ.filter (fun x => Sum.inl x ∉ covered F) with hIdef
  have hmem : ∀ x, x ∈ I ↔ Sum.inl x ∉ covered F := by simp [hIdef]
  obtain ⟨h1, h2, h3⟩ := (reduction_spec F).2 hF
  refine ⟨I, ?_, ?_⟩
  · intro x hx y hy hxy
    exact h1 ⟨(x, y), hxy⟩ ⟨(hmem x).1 hx, (hmem y).1 hy⟩
  · let A : Finset (Edge R) := Finset.univ.filter (fun e => e.1.1 ∈ I)
    let B : Finset (Edge R) := Finset.univ.filter (fun e => e.1.2 ∈ I)
    let C : Finset V := rest R I
    let τ : HEdge R → (Edge R ⊕ Edge R) ⊕ V := fun f =>
      if f.partner ∈ I then
        (match f with
          | .rgt e => Sum.inl (Sum.inl e)
          | .lft e => Sum.inl (Sum.inr e)
          | .border e => Sum.inl (Sum.inl e))
      else Sum.inr f.tgt
    let w : (Edge R ⊕ Edge R) ⊕ V → ℚ :=
      Sum.elim (Sum.elim (fun e => 1 / (deg R e.1.1 : ℚ)) (fun e => 1 / (deg R e.1.2 : ℚ)))
        (c0 R)
    have key := sum_le_weight (M := M) hM (F := F) τ ((A.disjSum B).disjSum C) w ?_
    · have hs : ∑ x ∈ (A.disjSum B).disjSum C, w x = cost R I := by
        rw [Finset.sum_disjSum, Finset.sum_disjSum]
        simp [w, cost, pay, A, B, C, Sum.elim]
      rw [hs] at key
      exact key
    · intro x hx
      rcases x with (e | e) | u
      · have he : e.1.1 ∈ I := by simpa [A] using hx
        refine ⟨HEdge.rgt e, h2 e ((hmem _).1 he), ?_, ?_⟩
        · simp [τ, HEdge.partner, he]
        · simp [w, HEdge.weight]
      · have he : e.1.2 ∈ I := by simpa [B] using hx
        refine ⟨HEdge.lft e, h3 e ((hmem _).1 he), ?_, ?_⟩
        · simp [τ, HEdge.partner, he]
        · simp [w, HEdge.weight]
      · have hu : u ∈ rest R I := by simpa [C] using hx
        simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨hdeg, huI, hnb⟩ := hu
        have hcov : Sum.inl u ∈ covered F := by
          by_contra hc
          exact huI ((hmem u).2 hc)
        obtain ⟨f, hf, hft⟩ := hcov
        have hnbf : ¬ f.IsBorder := by
          intro hbd
          cases f with
          | border e => exact hb e hf
          | lft e => exact hbd
          | rgt e => exact hbd
        have htgt : f.tgt = u := by
          cases f with
          | border e => exact absurd trivial hnbf
          | lft e =>
            simp only [HEdge.touches, Sum.inl.injEq, reduceCtorEq, or_false] at hft
            simpa [HEdge.tgt] using hft.symm
          | rgt e =>
            simp only [HEdge.touches, Sum.inl.injEq, reduceCtorEq, false_or] at hft
            simpa [HEdge.tgt] using hft.symm
        have hadj : Adj R u f.partner := htgt ▸ adj_tgt hnbf
        have hpI : f.partner ∉ I := fun hp => hnb _ hp hadj
        refine ⟨f, hf, ?_, ?_⟩
        · simp [τ, hpI, htgt]
        · rw [weight_eq hnbf]
          exact c0_le hadj

theorem sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℚ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg (fun a _ => hf a)
  linarith

theorem cover_exists {M : ℚ} {u : V} (hu : 0 < deg R u) :
    ∃ f : HEdge R, ¬ f.IsBorder ∧ f.touches (Sum.inl u) ∧ f.weight M = c0 R u := by
  have hne : (Finset.univ.filter (fun y => Adj R u y)).Nonempty := by
    unfold deg at hu
    obtain ⟨e, he⟩ := Finset.card_pos.1 hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with h | h
    · exact ⟨e.1.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (h ▸ e.2)⟩⟩
    · exact ⟨e.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (h ▸ e.2)⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (deg R) hne
  have hnm : nbrMax R u = deg R y :=
    le_antisymm (Finset.sup_le (fun z hz => hmax z hz)) (Finset.le_sup (f := deg R) hy)
  have hadj : Adj R u y := (Finset.mem_filter.1 hy).2
  rcases hadj with h | h
  · exact ⟨HEdge.lft ⟨(u, y), h⟩, by simp [HEdge.IsBorder], Or.inl rfl,
      by simp [HEdge.weight, c0, hnm]⟩
  · exact ⟨HEdge.rgt ⟨(y, u), h⟩, by simp [HEdge.IsBorder], Or.inr rfl,
      by simp [HEdge.weight, c0, hnm]⟩

theorem upper_spec {M : ℚ} (hM : 0 ≤ M) (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧ edsWeight M F ≤ cost R I := by
  have hc : ∀ u ∈ rest R I, ∃ f : HEdge R, ¬ f.IsBorder ∧ f.touches (Sum.inl u) ∧
      f.weight M = c0 R u :=
    fun u hu => cover_exists (Finset.mem_filter.1 hu).2.1
  choose g hg using hc
  let A : Finset (Edge R) := Finset.univ.filter (fun e => e.1.1 ∈ I)
  let B : Finset (Edge R) := Finset.univ.filter (fun e => e.1.2 ∈ I)
  let FA : Finset (HEdge R) := A.image HEdge.rgt
  let FB : Finset (HEdge R) := B.image HEdge.lft
  let FC : Finset (HEdge R) := (rest R I).attach.image (fun u => g u.1 u.2)
  have hFA : ∀ e : Edge R, e.1.1 ∈ I → HEdge.rgt e ∈ FA ∪ FB ∪ FC := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image, FA, A, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inl ⟨e, he, rfl⟩)
  have hFB : ∀ e : Edge R, e.1.2 ∈ I → HEdge.lft e ∈ FA ∪ FB ∪ FC := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image, FB, B, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  have hFC : ∀ u (hu : u ∈ rest R I), g u hu ∈ FA ∪ FB ∪ FC := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_image, FC, Finset.mem_attach, true_and]
    exact Or.inr ⟨⟨u, hu⟩, rfl⟩
  have covU : ∀ u, 0 < deg R u → u ∉ I → ∃ f ∈ FA ∪ FB ∪ FC, f.touches (Sum.inl u) := by
    intro u hdeg huI
    by_cases hn : ∃ y ∈ I, Adj R u y
    · obtain ⟨y, hy, hadj⟩ := hn
      rcases hadj with h | h
      · exact ⟨HEdge.lft ⟨(u, y), h⟩, hFB ⟨(u, y), h⟩ hy, Or.inl rfl⟩
      · exact ⟨HEdge.rgt ⟨(y, u), h⟩, hFA ⟨(y, u), h⟩ hy, Or.inr rfl⟩
    · push Not at hn
      have hu' : u ∈ rest R I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hdeg, huI, hn⟩
      exact ⟨g u hu', hFC u hu', (hg u hu').2.1⟩
  refine ⟨FA ∪ FB ∪ FC, ?_, ?_, ?_⟩
  · intro h
    cases h with
    | border e =>
      by_cases h1 : e.1.1 ∈ I
      · have h2 : e.1.2 ∉ I := fun h2 => hI _ h1 _ h2 e.2
        obtain ⟨f, hf, hft⟩ := covU e.1.2 (deg_pos_of_adj (Or.inr e.2)) h2
        exact ⟨f, hf, _, Or.inr rfl, hft⟩
      · obtain ⟨f, hf, hft⟩ := covU e.1.1 (deg_pos_of_adj (Or.inl e.2)) h1
        exact ⟨f, hf, _, Or.inl rfl, hft⟩
    | lft e =>
      by_cases h1 : e.1.1 ∈ I
      · exact ⟨HEdge.rgt e, hFA e h1, Sum.inr e, Or.inr rfl, Or.inl rfl⟩
      · obtain ⟨f, hf, hft⟩ := covU e.1.1 (deg_pos_of_adj (Or.inl e.2)) h1
        exact ⟨f, hf, _, Or.inl rfl, hft⟩
    | rgt e =>
      by_cases h2 : e.1.2 ∈ I
      · exact ⟨HEdge.lft e, hFB e h2, Sum.inr e, Or.inl rfl, Or.inr rfl⟩
      · obtain ⟨f, hf, hft⟩ := covU e.1.2 (deg_pos_of_adj (Or.inr e.2)) h2
        exact ⟨f, hf, _, Or.inr rfl, hft⟩
  · intro e hb
    simp only [FA, FB, FC, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
      at hb
    rcases hb with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨u, h⟩
    · cases h
    · cases h
    · have := (hg u.1 u.2).1
      rw [h] at this
      exact this trivial
  · have w1 := sum_union_le (FA ∪ FB) FC (fun f => f.weight M) (weight_nonneg hM)
    have w2 := sum_union_le FA FB (fun f => f.weight M) (weight_nonneg hM)
    have w3 := sum_image_le A HEdge.rgt (fun f => f.weight M) (weight_nonneg hM)
    have w4 := sum_image_le B HEdge.lft (fun f => f.weight M) (weight_nonneg hM)
    have w5 := sum_image_le (rest R I).attach (fun u => g u.1 u.2) (fun f => f.weight M)
      (weight_nonneg hM)
    have w6 : ∑ u ∈ (rest R I).attach, (g u.1 u.2).weight M = ∑ u ∈ rest R I, c0 R u := by
      rw [← Finset.sum_attach (rest R I) (c0 R)]
      exact Finset.sum_congr rfl (fun u _ => (hg u.1 u.2).2.2)
    have w3' : ∑ b ∈ FA, b.weight M ≤ ∑ e ∈ A, 1 / (deg R e.1.1 : ℚ) :=
      w3.trans (le_of_eq (Finset.sum_congr rfl (fun e _ => by simp [HEdge.weight])))
    have w4' : ∑ b ∈ FB, b.weight M ≤ ∑ e ∈ B, 1 / (deg R e.1.2 : ℚ) :=
      w4.trans (le_of_eq (Finset.sum_congr rfl (fun e _ => by simp [HEdge.weight])))
    have w5' : ∑ b ∈ FC, b.weight M ≤ ∑ u ∈ rest R I, c0 R u := w5.trans (le_of_eq w6)
    have w1' : edsWeight M (FA ∪ FB ∪ FC) ≤
        ∑ a ∈ FA ∪ FB, a.weight M + ∑ a ∈ FC, a.weight M := w1
    have w2' : ∑ a ∈ FA ∪ FB, a.weight M ≤ ∑ a ∈ FA, a.weight M + ∑ a ∈ FB, a.weight M := w2
    have hcost : cost R I = ∑ e ∈ A, 1 / (deg R e.1.1 : ℚ) + ∑ e ∈ B, 1 / (deg R e.1.2 : ℚ) +
        ∑ u ∈ rest R I, c0 R u := rfl
    rw [hcost]
    linarith

theorem border_weight {M : ℚ} (hM : 0 ≤ M) {F : Finset (HEdge R)} {e : Edge R}
    (hF : HEdge.border e ∈ F) : M ≤ edsWeight M F := by
  have := Finset.single_le_sum (f := fun f : HEdge R => f.weight M)
    (fun f _ => weight_nonneg hM f) hF
  simpa [HEdge.weight, edsWeight] using this

/-- All the edges `lft` and `rgt`. -/
noncomputable def F0 (R : V → V → Prop) : Finset (HEdge R) :=
  Finset.univ.image HEdge.lft ∪ Finset.univ.image HEdge.rgt

theorem F0_isEDS : IsEDS (F0 R) := by
  intro h
  cases h with
  | border e => exact ⟨HEdge.lft e, by simp [F0], Sum.inl e.1.1, Or.inl rfl, Or.inl rfl⟩
  | lft e => exact ⟨HEdge.lft e, by simp [F0], Sum.inl e.1.1, Or.inl rfl, Or.inl rfl⟩
  | rgt e => exact ⟨HEdge.rgt e, by simp [F0], Sum.inr e, Or.inl rfl, Or.inl rfl⟩

theorem optimum_borderless {M : ℚ} (hM : edsWeight M (F0 R) < M) {F : Finset (HEdge R)}
    (hw : edsWeight M F ≤ edsWeight M (F0 R)) (e : Edge R) : HEdge.border e ∉ F := by
  intro hF
  have h0 : 0 ≤ M := by
    by_contra hneg
    push Not at hneg
    have : 0 ≤ edsWeight M (F0 R) := by
      unfold edsWeight F0
      refine Finset.sum_nonneg (fun f hf => ?_)
      simp only [F0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp [HEdge.weight]
    linarith
  have := border_weight h0 hF
  linarith

theorem deg_split (hloop : ∀ x, ¬ R x x) (x : V) :
    (Finset.univ.filter (fun e : Edge R => e.1.1 = x)).card +
      (Finset.univ.filter (fun e : Edge R => e.1.2 = x)).card = deg R x := by
  unfold deg
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro e _ h1 h2
  have := e.2
  rw [h1, h2] at this
  exact hloop x this

theorem pay_eq (hloop : ∀ x, ¬ R x x) (I : Finset V) :
    pay R I = ((I.filter (fun x => 0 < deg R x)).card : ℚ) := by
  unfold pay
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ e : Edge R,
      ((if e.1.1 ∈ I then 1 / (deg R e.1.1 : ℚ) else 0) +
        (if e.1.2 ∈ I then 1 / (deg R e.1.2 : ℚ) else 0)) =
      ∑ x ∈ I, ((if e.1.1 = x then 1 / (deg R x : ℚ) else 0) +
        (if e.1.2 = x then 1 / (deg R x : ℚ) else 0)) := by
    intro e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_comm]
  have h2 : ∀ x ∈ I, ∑ e : Edge R, ((if e.1.1 = x then 1 / (deg R x : ℚ) else 0) +
      (if e.1.2 = x then 1 / (deg R x : ℚ) else 0)) =
      if 0 < deg R x then 1 else 0 := by
    intro x _
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← add_mul, ← Nat.cast_add, deg_split hloop x]
    by_cases hd : 0 < deg R x
    · have : (deg R x : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [hd, this]
    · have h0 : deg R x = 0 := by omega
      simp [h0]
  rw [Finset.sum_congr rfl h2, Finset.sum_boole]

end Cost

end Maryam

end ModCost

section ModPacking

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

end ModPacking

section ModRegular

/-!
# The triangle graph of a regular graph

For a `d`-regular graph the minimum weight of an edge dominating set of the triangle graph is
`(n - ρ) / d`, where `ρ` is the largest size of a 2-packing, and it is at least `n / (d + 1)`. A
2-packing `J` with `ρ ≤ c |J|` gives the ratio `(d + 1 - 1 / c) / d`, and a maximal 2-packing gives
the ratio `d (d + 1) / (d² + 1)`, which is at most `2` and at most `c * (d / (log d)²)` for every
`c > 0` and all sufficiently large `d`.
-/

open scoped Classical

namespace Maryam

section Regular

variable {V : Type*} {R : V → V → Prop} [Fintype V] [DecidableEq V] [DecidableRel R]

/-- A `d`-regular graph without loops and without two edges on the same pair of vertices. -/
structure Regular (d : ℕ) (R : V → V → Prop) [Fintype V] [DecidableEq V] [DecidableRel R] :
    Prop where
  loopless : ∀ x, ¬ R x x
  anti : ∀ x y, R x y → ¬ R y x
  deg_eq : ∀ x, deg R x = d
  pos : 0 < d

theorem card_nb_eq_deg (hl : ∀ x, ¬ R x x) (ha : ∀ x y, R x y → ¬ R y x) (u : V) :
    (nb R u).card = deg R u := by
  set A : Finset (Edge R) := Finset.univ.filter (fun e => e.1.1 = u) with hAd
  set B : Finset (Edge R) := Finset.univ.filter (fun e => e.1.2 = u) with hBd
  have hA : nb R u = A.image (fun e => e.1.2) ∪ B.image (fun e => e.1.1) := by
    ext y
    simp only [mem_nb, Adj, Finset.mem_union, Finset.mem_image, hAd, hBd, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨⟨(u, y), h⟩, rfl, rfl⟩
      · exact Or.inr ⟨⟨(y, u), h⟩, rfl, rfl⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact Or.inl (by rw [← he]; exact e.2)
      · exact Or.inr (by rw [← he]; exact e.2)
  have hdis : Disjoint (A.image (fun e => e.1.2)) (B.image (fun e => e.1.1)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_image, hAd, hBd, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    obtain ⟨e, he, rfl⟩ := hy
    obtain ⟨e', he', he''⟩ := hy'
    have h1 : R u e.1.2 := by rw [← he]; exact e.2
    have h2 : R e.1.2 u := by rw [← he'', ← he']; exact e'.2
    exact ha _ _ h1 h2
  have hinj1 : Set.InjOn (fun e : Edge R => e.1.2) A := by
    intro e he e' he' h
    simp only [Finset.mem_coe, hAd, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact Subtype.ext (Prod.ext (he.trans he'.symm) h)
  have hinj2 : Set.InjOn (fun e : Edge R => e.1.1) B := by
    intro e he e' he' h
    simp only [Finset.mem_coe, hBd, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact Subtype.ext (Prod.ext h (he.trans he'.symm))
  rw [hA, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, hAd, hBd, deg_split hl u]

theorem self_notMem_nb_of (hl : ∀ x, ¬ R x x) (u : V) : u ∉ nb R u := by
  intro h
  rcases mem_nb.1 h with h | h <;> exact hl u h

section Reg

variable {d : ℕ} (hG : Regular d R)
include hG

theorem card_nb_reg (u : V) : (nb R u).card = d :=
  (card_nb_eq_deg hG.loopless hG.anti u).trans (hG.deg_eq u)

theorem nbrMax_eq_reg (u : V) : nbrMax R u = d := by
  obtain ⟨y, hy⟩ : (nb R u).Nonempty :=
    Finset.card_pos.1 (by rw [card_nb_reg hG u]; exact hG.pos)
  apply le_antisymm
  · exact Finset.sup_le (fun z _ => (hG.deg_eq z).le)
  · have := Finset.le_sup (f := deg R)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_nb.1 hy⟩ :
        y ∈ Finset.univ.filter (fun y => Adj R u y))
    rwa [hG.deg_eq y] at this

theorem c0_eq_reg (u : V) : c0 R u = 1 / (d : ℚ) := by
  simp [c0, nbrMax_eq_reg hG u]

theorem cost_eq_reg {I : Finset V} (hI : Indep R I) :
    (d : ℚ) * cost R I =
      (Fintype.card V : ℚ) + ((d : ℚ) - 1) * I.card - (I.biUnion (nb R)).card := by
  have hdis := disjoint_biUnion hI
  have hpos : ∀ x, 0 < deg R x := fun x => by rw [hG.deg_eq]; exact hG.pos
  have hrest : rest R I = (I ∪ I.biUnion (nb R))ᶜ := by
    ext u
    simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_union, Finset.mem_biUnion, mem_nb, not_or, not_exists, not_and]
    constructor
    · rintro ⟨_, huI, hnb⟩
      exact ⟨huI, fun y hy hadj => hnb y hy (adj_symm hadj)⟩
    · rintro ⟨huI, hnb⟩
      exact ⟨hpos u, huI, fun y hy hadj => hnb y hy (adj_symm hadj)⟩
  have h1 : (I ∪ I.biUnion (nb R)).card + (rest R I).card = Fintype.card V := by
    rw [hrest]; exact Finset.card_add_card_compl _
  have h2 := Finset.card_union_of_disjoint hdis
  have h3 : I.card + (I.biUnion (nb R)).card + (rest R I).card = Fintype.card V := by omega
  have h4 : (I.card : ℚ) + (I.biUnion (nb R)).card + (rest R I).card = Fintype.card V := by
    exact_mod_cast h3
  have hpay : pay R I = I.card := by
    rw [pay_eq hG.loopless, Finset.filter_true_of_mem (fun x _ => hpos x)]
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hG.pos.ne'
  have hsum : ∑ u ∈ rest R I, c0 R u = (rest R I).card / d := by
    rw [Finset.sum_congr rfl (fun u _ => c0_eq_reg hG u), Finset.sum_const, nsmul_eq_mul]; ring
  have hm : (d : ℚ) * ((rest R I).card / d) = (rest R I).card := by field_simp
  unfold cost
  rw [hpay, hsum, mul_add, hm]
  linarith

theorem packing_indep_reg {J : Finset V} (hJ : IsPacking R J) : Indep R J := by
  intro x hx y hy hxy
  by_cases h : x = y
  · subst h; exact hG.loopless x hxy
  · have hd := hJ x hx y hy h
    have hy1 : y ∈ closed R y := Finset.mem_insert_self _ _
    have hy2 : y ∈ closed R x := Finset.mem_insert_of_mem (mem_nb.2 (Or.inl hxy))
    exact Finset.disjoint_left.1 hd hy2 hy1

theorem card_nb_union_reg {J : Finset V} (hJ : IsPacking R J) :
    (J.biUnion (nb R)).card = d * J.card := by
  rw [Finset.card_biUnion (fun x hx y hy hxy =>
    Finset.disjoint_of_subset_left (Finset.subset_insert _ _)
      (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) (hJ x hx y hy hxy)))]
  rw [Finset.sum_congr rfl (fun x _ => card_nb_reg hG x), Finset.sum_const, smul_eq_mul, mul_comm]

theorem cost_packing_reg {J : Finset V} (hJ : IsPacking R J) :
    (d : ℚ) * cost R J = (Fintype.card V : ℚ) - J.card := by
  rw [cost_eq_reg hG (packing_indep_reg hG hJ), card_nb_union_reg hG hJ]
  push_cast
  ring

theorem cost_packing_reg' {J : Finset V} (hJ : IsPacking R J) :
    cost R J = ((Fintype.card V : ℚ) - J.card) / d := by
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hG.pos.ne'
  rw [eq_div_iff hd, mul_comm]
  exact cost_packing_reg hG hJ

theorem dp_le_reg {J : Finset V} (hJ : IsPacking R J) :
    (d + 1) * J.card ≤ Fintype.card V := by
  have hdis := disjoint_biUnion (packing_indep_reg hG hJ)
  have := Finset.card_le_univ (J ∪ J.biUnion (nb R))
  rw [Finset.card_union_of_disjoint hdis, card_nb_union_reg hG hJ] at this
  nlinarith

theorem exists_packing_le_reg :
    ∀ (k : ℕ) (I : Finset V), I.card = k → Indep R I →
      ∃ J, IsPacking R J ∧ cost R J ≤ cost R I := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I hk hI
    by_cases hP : IsPacking R I
    · exact ⟨I, hP, le_rfl⟩
    · unfold IsPacking at hP
      push Not at hP
      obtain ⟨x, hx, y, hy, hxy, hnd⟩ := hP
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzx, hzy⟩ := hnd
      have hnadj : ¬ Adj R x y := fun h => h.elim (hI x hx y hy) (hI y hy x hx)
      have hzx' : Adj R x z := by
        rcases mem_closed.1 hzx with h | h
        · subst h
          rcases mem_closed.1 hzy with h' | h'
          · exact absurd h' hxy
          · exact absurd (adj_symm h') hnadj
        · exact h
      have hzy' : Adj R y z := by
        rcases mem_closed.1 hzy with h | h
        · subst h
          rcases mem_closed.1 hzx with h' | h'
          · exact absurd h'.symm hxy
          · exact absurd h' hnadj
        · exact h
      have hI' : Indep R (I.erase x) :=
        fun a ha b hb => hI a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have hcard : (I.erase x).card + 1 = I.card := Finset.card_erase_add_one hx
      have hy' : y ∈ I.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
      have hsub : I.biUnion (nb R) ⊆ (I.erase x).biUnion (nb R) ∪ (nb R x).erase z := by
        intro w hw
        obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.1 hw
        by_cases hax : a = x
        · subst hax
          by_cases hwz : w = z
          · subst hwz
            exact Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨y, hy', mem_nb.2 hzy'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hwz, hwa⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.2 ⟨a, Finset.mem_erase.2 ⟨hax, ha⟩, hwa⟩)
      have herase : ((nb R x).erase z).card + 1 = d := by
        rw [Finset.card_erase_add_one (mem_nb.2 hzx'), card_nb_reg hG x]
      have hg : (I.biUnion (nb R)).card ≤
          ((I.erase x).biUnion (nb R)).card + ((nb R x).erase z).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hlt : (I.erase x).card < k := by omega
      obtain ⟨J, hJ, hc⟩ := ih _ hlt (I.erase x) rfl hI'
      refine ⟨J, hJ, hc.trans ?_⟩
      have e1 := cost_eq_reg hG hI
      have e2 := cost_eq_reg hG hI'
      have c1 : ((I.erase x).card : ℚ) + 1 = I.card := by exact_mod_cast hcard
      have c2 : ((I.biUnion (nb R)).card : ℚ) ≤
          ((I.erase x).biUnion (nb R)).card + ((nb R x).erase z).card := by
        exact_mod_cast hg
      have c3 : (((nb R x).erase z).card : ℚ) + 1 = d := by exact_mod_cast herase
      have hdpos : (0 : ℚ) < d := by exact_mod_cast hG.pos
      have : (d : ℚ) * cost R (I.erase x) ≤ (d : ℚ) * cost R I := by
        rw [e1, e2]
        have : ((d : ℚ) - 1) * (I.erase x).card + ((d : ℚ) - 1) = ((d : ℚ) - 1) * I.card := by
          rw [← c1]; ring
        nlinarith
      exact le_of_mul_le_mul_left this hdpos

theorem pack_le_reg : (d + 1) * pack R ≤ Fintype.card V := by
  obtain ⟨J, hJ, hc⟩ := exists_pack (R := R)
  have := dp_le_reg hG hJ
  rw [hc] at this
  exact this

theorem regular_optimum {M : ℚ} (hM : 0 ≤ M) :
    (∀ F : Finset (HEdge R), IsEDS F → (∀ e, HEdge.border e ∉ F) →
      ((Fintype.card V : ℚ) - pack R) / d ≤ edsWeight M F) ∧
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / d := by
  constructor
  · intro F hF hb
    obtain ⟨I, hI, hc⟩ := lower_spec hM hF hb
    obtain ⟨J, hJ, hcJ⟩ := exists_packing_le_reg hG _ I rfl hI
    have h1 := cost_packing_reg' hG hJ
    have hdpos : (0 : ℚ) < d := by exact_mod_cast hG.pos
    have h2 : (J.card : ℚ) ≤ pack R := by exact_mod_cast le_pack hJ
    have h3 : ((Fintype.card V : ℚ) - pack R) / d ≤ ((Fintype.card V : ℚ) - J.card) / d :=
      div_le_div_of_nonneg_right (by linarith) hdpos.le
    linarith
  · obtain ⟨J, hJ, hcard⟩ := exists_pack (R := R)
    obtain ⟨F, hF, hb, hw⟩ := upper_spec hM J (packing_indep_reg hG hJ)
    refine ⟨F, hF, hb, ?_⟩
    have h1 := cost_packing_reg' hG hJ
    rw [hcard] at h1
    linarith

theorem optimum_ge_reg :
    (Fintype.card V : ℚ) / (d + 1) ≤ ((Fintype.card V : ℚ) - pack R) / d := by
  have h : ((d : ℚ) + 1) * pack R ≤ Fintype.card V := by exact_mod_cast pack_le_reg hG
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hG.pos
  rw [div_le_div_iff₀ (by linarith) hdpos]
  nlinarith

theorem ratio_of_approx_reg {J : Finset V} (hJ : IsPacking R J) {a : ℚ}
    (ha : a ≤ 1) (hJa : a * pack R ≤ J.card) :
    cost R J ≤ ((d : ℚ) + 1 - a) / d * (((Fintype.card V : ℚ) - pack R) / d) := by
  have h1 := cost_packing_reg hG hJ
  have h4 : ((d : ℚ) + 1) * pack R ≤ Fintype.card V := by exact_mod_cast pack_le_reg hG
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hG.pos
  have h5 := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h4)
  have e : ((d : ℚ) + 1 - a) / d * (((Fintype.card V : ℚ) - pack R) / d) =
      ((d + 1 - a) * (Fintype.card V - pack R)) / (d * d) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have : cost R J * (d * d) = d * ((d : ℚ) * cost R J) := by ring
  rw [this, h1]
  nlinarith

theorem regular_optimum_global {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M) :
    (∀ F : Finset (HEdge R), IsEDS F →
      ((Fintype.card V : ℚ) - pack R) / d ≤ edsWeight M F) ∧
    ∃ F : Finset (HEdge R), IsEDS F ∧
      edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / d := by
  obtain ⟨h1, F, hF, _, hw⟩ := regular_optimum hG hM0
  refine ⟨fun F' hF' => ?_, F, hF, hw⟩
  by_cases hb : ∀ e, HEdge.border e ∉ F'
  · exact h1 F' hF' hb
  · push Not at hb
    obtain ⟨e, he⟩ := hb
    have h2 := border_weight hM0 he
    have h3 := h1 (F0 R) F0_isEDS border_free_F0
    linarith

theorem optimum_global_ge_reg {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {F : Finset (HEdge R)} (hF : IsEDS F) :
    (Fintype.card V : ℚ) / (d + 1) ≤ edsWeight M F :=
  (optimum_ge_reg hG).trans ((regular_optimum_global hG hM0 hM).1 F hF)

theorem approx_of_ratio_reg {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M)
    {J : Finset V} (hJ : IsPacking R J) {c : ℚ} (hc : 1 ≤ c) (hJc : (pack R : ℚ) ≤ c * J.card) :
    ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
      ∀ F' : Finset (HEdge R), IsEDS F' →
        edsWeight M F ≤ ((d : ℚ) + 1 - 1 / c) / d * edsWeight M F' := by
  have hc0 : 0 < c := by linarith
  have ha : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
  have hJa : 1 / c * pack R ≤ J.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]; linarith
  obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep_reg hG hJ)
  refine ⟨F, hF, hb, fun F' hF' => ?_⟩
  have h1 := ratio_of_approx_reg hG hJ ha hJa
  have h2 := (regular_optimum_global hG hM0 hM).1 F' hF'
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hG.pos
  have h3 : 0 ≤ ((d : ℚ) + 1 - 1 / c) / d := by
    apply div_nonneg _ hdpos.le
    have : (0 : ℚ) < 1 / c := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left h2 h3
  linarith

theorem card_ball_reg (y : V) : (ball R y).card ≤ d * d + 1 := by
  have hi := Finset.card_insert_le y
    (nb R y ∪ (nb R y).biUnion (fun a => (nb R a).erase y))
  have hu := Finset.card_union_le (nb R y) ((nb R y).biUnion (fun a => (nb R a).erase y))
  have h1 : ((nb R y).biUnion (fun a => (nb R a).erase y)).card ≤ (nb R y).card * (d - 1) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun a ha => ?_)
    rw [Finset.card_erase_of_mem (mem_nb.2 (adj_symm (mem_nb.1 ha))), card_nb_reg hG a]
  have h2 := card_nb_reg hG y
  unfold ball
  rw [h2] at h1
  have hd := hG.pos
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  nlinarith

theorem maximal_card_reg {J : Finset V} (hJ : IsMaximalPacking R J) :
    Fintype.card V ≤ (d * d + 1) * J.card := by
  have hcov : (Finset.univ : Finset V) ⊆ J.biUnion (ball R) := by
    intro v _
    by_cases hv : v ∈ J
    · exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_insert_self _ _⟩
    · obtain ⟨y, hy, hnd⟩ := exists_close hJ hv
      exact Finset.mem_biUnion.2 ⟨y, hy, mem_ball hnd⟩
  have h1 := Finset.card_le_card hcov
  have h2 : (J.biUnion (ball R)).card ≤ J.card * (d * d + 1) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => card_ball_reg hG y)
  rw [Finset.card_univ] at h1
  nlinarith

theorem maximal_ratio_reg {J : Finset V} (hJ : IsMaximalPacking R J) :
    cost R J ≤ ((d : ℚ) * (d + 1) / ((d : ℚ) * d + 1)) *
      (((Fintype.card V : ℚ) - pack R) / d) := by
  have h1 := cost_packing_reg' hG hJ.1
  have h2 : (Fintype.card V : ℚ) ≤ ((d : ℚ) * d + 1) * J.card := by
    exact_mod_cast maximal_card_reg hG hJ
  have h3 := optimum_ge_reg hG
  have hdpos : (0 : ℚ) < d := by exact_mod_cast hG.pos
  have hq : 0 ≤ (d : ℚ) * (d + 1) / ((d : ℚ) * d + 1) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  have h5 : cost R J ≤ ((d : ℚ) * (d + 1) / ((d : ℚ) * d + 1)) *
      ((Fintype.card V : ℚ) / (d + 1)) := by
    have e : ((d : ℚ) * (d + 1) / ((d : ℚ) * d + 1)) * ((Fintype.card V : ℚ) / (d + 1)) =
        (d * Fintype.card V) / ((d : ℚ) * d + 1) := by
      field_simp
    rw [e, h1, div_le_div_iff₀ hdpos (by positivity)]
    nlinarith
  linarith

theorem regular_main_aux {M : ℚ} (hM0 : 0 ≤ M) (hM : edsWeight M (F0 R) < M) :
    ((∀ F : Finset (HEdge R), IsEDS F →
        ((Fintype.card V : ℚ) - pack R) / d ≤ edsWeight M F) ∧
      (∃ F : Finset (HEdge R), IsEDS F ∧
        edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / d) ∧
      (∀ F : Finset (HEdge R), IsEDS F →
        (Fintype.card V : ℚ) / (d + 1) ≤ edsWeight M F)) ∧
    (∀ J : Finset V, IsPacking R J → ∀ c : ℚ, 1 ≤ c → (pack R : ℚ) ≤ c * J.card →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' →
          edsWeight M F ≤ ((d : ℚ) + 1 - 1 / c) / d * edsWeight M F') ∧
    (∀ J : Finset V, IsMaximalPacking R J →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' →
          edsWeight M F ≤ ((d : ℚ) * (d + 1) / ((d : ℚ) * d + 1)) * edsWeight M F') :=
  ⟨⟨(regular_optimum_global hG hM0 hM).1, (regular_optimum_global hG hM0 hM).2,
      fun _ hF => optimum_global_ge_reg hG hM0 hM hF⟩,
    fun _ hJ _ hc hJc => approx_of_ratio_reg hG hM0 hM hJ hc hJc,
    fun J hJ => by
      obtain ⟨F, hF, hb, hw⟩ := upper_spec hM0 J (packing_indep_reg hG hJ.1)
      refine ⟨F, hF, hb, fun F' hF' => ?_⟩
      have h1 := maximal_ratio_reg hG hJ
      have h2 := (regular_optimum_global hG hM0 hM).1 F' hF'
      have hq : 0 ≤ (d : ℚ) * (d + 1) / ((d : ℚ) * d + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h2 hq
      linarith⟩

end Reg

/-- The triangle graph of a `d`-regular graph. -/
theorem regular_main_theorem {d : ℕ} (hG : Regular d R) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : edsWeight M (F0 R) < M) :
    ((∀ F : Finset (HEdge R), IsEDS F →
        ((Fintype.card V : ℚ) - pack R) / d ≤ edsWeight M F) ∧
      (∃ F : Finset (HEdge R), IsEDS F ∧
        edsWeight M F ≤ ((Fintype.card V : ℚ) - pack R) / d) ∧
      (∀ F : Finset (HEdge R), IsEDS F →
        (Fintype.card V : ℚ) / (d + 1) ≤ edsWeight M F)) ∧
    (∀ J : Finset V, IsPacking R J → ∀ c : ℚ, 1 ≤ c → (pack R : ℚ) ≤ c * J.card →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' →
          edsWeight M F ≤ ((d : ℚ) + 1 - 1 / c) / d * edsWeight M F') ∧
    (∀ J : Finset V, IsMaximalPacking R J →
      ∃ F : Finset (HEdge R), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
        ∀ F' : Finset (HEdge R), IsEDS F' →
          edsWeight M F ≤ ((d : ℚ) * (d + 1) / ((d : ℚ) * d + 1)) * edsWeight M F') :=
  regular_main_aux hG hM0 hM

/-- The ratio `d (d + 1) / (d² + 1)` of a maximal 2-packing is at most `2`. -/
theorem maximal_ratio_le_two (d : ℕ) : (d : ℚ) * (d + 1) / ((d : ℚ) * d + 1) ≤ 2 := by
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((d : ℚ) - 1)]

/-- For every `c > 0` the ratio `d (d + 1) / (d² + 1)` is at most `c * (d / (log d)²)` for all
sufficiently large `d`. -/
theorem maximal_ratio_small (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (d : ℝ) * (d + 1) / ((d : ℝ) * d + 1) ≤ c * ((d : ℝ) / Real.log d ^ 2) := by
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
  have hle : (d : ℝ) * (d + 1) / ((d : ℝ) * d + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have h3 : (2 : ℝ) ≤ c * ((d : ℝ) / Real.log d ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    nlinarith
  exact hle.trans h3

/-- A maximal 2-packing of a `d`-regular graph gives an edge dominating set whose weight is at most
`c * (d / (log d)²)` times the minimum, for every `c > 0` and all sufficiently large `d`. -/
theorem regular_corollary (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (S : W → W → Prop) [DecidableRel S]
      {d : ℕ}, d₀ ≤ d → Regular d S → ∀ {M : ℚ}, 0 ≤ M → edsWeight M (F0 S) < M →
      ∀ J : Finset W, IsMaximalPacking S J →
        ∃ F : Finset (HEdge S), IsEDS F ∧ (∀ e, HEdge.border e ∉ F) ∧
          ∀ F' : Finset (HEdge S), IsEDS F' →
            (edsWeight M F : ℝ) ≤ c * ((d : ℝ) / Real.log d ^ 2) * (edsWeight M F' : ℝ) := by
  obtain ⟨d₀, hd₀⟩ := maximal_ratio_small c hc
  refine ⟨d₀, fun W _ _ S _ d hd hG M hM0 hM J hJ => ?_⟩
  have hmain := regular_main_theorem hG hM0 hM
  obtain ⟨F, hF, hb, hr⟩ := hmain.2.2 J hJ
  refine ⟨F, hF, hb, fun F' hF' => ?_⟩
  have h1 : (edsWeight M F : ℝ) ≤ ((d : ℝ) * (d + 1) / ((d : ℝ) * d + 1)) * edsWeight M F' := by
    have h := (Rat.cast_le (K := ℝ)).2 (hr F' hF')
    push_cast at h
    exact h
  have hw : (0 : ℚ) ≤ edsWeight M F' :=
    le_trans (by positivity) (hmain.1.2.2 F' hF')
  have hw' : (0 : ℝ) ≤ (edsWeight M F' : ℝ) := by exact_mod_cast hw
  exact h1.trans (mul_le_mul_of_nonneg_right (hd₀ d hd) hw')

end Regular

end Maryam

end ModRegular

section ModLineGraph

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

end ModLineGraph

section ModMain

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

end ModMain

namespace Maryam.Public

open scoped Classical
open Maryam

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
          r ≤ c₀ * (d / Real.log d ^ 2) → MIMApprox d r → RPEqNP) :=
  Maryam.mim_hardness_theorem c hc

end Maryam.Public
