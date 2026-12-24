module

public import Maryam.Packing

@[expose] public section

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
