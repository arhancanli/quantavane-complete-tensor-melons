import QGMelDef

/-! # Three inequalities for `Φ K = 4 f(K) - |K| R(R-1) + R |∂K|` -/

namespace QGMel
open Finset
open scoped Classical
namespace VGraph
variable {R : ℕ} {V : Type} [Fintype V] (G : VGraph R V)

/-- Legs of the bubble `x` matched to a leg outside `K`. -/
noncomputable def out (x : V) (K : Finset V) : Finset (V × Fin (R + 1)) :=
  univ.filter (fun a => a.1 = x ∧ (G.M a).1 ∉ K)

theorem pair {a b : V × Fin (R + 1)} (h : a.1 = b.1) (hab : a ≠ b) : ∃! i, G.T i a = b := by
  obtain ⟨i, hi, hu⟩ := G.τ_pair a.1 a.2 b.2 (fun h' => hab (Prod.ext h h'))
  exact ⟨i, Prod.ext h hi, fun j hj => hu j (congrArg Prod.snd hj)⟩

theorem T_inj {i j : Fin R} {a : V × Fin (R + 1)} (h : G.T i a = G.T j a) : i = j :=
  (G.pair (a := a) (b := G.T i a) rfl (G.T_ne i a).symm).unique rfl h.symm

theorem legs_card (x : V) :
    (univ.filter (fun a : V × Fin (R + 1) => a.1 = x)).card = R + 1 := by
  have : univ.filter (fun a : V × Fin (R + 1) => a.1 = x)
      = ({x} : Finset V) ×ˢ (univ : Finset (Fin (R + 1))) := by
    ext a; rw [mem_filter, mem_product]; simp
  rw [this, card_product]; simp

theorem card_Y_le (U C : Finset V) : (G.Y U C).card ≤ R * (G.cr U C).card := by
  have h : G.Y U C ⊆ (univ : Finset (Fin R)) ×ˢ G.cr U C := by
    intro p hp
    obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hp
    exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
  simpa [card_product] using card_le_card h

theorem card_Y_attach {U C : Finset V} {x : V} (hx : ∀ a ∈ G.cr U C, a.1 = x) :
    (G.Y U C).card + (G.cr U C).card * (G.out x (U ∪ C)).card ≤ R * (G.cr U C).card := by
  set Z : Finset (Fin R × (V × Fin (R + 1))) :=
    univ.filter (fun p => p.2 ∈ G.cr U C ∧ G.T p.1 p.2 ∈ G.out x (U ∪ C)) with hZ
  have hdj : Disjoint (G.Y U C) Z := by
    refine disjoint_left.2 (fun p hp hp' => ?_)
    obtain ⟨-, -, -, h3⟩ := mem_filter.1 hp
    exact (mem_filter.1 (mem_filter.1 hp').2.2).2.2
      (h3 (G.mm (G.tt p)) ((G.face_mm _).trans (G.face_tt p)))
  have hsub : G.Y U C ∪ Z ⊆ (univ : Finset (Fin R)) ×ˢ G.cr U C := by
    intro p hp
    refine mem_product.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_univ _, h1, h2⟩
    · exact (mem_filter.1 hp).2.1
  have hcard : (G.cr U C).card * (G.out x (U ∪ C)).card ≤ Z.card := by
    rw [← card_product]
    refine card_le_card_of_surjOn (fun p => (p.2, G.T p.1 p.2)) ?_
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.1 (mem_coe.1 hab)
    have h1 : a.1 = b.1 := (hx a ha).trans (mem_filter.1 hb).2.1.symm
    have h2 : a ≠ b := by
      rintro rfl
      exact (mem_filter.1 hb).2.2 (mem_union_right _ (mem_filter.1 ha).2.2)
    obtain ⟨i, hi, -⟩ := G.pair h1 h2
    exact ⟨(i, a), mem_coe.2 (mem_filter.2 ⟨mem_univ _, ha, by rw [hi]; exact hb⟩), Prod.ext rfl hi⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdj, card_product, card_univ, Fintype.card_fin] at this
  omega

theorem X_one {U C : Finset V} (hd : Disjoint U C) (h1 : (G.cr U C).card ≤ 1) : G.X U C = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
  have h2 := G.two_le_fiber hd hq
  have h3 : ((G.Y U C).filter (fun p => G.face p = q)).card ≤ (G.cr U C).card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 (mem_filter.1 (mem_coe.1 hp)).1
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
    · exact Prod.ext (G.face_fst ((mem_filter.1 (mem_coe.1 hp)).2.trans
        (mem_filter.1 (mem_coe.1 hp')).2.symm)) h
  omega

/-- The quantity that is bounded by induction. -/
noncomputable def Φ (K : Finset V) : ℤ :=
  4 * (G.f K : ℤ) - K.card * (R * (R - 1)) + R * (G.bd K).card

theorem Φ_union {U C : Finset V} (hd : Disjoint U C) :
    G.Φ (U ∪ C) = G.Φ U + G.Φ C + 4 * (G.X U C).card - 2 * R * (G.cr U C).card := by
  have h1 := G.f_union hd
  have h2 := G.bd_union hd
  have h3 := card_union_of_disjoint hd
  have h2' : ((G.bd (U ∪ C)).card : ℤ) = (G.bd U).card + (G.bd C).card - 2 * (G.cr U C).card := by
    omega
  unfold Φ
  rw [h1, h2', h3]
  push_cast
  ring

theorem Φ_sub {U C : Finset V} (hd : Disjoint U C) : G.Φ (U ∪ C) ≤ G.Φ U + G.Φ C := by
  have h1 : 2 * (G.X U C).card ≤ R * (G.cr U C).card := (G.two_X_le hd).trans (G.card_Y_le U C)
  have h2 : 2 * ((G.X U C).card : ℤ) ≤ R * (G.cr U C).card := by exact_mod_cast h1
  rw [G.Φ_union hd]
  linarith

/-- All edges between `U` and `C` end at the bubble `x` of `U`. -/
theorem Φ_attach {U C : Finset V} (hd : Disjoint U C) {x : V} (hx : ∀ a ∈ G.cr U C, a.1 = x) :
    G.Φ (U ∪ C) ≤ G.Φ U + G.Φ C - 2 * ((G.cr U C).card * (G.out x (U ∪ C)).card) := by
  have h1 := G.two_X_le hd
  have h2 := G.card_Y_attach hx
  have h3 : 2 * (G.X U C).card + (G.cr U C).card * (G.out x (U ∪ C)).card ≤ R * (G.cr U C).card := by
    omega
  have h4 : 2 * ((G.X U C).card : ℤ) + (G.cr U C).card * (G.out x (U ∪ C)).card
      ≤ R * (G.cr U C).card := by exact_mod_cast h3
  rw [G.Φ_union hd]
  linarith

/-- A single edge between `U` and `C`. -/
theorem Φ_one {U C : Finset V} (hd : Disjoint U C) (h1 : (G.cr U C).card = 1) :
    G.Φ (U ∪ C) = G.Φ U + G.Φ C - 2 * R := by
  rw [G.Φ_union hd, G.X_one hd h1.le, h1]
  simp

theorem loops_card (x : V) : (G.cr {x} {x}).card + (G.bd {x}).card = R + 1 := by
  refine Eq.trans ?_ (legs_card (R := R) x)
  simp only [bd, cr, card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  by_cases h1 : a.1 = x <;> by_cases h2 : (G.M a).1 = x <;> simp [h1, h2]

/-- Faces that stay in one bubble (they only use loops). -/
theorem four_f_single (x : V) : 4 * G.f {x} ≤ (G.cr {x} {x}).card * (G.cr {x} {x}).card := by
  set L := G.cr {x} {x} with hL
  set P : Finset (Fin R × (V × Fin (R + 1))) := univ.filter (fun p => G.inF {x} (G.face p)) with hP
  set E := P.filter (fun p => G.T p.1 p.2 = G.M p.2) with hE
  have hPm : ∀ p, p ∈ P ↔ G.inF {x} (G.face p) := fun p => by simp [hP]
  have hPL : ∀ p ∈ P, p.2 ∈ L ∧ G.T p.1 p.2 ∈ L := by
    intro p hp
    rw [hPm] at hp
    exact ⟨mem_filter.2 ⟨mem_univ _, hp p rfl, hp _ (G.face_mm p)⟩,
      mem_filter.2 ⟨mem_univ _, hp (G.tt p) (G.face_tt p),
        hp (G.mm (G.tt p)) ((G.face_mm _).trans (G.face_tt p))⟩⟩
  have h1 : P.card ≤ L.card * L.card - L.card := by
    rw [← offDiag_card]
    refine card_le_card_of_injOn (fun p => (p.2, G.T p.1 p.2)) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · have := hPL p (mem_coe.1 hp)
      exact mem_coe.2 (mem_offDiag.2 ⟨this.1, this.2, (G.T_ne _ _).symm⟩)
    · obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := p'
      have h2 : a = b := congrArg Prod.fst h
      subst h2
      exact Prod.ext (G.T_inj (congrArg Prod.snd h)) rfl
  have h2 : E.card ≤ L.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · exact mem_coe.2 (hPL p (mem_filter.1 (mem_coe.1 hp)).1).1
    · obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := p'
      have h2 : a = b := h
      subst h2
      exact Prod.ext (G.T_inj ((mem_filter.1 (mem_coe.1 hp)).2.trans
        (mem_filter.1 (mem_coe.1 hp')).2.symm)) rfl
  have h3 : 4 * G.f {x} ≤ P.card + E.card := by
    have e1 : P.card = ∑ q ∈ univ.filter (fun q : G.AFace => G.inF {x} q),
        (P.filter (fun p => G.face p = q)).card :=
      card_eq_sum_card_fiberwise (f := G.face) (fun p hp =>
        mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hPm p).1 (mem_coe.1 hp)⟩))
    have e2 : E.card = ∑ q ∈ univ.filter (fun q : G.AFace => G.inF {x} q),
        (E.filter (fun p => G.face p = q)).card :=
      card_eq_sum_card_fiberwise (f := G.face) (fun p hp =>
        mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hPm p).1 (mem_filter.1 (mem_coe.1 hp)).1⟩))
    have e0 : 4 * G.f {x} = ∑ _q ∈ univ.filter (fun q : G.AFace => G.inF {x} q), 4 := by
      rw [sum_const_nat (fun _ _ => rfl), mul_comm]; rfl
    rw [e0, e1, e2, ← sum_add_distrib]
    refine sum_le_sum (fun q hq => ?_)
    have hq := (mem_filter.1 hq).2
    obtain ⟨p, hp⟩ := G.face_surj q
    have m1 : ∀ p', G.face p' = q → p' ∈ P.filter (fun p => G.face p = q) := fun p' h =>
      mem_filter.2 ⟨(hPm p').2 (h ▸ hq), h⟩
    by_cases hc : G.T p.1 p.2 = G.M p.2
    · have c1 : 1 < (E.filter (fun p => G.face p = q)).card := by
        refine one_lt_card.2 ⟨p, ?_, G.mm p, ?_, (G.mm_ne p).symm⟩
        · exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 (m1 p hp)).1, hc⟩, hp⟩
        · have h := (G.face_mm p).trans hp
          refine mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 (m1 _ h)).1, ?_⟩, h⟩
          show G.T p.1 (G.M p.2) = G.M (G.M p.2)
          rw [G.M_invol, ← hc, G.T_T]
      have c2 : (E.filter (fun p => G.face p = q)).card ≤ (P.filter (fun p => G.face p = q)).card :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      omega
    · have c1 : 2 < (P.filter (fun p => G.face p = q)).card := by
        refine two_lt_card.2 ⟨p, m1 p hp, G.mm p, m1 _ ((G.face_mm p).trans hp), G.tt p,
          m1 _ ((G.face_tt p).trans hp), (G.mm_ne p).symm, (G.tt_ne p).symm, fun h => hc ?_⟩
        exact (congrArg Prod.snd h).symm
      have c2 : Even (P.filter (fun p => G.face p = q)).card := by
        refine even_of_invol G.tt _ (fun p' hp' => ?_) (fun p _ => G.tt_ne p) (fun p _ => G.tt_tt p)
        exact m1 _ ((G.face_tt p').trans (mem_filter.1 hp').2)
      obtain ⟨k, hk⟩ := c2
      omega
  have h4 : L.card ≤ L.card * L.card := Nat.le_mul_self _
  omega

theorem Φ_single (x : V) :
    G.Φ {x} ≤ 2 * R - (R + 1 - (G.bd {x}).card) * ((G.bd {x}).card - 1) := by
  have h1 := G.loops_card x
  have h2 : (4 * (G.f {x} : ℤ)) ≤ (G.cr {x} {x}).card * (G.cr {x} {x}).card := by
    exact_mod_cast G.four_f_single x
  have h3 : ((G.cr {x} {x}).card : ℤ) = R + 1 - (G.bd {x}).card := by omega
  rw [h3] at h2
  unfold Φ
  rw [card_singleton]
  push_cast
  linarith

theorem even_bd (hR : 0 < R) (K : Finset V) : Even (G.bd K).card := by
  have e1 : Even (univ.filter (fun a : V × Fin (R + 1) => a.1 ∈ K)).card :=
    even_of_invol (G.T ⟨0, hR⟩) _ (fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)
      (fun a _ => G.T_ne _ a) (fun a _ => G.T_T _ a)
  have e2 : Even (G.cr K K).card := by
    refine even_of_invol G.M _ (fun a ha => ?_) (fun a _ => G.M_ne a) (fun a _ => G.M_invol a)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_univ _, h2, by rw [G.M_invol]; exact h1⟩
  have e3 : (univ.filter (fun a : V × Fin (R + 1) => a.1 ∈ K)).card
      = (G.cr K K).card + (G.bd K).card := by
    simp only [bd, cr, card_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ => ?_)
    by_cases h1 : a.1 ∈ K <;> by_cases h2 : (G.M a).1 ∈ K <;> simp [h1, h2]
  rw [e3] at e1
  exact (Nat.even_add.1 e1).1 e2

end VGraph
end QGMel
