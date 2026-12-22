import QGMelPhi
import Mathlib.Data.Finset.Max

/-! # The bound: a connected vacuum graph has at most `R + v R(R-1)/4` faces -/

namespace QGMel
open Finset
open scoped Classical
namespace VGraph
variable {R : ℕ} {V : Type} [Fintype V] (G : VGraph R V)

/-- `K` is a connected, non-empty set of bubbles, said with cuts. -/
def Con (K : Finset V) : Prop :=
  K.Nonempty ∧ ∀ A ⊆ K, A.Nonempty → A ≠ K → ∃ a, a.1 ∈ A ∧ (G.M a).1 ∈ K ∧ (G.M a).1 ∉ A

theorem con_singleton (x : V) : G.Con {x} := by
  refine ⟨singleton_nonempty x, fun A hA hne hA' => ?_⟩
  rcases subset_singleton_iff.1 hA with h | h
  · exact absurd h hne.ne_empty
  · exact absurd h hA'

theorem con_union {A B : Finset V} (hA : G.Con A) (hB : G.Con B)
    (h : ∃ a, a.1 ∈ A ∧ (G.M a).1 ∈ B) : G.Con (A ∪ B) := by
  refine ⟨hA.1.mono subset_union_left, fun S hS hne hS' => ?_⟩
  by_cases h1 : (S ∩ A).Nonempty ∧ S ∩ A ≠ A
  · obtain ⟨a, h2, h3, h4⟩ := hA.2 _ inter_subset_right h1.1 h1.2
    exact ⟨a, (mem_inter.1 h2).1, mem_union_left _ h3, fun h => h4 (mem_inter.2 ⟨h, h3⟩)⟩
  by_cases h2 : (S ∩ B).Nonempty ∧ S ∩ B ≠ B
  · obtain ⟨a, h3, h4, h5⟩ := hB.2 _ inter_subset_right h2.1 h2.2
    exact ⟨a, (mem_inter.1 h3).1, mem_union_right _ h4, fun h => h5 (mem_inter.2 ⟨h, h4⟩)⟩
  obtain ⟨a, haA, haB⟩ := h
  have hSS : ∀ s ∈ S, s ∈ A ∨ s ∈ B := fun s hs => mem_union.1 (hS hs)
  have k1 : S ∩ A = ∅ ∨ A ⊆ S := by
    by_cases h3 : (S ∩ A).Nonempty
    · right
      have : S ∩ A = A := by by_contra h4; exact h1 ⟨h3, h4⟩
      exact inter_eq_right.1 this
    · left; exact not_nonempty_iff_eq_empty.1 h3
  have k2 : S ∩ B = ∅ ∨ B ⊆ S := by
    by_cases h3 : (S ∩ B).Nonempty
    · right
      have : S ∩ B = B := by by_contra h4; exact h2 ⟨h3, h4⟩
      exact inter_eq_right.1 this
    · left; exact not_nonempty_iff_eq_empty.1 h3
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exfalso
    obtain ⟨s, hs⟩ := hne
    rcases hSS s hs with h | h
    · exact notMem_empty s (k1 ▸ mem_inter.2 ⟨hs, h⟩)
    · exact notMem_empty s (k2 ▸ mem_inter.2 ⟨hs, h⟩)
  · refine ⟨G.M a, k2 haB, ?_, ?_⟩ <;> rw [G.M_invol]
    · exact mem_union_left _ haA
    · exact fun h => notMem_empty a.1 (k1 ▸ mem_inter.2 ⟨h, haA⟩)
  · exact ⟨a, k1 haA, mem_union_right _ haB, fun h => notMem_empty (G.M a).1 (k2 ▸ mem_inter.2 ⟨h, haB⟩)⟩
  · exact absurd (Subset.antisymm hS (union_subset k1 k2)) hS'

/-- A component of `W`. -/
theorem con_comp {W : Finset V} (hW : W.Nonempty) :
    ∃ C ⊆ W, G.Con C ∧ ∀ a, a.1 ∈ C → (G.M a).1 ∈ W → (G.M a).1 ∈ C := by
  obtain ⟨w, hw⟩ := hW
  obtain ⟨C, hC, hmax⟩ := exists_max_image (W.powerset.filter G.Con) card
    ⟨{w}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hw), G.con_singleton w⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hC
  rw [mem_powerset] at h1
  refine ⟨C, h1, h2, fun a ha haW => ?_⟩
  by_contra hn
  have h3 := hmax (C ∪ {(G.M a).1}) (mem_filter.2 ⟨mem_powerset.2
    (union_subset h1 (singleton_subset_iff.2 haW)),
    G.con_union h2 (G.con_singleton _) ⟨a, ha, mem_singleton_self _⟩⟩)
  rw [card_union_of_disjoint (disjoint_singleton_right.2 hn), card_singleton] at h3
  omega

theorem con_univ (hc : G.Connected) : G.Con univ := by
  obtain ⟨⟨x⟩, h⟩ := hc
  refine ⟨⟨x, mem_univ x⟩, fun A _ hne hA => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨y, hy⟩ := hne
  refine hA (eq_univ_iff_forall.2 (fun z => ?_))
  have := h y z
  induction this with
  | refl => exact hy
  | tail _ h1 ih =>
    obtain ⟨a, ha, hb⟩ := h1
    exact hb ▸ hno a (ha ▸ ih) (mem_univ _)

theorem bd_nonempty (hc : G.Con univ) {K : Finset V} (h1 : K.Nonempty) (h2 : K ≠ univ) :
    0 < (G.bd K).card := by
  obtain ⟨a, ha, -, hb⟩ := hc.2 K (subset_univ K) h1 h2
  exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, ha, hb⟩⟩

theorem out_le (x : V) (K : Finset V) : (G.out x K).card ≤ R + 1 := by
  refine le_trans (card_le_card (fun a ha => ?_)) (legs_card (R := R) x).le
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩

theorem hang_bd {x : V} {W : Finset V} (hang : ∀ a, a.1 ∈ W → (G.M a).1 ∈ insert x W) :
    G.bd (insert x W) = G.out x (insert x W) := by
  ext a
  simp only [bd, out, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    rcases mem_insert.1 h1 with h | h
    · exact ⟨h, h2⟩
    · exact absurd (hang a h) h2
  · rintro ⟨h1, h2⟩
    exact ⟨mem_insert.2 (Or.inl h1), h2⟩

/-- One bubble `x` with pieces `W` that hang on it. -/
theorem hang_bound (hR : 0 < R) (hc : G.Con univ) (x : V) (N : ℕ)
    (hT : ∀ C : Finset V, C.card ≤ N → G.Con C → C ≠ univ → G.Φ C ≤ 2 * R) (W : Finset V)
    (hWN : W.card ≤ N) (hxW : x ∉ W) (hang : ∀ a, a.1 ∈ W → (G.M a).1 ∈ insert x W)
    (hb : 1 ≤ (G.bd (insert x W)).card) :
    G.Φ (insert x W) ≤ 2 * R - (R + 1 - (G.bd (insert x W)).card) * ((G.bd (insert x W)).card - 1) := by
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hne
    · rw [insert_empty_eq]; exact G.Φ_single x
    obtain ⟨C, hCW, hCc, hC⟩ := G.con_comp hne
    have hxC : x ∉ C := fun h => hxW (hCW h)
    have hC' : ∀ a, a.1 ∈ W → (G.M a).1 ∈ C → a.1 ∈ C := fun a h1 h2 => by
      have := hC (G.M a) h2
      rw [G.M_invol] at this
      exact this h1
    set U := insert x (W \ C) with hU
    have hUW : insert x W = U ∪ C := by
      ext y
      by_cases h : y ∈ C
      · simp [hU, h, hCW h]
      · simp [hU, h]
    have hd : Disjoint U C := by
      refine disjoint_left.2 (fun y hy hyC => ?_)
      rcases mem_insert.1 hy with rfl | hy
      · exact hxC hyC
      · exact (mem_sdiff.1 hy).2 hyC
    have hcrx : ∀ a ∈ G.cr U C, a.1 = x := by
      intro a ha
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
      rcases mem_insert.1 h1 with h | h
      · exact h
      · exact absurd (hC' a (mem_sdiff.1 h).1 h2) (mem_sdiff.1 h).2
    have hang' : ∀ a, a.1 ∈ W \ C → (G.M a).1 ∈ U := by
      intro a ha
      obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
      rcases mem_insert.1 (hang a h1) with h | h
      · exact mem_insert.2 (Or.inl h)
      · exact mem_insert.2 (Or.inr (mem_sdiff.2 ⟨h, fun h3 => h2 (hC' a h1 h3)⟩))
    have hbC : G.bd C = G.cr C U := by
      ext a
      simp only [bd, cr, mem_filter, mem_univ, true_and]
      refine and_congr_right (fun h1 => ⟨fun h2 => ?_, fun h2 h3 => disjoint_left.1 hd h2 h3⟩)
      have := hang a (hCW h1)
      rw [hUW] at this
      exact (mem_union.1 this).resolve_right h2
    have hbC' : (G.bd C).card = (G.cr U C).card := by rw [hbC, G.card_cr_comm]
    have hbU := G.bd_union hd
    have hCu : C ≠ univ := fun h => hxC (h ▸ mem_univ x)
    have hd1 := G.bd_nonempty hc hCc.1 hCu
    obtain ⟨k, hk⟩ := G.even_bd hR C
    have hUle : (G.bd U).card ≤ R + 1 := by
      rw [hU, G.hang_bd hang']; exact G.out_le _ _
    have hout : G.bd (insert x W) = G.out x (U ∪ C) := by rw [G.hang_bd hang, hUW]
    have hlt : W \ C ⊂ W := sdiff_ssubset hCW hCc.1
    have i1 := ih (W \ C) hlt ((card_le_card hlt.subset).trans hWN)
      (fun h => hxW (mem_sdiff.1 h).1) hang' (by rw [← hU]; omega)
    have i2 := hT C ((card_le_card hCW).trans hWN) hCc hCu
    have i3 := G.Φ_attach hd hcrx
    rw [← hout, ← hUW] at i3
    rw [← hU] at i1
    rw [← hUW] at hbU
    have e1 : ((G.bd U).card : ℤ) = (G.bd (insert x W)).card + (G.cr U C).card := by omega
    rw [e1] at i1
    have j1 : (0 : ℤ) ≤ (G.cr U C).card - 2 := by omega
    have j2 : (0 : ℤ) ≤ R - (G.cr U C).card := by omega
    have j3 := mul_nonneg j1 j2
    linarith

/-- A bubble `x` of `K` with an edge that leaves `K`, and a component `D` of `K - x`, such that the rest of
`K - x` hangs on `x`. -/
theorem best (hc : G.Con univ) {K : Finset V} (hK : G.Con K) (hKu : K ≠ univ) (h2 : 1 < K.card) :
    ∃ x D, x ∈ K ∧ x ∉ D ∧ D ⊆ K ∧ G.Con D ∧ (∃ a, a.1 = x ∧ (G.M a).1 ∉ K) ∧
      (∃ a, a.1 ∈ D ∧ (G.M a).1 = x) ∧
      ∀ a, a.1 ∈ K.erase x \ D → (G.M a).1 ∈ insert x (K.erase x \ D) := by
  obtain ⟨a0, ha0, -, hb0⟩ := hc.2 K (subset_univ K) hK.1 hKu
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ K, y ≠ a0.1 := exists_mem_ne h2 _
  set Ps : Finset (V × Finset V) := univ.filter (fun p => p.1 ∈ K ∧ p.1 ∉ p.2 ∧ p.2 ⊆ K ∧
    G.Con p.2 ∧ ∃ a, a.1 = p.1 ∧ (G.M a).1 ∉ K) with hPs
  obtain ⟨⟨x, D⟩, hxD, hmax⟩ := exists_max_image Ps (fun p => p.2.card)
    ⟨(a0.1, {y}), mem_filter.2 ⟨mem_univ _, ha0, fun h => hyx (mem_singleton.1 h).symm,
      singleton_subset_iff.2 hy, G.con_singleton y, a0, rfl, hb0⟩⟩
  obtain ⟨-, hxK, hxD, hDK, hD, a1, ha1, hb1⟩ := mem_filter.1 hxD
  dsimp only at hxK hxD hDK hD ha1 hb1 hmax
  have hmax' : ∀ x' D', x' ∈ K → x' ∉ D' → D' ⊆ K → G.Con D' →
      (∃ a, a.1 = x' ∧ (G.M a).1 ∉ K) → D'.card ≤ D.card := fun x' D' h1 h2 h3 h4 h5 =>
    hmax (x', D') (mem_filter.2 ⟨mem_univ _, h1, h2, h3, h4, h5⟩)
  -- edges from `D` to the rest of `K` go to `x`
  have hno : ∀ a, a.1 ∈ D → (G.M a).1 ∈ K → (G.M a).1 ∉ D → (G.M a).1 = x := by
    intro a h1 h2 h3
    by_contra h4
    have h5 := hmax' x (D ∪ {(G.M a).1}) hxK
      (fun h => (mem_union.1 h).elim hxD (fun h => h4 (mem_singleton.1 h).symm))
      (union_subset hDK (singleton_subset_iff.2 h2))
      (G.con_union hD (G.con_singleton _) ⟨a, h1, mem_singleton_self _⟩) ⟨a1, ha1, hb1⟩
    rw [card_union_of_disjoint (disjoint_singleton_right.2 h3), card_singleton] at h5
    omega
  have hDne : D ≠ K := fun h => hxD (h ▸ hxK)
  obtain ⟨a2, ha2, hb2, hb2'⟩ := hK.2 D hDK hD.1 hDne
  have hb2x := hno a2 ha2 hb2 hb2'
  set W := K.erase x \ D with hW
  have hmW : ∀ y, y ∈ W ↔ y ∈ K ∧ y ≠ x ∧ y ∉ D := fun y => by
    simp only [hW, mem_sdiff, mem_erase]; tauto
  have hWD : ∀ a, a.1 ∈ W → (G.M a).1 ∉ D := by
    intro a h1 h2
    have h3 := (hmW _).1 h1
    have := hno (G.M a) h2 (by rw [G.M_invol]; exact h3.1) (by rw [G.M_invol]; exact h3.2.2)
    rw [G.M_invol] at this
    exact h3.2.1 this
  have hang : ∀ a, a.1 ∈ W → (G.M a).1 ∈ insert x W := by
    intro a h1
    have h3 := (hmW _).1 h1
    have h4 : (G.M a).1 ∈ K := by
      by_contra h4
      have h5 := hmax' a.1 (D ∪ {x}) h3.1
        (fun h => (mem_union.1 h).elim h3.2.2 (fun h => h3.2.1 (mem_singleton.1 h)))
        (union_subset hDK (singleton_subset_iff.2 hxK))
        (G.con_union hD (G.con_singleton _) ⟨a2, ha2, mem_singleton.2 hb2x⟩) ⟨a, rfl, h4⟩
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hxD), card_singleton] at h5
      omega
    by_cases h5 : (G.M a).1 = x
    · exact mem_insert.2 (Or.inl h5)
    · exact mem_insert.2 (Or.inr ((hmW _).2 ⟨h4, h5, hWD a h1⟩))
  exact ⟨x, D, hxK, hxD, hDK, hD, ⟨a1, ha1, hb1⟩, ⟨a2, ha2, hb2x⟩, hang⟩

/-- **Every connected proper part `K` has `Φ K ≤ 2R`.** -/
theorem part_bound (hR : 0 < R) (hc : G.Con univ) (N : ℕ) :
    ∀ K : Finset V, K.card ≤ N → G.Con K → K ≠ univ → G.Φ K ≤ 2 * R := by
  induction N with
  | zero => intro K h1 h2; exact absurd (card_eq_zero.1 (Nat.le_zero.1 h1)) h2.1.ne_empty
  | succ N ihN =>
    intro K hKN hK hKu
    rcases Nat.lt_or_ge 1 K.card with hK2 | hK1
    swap
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm hK1 (card_pos.2 hK.1))
      have h1 := G.Φ_single x
      have h2 := G.bd_nonempty hc hK.1 hKu
      have h3 := G.loops_card x
      have h4 : (0 : ℤ) ≤ (G.bd {x}).card - 1 := by omega
      have h5 : (0 : ℤ) ≤ R + 1 - (G.bd {x}).card := by omega
      have := mul_nonneg h5 h4
      linarith
    obtain ⟨x, D, hxK, hxD, hDK, hD, ⟨a1, ha1, hb1⟩, ⟨a2, ha2, hb2x⟩, hang⟩ := G.best hc hK hKu hK2
    set W := K.erase x \ D with hW
    set U := insert x W with hU
    have hmW : ∀ y, y ∈ W ↔ y ∈ K ∧ y ≠ x ∧ y ∉ D := fun y => by
      simp only [hW, mem_sdiff, mem_erase]; tauto
    have hUK : U ∪ D = K := by
      ext y
      simp only [hU, mem_union, mem_insert, hmW]
      by_cases h1 : y = x
      · simp [h1, hxK]
      · by_cases h2 : y ∈ D
        · simp [h2, hDK h2]
        · simp [h1, h2]
    have hd : Disjoint U D := by
      refine disjoint_left.2 (fun y hy hyD => ?_)
      rcases mem_insert.1 hy with rfl | hy
      · exact hxD hyD
      · exact ((hmW y).1 hy).2.2 hyD
    have hWD : ∀ a, a.1 ∈ W → (G.M a).1 ∉ D := by
      intro a h1 h2
      exact disjoint_left.1 hd (hang a h1) h2
    have hcrx : ∀ a ∈ G.cr U D, a.1 = x := by
      intro a ha
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
      rcases mem_insert.1 h1 with h | h
      · exact h
      · exact absurd h2 (hWD a h)
    have hA : 1 ≤ (G.cr U D).card := card_pos.2 ⟨G.M a2, mem_filter.2 ⟨mem_univ _,
      by rw [hb2x]; exact mem_insert_self _ _, by rw [G.M_invol]; exact ha2⟩⟩
    have hB : 1 ≤ (G.out x (U ∪ D)).card := card_pos.2 ⟨a1, mem_filter.2 ⟨mem_univ _, ha1,
      by rw [hUK]; exact hb1⟩⟩
    have hbU : (G.bd U).card = (G.cr U D).card + (G.out x (U ∪ D)).card := by
      rw [hU, G.hang_bd hang, ← hU, ← card_union_of_disjoint]
      · congr 1
        ext a
        simp only [out, mem_filter, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h3 : (G.M a).1 ∈ D
          · exact Or.inl (mem_filter.2 ⟨mem_univ _, h1 ▸ mem_insert_self _ _, h3⟩)
          · exact Or.inr ⟨h1, fun h => h.elim h2 h3⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact ⟨hcrx a h, fun h2 => disjoint_left.1 hd h2 (mem_filter.1 h).2.2⟩
          · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · refine disjoint_left.2 (fun a h1 h2 => ?_)
        exact (mem_filter.1 h2).2.2 (mem_union_right _ (mem_filter.1 h1).2.2)
    have hWc : W.card ≤ N := by
      have h1 : W ⊆ K.erase x := sdiff_subset
      have h2 := card_le_card h1
      rw [card_erase_of_mem hxK] at h2
      omega
    have hDc : D.card ≤ N := by
      have h1 : D ⊆ K.erase x := fun y hy => mem_erase.2 ⟨fun h => hxD (h ▸ hy), hDK hy⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem hxK] at h2
      omega
    have i1 := G.hang_bound hR hc x N ihN W hWc (fun h => ((hmW x).1 h).2.1 rfl) hang
      (by rw [← hU]; omega)
    have i2 := ihN D hDc hD (fun h => hxD (h ▸ mem_univ x))
    have hUle : (G.bd U).card ≤ R + 1 := by
      rw [hU, G.hang_bd hang]; exact G.out_le _ _
    rw [← hU, hbU] at i1
    push_cast at i1
    have k0 : (0 : ℤ) ≤ (G.cr U D).card - 1 := by omega
    have k1 : (0 : ℤ) ≤ (G.out x (U ∪ D)).card - 1 := by omega
    have k2 : (0 : ℤ) ≤ R + 1 - ((G.cr U D).card + (G.out x (U ∪ D)).card) := by omega
    by_cases h1 : (G.cr U D).card = 1
    · have i3 := G.Φ_one hd h1
      rw [hUK] at i3
      rw [i3]
      have k3 : (0 : ℤ) ≤ (G.cr U D).card + (G.out x (U ∪ D)).card - 1 := by omega
      have := mul_nonneg k2 k3
      linarith
    · have i3 := G.Φ_attach hd hcrx
      have k3 : (0 : ℤ) ≤ (G.cr U D).card + (G.out x (U ∪ D)).card - 3 := by omega
      have k4 := mul_nonneg k2 k3
      have k5 := mul_nonneg k0 k1
      rw [hUK] at i3 k1 k2 k3 k4 k5 i1
      linarith

end VGraph
end QGMel
