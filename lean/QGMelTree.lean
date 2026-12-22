import QGMelEq

/-! # At the bound, with three bubbles or more, two bubbles are joined by exactly `R` edges -/

namespace QGMel
open Finset
open scoped Classical
namespace VGraph
variable {R : ℕ} {V : Type} [Fintype V] (G : VGraph R V)

/-- Parts built one bubble at a time, each new bubble having one edge to the part. -/
inductive Tr : Finset V → Prop
  | one (x : V) : Tr {x}
  | add {A : Finset V} {z : V} : Tr A → z ∉ A → (G.cr {z} A).card = 1 → G.Con ({z} ∪ A)ᶜ → Tr ({z} ∪ A)

theorem bd_eq_cr (K : Finset V) : G.bd K = G.cr K Kᶜ := by
  ext a; simp [bd, cr]

theorem cr_self (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) (x : V) :
    (G.cr {x} {x}).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
  exact (G.eq_no_cut hR hc hE x).2 a (mem_singleton.1 h1) (mem_singleton.1 h2)

theorem tr_props (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) {A : Finset V} (h : G.Tr A) :
    G.Con A ∧ G.Con Aᶜ ∧ R + 1 ≤ (G.bd A).card ∧ (A.card = 1 ∨ R + 2 ≤ (G.bd A).card) := by
  have hs : ∀ x, (G.bd {x}).card = R + 1 := fun x => by
    have := G.loops_card x
    have := G.cr_self hR hc hE x
    omega
  induction h with
  | one x => exact ⟨G.con_singleton x, (G.eq_no_cut hR hc hE x).1, (hs x).ge, Or.inl (card_singleton x)⟩
  | @add A z hA hz h1 h2 ih =>
    obtain ⟨i1, i2, i3, -⟩ := ih
    have h3 := G.bd_union (disjoint_singleton_left.2 hz)
    have h4 := hs z
    refine ⟨G.con_union (G.con_singleton z) i1 (G.cr_pos (by omega)), h2, by omega, Or.inr (by omega)⟩

theorem pair_of_tree (hR : 3 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) {A : Finset V} (h : G.Tr A) :
    ∀ z, z ∉ A → (G.cr {z} A).card = R → G.Con ({z} ∪ A)ᶜ → ∃ y, y ≠ z ∧ (G.cr {z} {y}).card = R := by
  have hR2 : 2 ≤ R := by omega
  induction h with
  | one x => exact fun z hz h _ => ⟨x, fun h' => hz (mem_singleton.2 h'.symm), h⟩
  | @add A y hA hy h1 _ ih =>
    intro z hz h hD
    obtain ⟨i1, i2, i3, -⟩ := G.tr_props hR2 hc hE hA
    rw [mem_union, mem_singleton, not_or] at hz
    obtain ⟨hzy, hzA⟩ := hz
    set D := ({z} ∪ ({y} ∪ A))ᶜ with hDdef
    have mD : ∀ w, w ∈ D ↔ w ≠ z ∧ w ≠ y ∧ w ∉ A := fun w => by
      simp only [hDdef, mem_compl, mem_union, mem_singleton, not_or, ne_eq]
    have hs : (G.cr {z} ({y} ∪ A)).card = (G.cr {z} {y}).card + (G.cr {z} A).card :=
      G.cr_union_right _ (disjoint_singleton_left.2 hy)
    by_cases hμ : (G.cr {z} {y}).card = R
    · exact ⟨y, fun h => hzy h.symm, hμ⟩
    have dzD : Disjoint ({z} : Finset V) D := disjoint_singleton_left.2 (fun h => ((mD z).1 h).1 rfl)
    have dyD : Disjoint ({y} : Finset V) D := disjoint_singleton_left.2 (fun h => ((mD y).1 h).2.1 rfl)
    have hu1 : (univ : Finset V) = ({y} : Finset V) ∪ {y}ᶜ := by
      rw [union_comm]; exact (compl_union_eq _).symm
    have hu2 : ({y} : Finset V)ᶜ = A ∪ ({z} ∪ D) := by
      ext w
      simp only [mem_compl, mem_singleton, mem_union, mD]
      by_cases h1 : w = y
      · simp [h1, hy, Ne.symm hzy]
      · by_cases h2 : w = z <;> by_cases h3 : w ∈ A <;> simp [h1, h2, h3, hzy]
    have dA : Disjoint A ({z} ∪ D) := by
      refine disjoint_left.2 (fun w h1 h2 => ?_)
      rcases mem_union.1 h2 with h | h
      · exact hzA (mem_singleton.1 h ▸ h1)
      · exact ((mD w).1 h).2.2 h1
    have hyD : (G.cr {y} D).card + (G.cr {z} {y}).card = R := by
      have e1 := G.cr_univ y
      rw [hu1, G.cr_union_right _ disjoint_compl_right, hu2, G.cr_union_right _ dA,
        G.cr_union_right _ dzD, G.cr_self hR2 hc hE, h1, G.card_cr_comm {y} {z}] at e1
      omega
    have hAc : ({z} ∪ A)ᶜ = {y} ∪ D := by
      ext w
      simp only [mem_compl, mem_singleton, mem_union, mD]
      by_cases h1 : w = y
      · simp [h1, hy, Ne.symm hzy]
      · by_cases h2 : w = z <;> by_cases h3 : w ∈ A <;> simp [h1, h2, h3, hzy]
    have hCc : G.Con ({z} ∪ A)ᶜ := by
      rw [hAc]; exact G.con_union (G.con_singleton y) hD (G.cr_pos (by omega))
    rcases G.eq_step hR2 hc hE hzA i1 (by omega) hCc i2 with h5 | h5
    swap
    · exact ih z hzA h5 hCc
    exfalso
    have hAu : Aᶜ = {y} ∪ ({z} ∪ D) := by
      ext w
      simp only [mem_compl, mem_singleton, mem_union, mD]
      by_cases h1 : w = y
      · simp [h1, hy]
      · by_cases h2 : w = z
        · simp [h2, hzA]
        · by_cases h3 : w ∈ A <;> simp [h1, h2, h3]
    have dy : Disjoint ({y} : Finset V) ({z} ∪ D) := by
      refine disjoint_singleton_left.2 (fun h => ?_)
      rcases mem_union.1 h with h | h
      · exact hzy (mem_singleton.1 h).symm
      · exact ((mD y).1 h).2.1 rfl
    have hAD : 0 < (G.cr A D).card := by
      rw [G.bd_eq_cr, hAu, G.cr_union_right _ dy, G.cr_union_right _ dzD, G.card_cr_comm A {y}, h1,
        G.card_cr_comm A {z}, h5] at i3
      omega
    have hzyc : ({z} ∪ {y} : Finset V)ᶜ = A ∪ D := by
      ext w
      simp only [mem_compl, mem_singleton, mem_union, mD]
      by_cases h1 : w = y
      · simp [h1, hy]
      · by_cases h2 : w = z
        · simp [h2, hzA]
        · by_cases h3 : w ∈ A <;> simp [h1, h2, h3]
    have h6 := G.eq_step hR2 hc hE (A := {y}) (z := z) (fun h => hzy (mem_singleton.1 h))
      (G.con_singleton y) (by omega) (by rw [hzyc]; exact G.con_union i1 hD (G.cr_pos hAD))
      (G.eq_no_cut hR2 hc hE y).1
    omega

theorem exists_tree (hR : 3 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) (k : ℕ)
    (hk : k + 2 ≤ Fintype.card V) :
    (∃ y z, y ≠ z ∧ (G.cr {z} {y}).card = R) ∨ ∃ A, G.Tr A ∧ A.card = k + 1 := by
  have hR2 : 2 ≤ R := by omega
  induction k with
  | zero =>
    obtain ⟨x, -⟩ := hc.1
    exact Or.inr ⟨{x}, Tr.one x, card_singleton x⟩
  | succ k ih =>
    rcases ih (by omega) with h | ⟨A, hA, hAk⟩
    · exact Or.inl h
    obtain ⟨i1, i2, i3, -⟩ := G.tr_props hR2 hc hE hA
    have hKu : Aᶜ ≠ univ := fun h => by
      obtain ⟨w, hw⟩ := i1.1
      exact mem_compl.1 (h ▸ mem_univ w : w ∈ Aᶜ) hw
    have hK2 : 1 < Aᶜ.card := by
      have := card_add_card_compl A
      omega
    obtain ⟨x, D, hxK, hxD, hDK, hD, ⟨a1, ha1, hb1⟩, -, hang⟩ := G.best hc i2 hKu hK2
    have hxA : x ∉ A := mem_compl.1 hxK
    have hW : Aᶜ.erase x \ D = ∅ := by
      by_contra hne
      have hsub : Aᶜ.erase x \ D ⊆ {x}ᶜ := fun w hw => by
        have := (mem_erase.1 (mem_sdiff.1 hw).1).1
        simpa using this
      obtain ⟨a, h1, h2, h3⟩ := (G.eq_no_cut hR2 hc hE x).1.2 _ hsub (nonempty_iff_ne_empty.2 hne)
        (fun h => by
          obtain ⟨w, hw⟩ := hD.1
          have h4 : w ∈ ({x} : Finset V)ᶜ := by
            simp only [mem_compl, mem_singleton]; rintro rfl; exact hxD hw
          rw [← h] at h4
          exact (mem_sdiff.1 h4).2 hw)
      rcases mem_insert.1 (hang a h1) with h | h
      · rw [h] at h2; simp at h2
      · exact h3 h
    have hDe : ({x} ∪ A)ᶜ = D := by
      ext w
      rw [mem_compl, mem_union, mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        have : w ∈ Aᶜ.erase x \ D := mem_sdiff.2 ⟨mem_erase.2 ⟨h1, mem_compl.2 h2⟩, h3⟩
        rw [hW] at this
        exact notMem_empty w this
      · exact fun h => ⟨fun h' => hxD (h' ▸ h), mem_compl.1 (hDK h)⟩
    have hpos : 0 < (G.cr {x} A).card := card_pos.2 ⟨a1, mem_filter.2 ⟨mem_univ _,
      mem_singleton.2 ha1, by simpa using hb1⟩⟩
    have hDc : G.Con ({x} ∪ A)ᶜ := by rw [hDe]; exact hD
    rcases G.eq_step hR2 hc hE hxA i1 hpos hDc i2 with h5 | h5
    · refine Or.inr ⟨{x} ∪ A, Tr.add hA hxA h5 hDc, ?_⟩
      rw [card_union_of_disjoint (disjoint_singleton_left.2 hxA), card_singleton, hAk]
      omega
    · obtain ⟨y, h6, h7⟩ := G.pair_of_tree hR hc hE hA x hxA h5 hDc
      exact Or.inl ⟨y, x, h6, h7⟩

/-- **At the bound, with at least three bubbles, two bubbles are joined by exactly `R` edges.** -/
theorem exists_pair (hR : 3 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) (hV : 3 ≤ Fintype.card V) :
    ∃ y z, y ≠ z ∧ (G.cr {z} {y}).card = R := by
  rcases G.exists_tree hR hc hE (Fintype.card V - 2) (by omega) with h | ⟨A, hA, hAk⟩
  · exact h
  exfalso
  obtain ⟨-, -, -, i4⟩ := G.tr_props (by omega) hc hE hA
  have h1 := card_add_card_compl A
  obtain ⟨z, hz⟩ := card_eq_one.1 (by omega : Aᶜ.card = 1)
  rw [G.bd_eq_cr, hz, G.card_cr_comm] at i4
  have h2 : (G.cr {z} A).card ≤ (G.cr {z} univ).card :=
    card_le_card (fun a ha => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨mem_univ _, h1, mem_univ _⟩)
  rw [G.cr_univ] at h2
  omega

end VGraph
end QGMel
