import QGMelBound

/-! # Consequences: the bound for the number of faces, and first facts about graphs that reach it -/

namespace QGMel
open Finset
open scoped Classical
namespace VGraph
variable {R : ℕ} {V : Type} [Fintype V] (G : VGraph R V)

theorem part_bound' (hR : 0 < R) (hc : G.Con univ) {K : Finset V} (h1 : G.Con K) (h2 : K ≠ univ) :
    G.Φ K ≤ 2 * R := G.part_bound hR hc K.card K le_rfl h1 h2

theorem bd_compl (K : Finset V) : G.bd Kᶜ = G.cr Kᶜ K := by
  ext a; simp [bd, cr]

theorem compl_union_eq (K : Finset V) : Kᶜ ∪ K = univ := by
  ext y; by_cases h : y ∈ K <;> simp [h]

/-- Cut the graph at any bubble `x`: a component `C` of the rest, joined to `x` by `d` edges. -/
theorem top_decomp (hR : 0 < R) (hc : G.Con univ) (x : V) (hne : (univ.erase x).Nonempty) :
    ∃ C : Finset V, G.Con C ∧ x ∉ C ∧ (∀ a, a.1 ∉ C → (G.M a).1 ∈ C → a.1 = x) ∧
      2 ≤ (G.cr Cᶜ C).card ∧ (G.cr Cᶜ C).card ≤ R + 1 ∧
      G.Φ univ ≤ 4 * R - (R + 1 - (G.cr Cᶜ C).card) * ((G.cr Cᶜ C).card - 1) := by
  obtain ⟨C, hCW, hCc, hC⟩ := G.con_comp hne
  have hxC : x ∉ C := fun h => (mem_erase.1 (hCW h)).1 rfl
  have hcl : ∀ a, a.1 ∉ C → (G.M a).1 ∈ C → a.1 = x := by
    intro a h1 h2
    by_contra h3
    have := hC (G.M a) h2
    rw [G.M_invol] at this
    exact h1 (this (mem_erase.2 ⟨h3, mem_univ _⟩))
  have hU : insert x (univ.erase x \ C) = Cᶜ := by
    ext y
    by_cases h1 : y = x
    · simp [h1, hxC]
    · by_cases h2 : y ∈ C <;> simp [h1, h2]
  have hang : ∀ a, a.1 ∈ univ.erase x \ C → (G.M a).1 ∈ insert x (univ.erase x \ C) := by
    intro a h1
    rw [hU, mem_compl]
    intro h2
    obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
    exact (mem_erase.1 h3).1 (hcl a h4 h2)
  have hbd : G.bd (insert x (univ.erase x \ C)) = G.cr Cᶜ C := by rw [hU, G.bd_compl]
  have h1 : 0 < (G.bd Cᶜ).card := by
    refine G.bd_nonempty hc ⟨x, mem_compl.2 hxC⟩ (fun h => ?_)
    obtain ⟨y, hy⟩ := hCc.1
    exact mem_compl.1 (h ▸ mem_univ y : y ∈ Cᶜ) hy
  obtain ⟨k, hk⟩ := G.even_bd hR Cᶜ
  have h2 : (G.bd (insert x (univ.erase x \ C))).card ≤ R + 1 := by
    rw [G.hang_bd hang]; exact G.out_le _ _
  rw [hbd] at h2
  rw [G.bd_compl] at h1 hk
  refine ⟨C, hCc, hxC, hcl, by omega, h2, ?_⟩
  have i1 := G.hang_bound hR hc x (Fintype.card V) (fun C _ h1 h2 => G.part_bound' hR hc h1 h2)
    (univ.erase x \ C) (card_le_univ _) (fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl) hang
    (by rw [hbd]; omega)
  rw [hbd, hU] at i1
  have i2 := G.part_bound' hR hc hCc (fun h => hxC (h ▸ mem_univ x))
  have i3 := G.Φ_sub (U := Cᶜ) (C := C) disjoint_compl_left
  rw [compl_union_eq] at i3
  linarith

theorem Φ_univ : G.Φ univ = 4 * (G.numFaces : ℤ) - Fintype.card V * (R * (R - 1)) := by
  have h : G.bd univ = ∅ := by ext a; simp [bd]
  rw [Φ, h, G.numFaces_eq, card_univ, card_empty]
  push_cast
  ring

theorem Φ_univ_le (hR : 0 < R) (hc : G.Con univ) : G.Φ univ ≤ 4 * R := by
  obtain ⟨x, -⟩ := hc.1
  rcases (univ.erase x).eq_empty_or_nonempty with h | h
  · have h1 : (univ : Finset V) = {x} := by
      ext y
      have : y ∉ univ.erase x := h ▸ notMem_empty y
      simpa using this
    have h2 := G.Φ_single x
    have h3 : G.bd {x} = ∅ := by rw [← h1]; ext a; simp [bd]
    rw [h3, card_empty] at h2
    rw [h1]
    push_cast at h2
    have : (1 : ℤ) ≤ R := by exact_mod_cast hR
    linarith
  · obtain ⟨C, -, -, -, h1, h2, h3⟩ := G.top_decomp hR hc x h
    have h4 : (0 : ℤ) ≤ (G.cr Cᶜ C).card - 1 := by omega
    have h5 : (0 : ℤ) ≤ R + 1 - (G.cr Cᶜ C).card := by omega
    have := mul_nonneg h5 h4
    linarith

/-- **The bound.** A connected vacuum graph with `v` complete bubbles of rank `R`, with any colourings, has
at most `R + v R(R-1)/4` faces. -/
theorem faces_le (hc : G.Connected) :
    4 * G.numFaces ≤ 4 * R + Fintype.card V * (R * (R - 1)) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [numFaces]
  · have h1 := G.Φ_univ_le hR (G.con_univ hc)
    rw [G.Φ_univ] at h1
    zify [hR]
    linarith

/-! ## Graphs that reach the bound -/

theorem two_le_card (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) (x : V) :
    (univ.erase x).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  have h1 : (univ : Finset V) = {x} := by
    ext y
    have : y ∉ univ.erase x := h ▸ notMem_empty y
    simpa using this
  have h2 := G.Φ_single x
  have h3 : G.bd {x} = ∅ := by rw [← h1]; ext a; simp [bd]
  rw [h3, card_empty, ← h1, hE] at h2
  push_cast at h2
  have : (2 : ℤ) ≤ R := by exact_mod_cast hR
  linarith

/-- At the bound there is no loop and no cut vertex. -/
theorem eq_no_cut (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) (x : V) :
    G.Con {x}ᶜ ∧ ∀ a, a.1 = x → (G.M a).1 ≠ x := by
  obtain ⟨C, hCc, hxC, hcl, h1, h2, h3⟩ :=
    G.top_decomp (by omega) hc x (G.two_le_card hR hc hE x)
  have h4 : (G.cr Cᶜ C).card = R + 1 := by
    by_contra h4
    have h5 : (1 : ℤ) ≤ R + 1 - (G.cr Cᶜ C).card := by omega
    have h6 : (1 : ℤ) ≤ (G.cr Cᶜ C).card - 1 := by omega
    have := mul_le_mul h5 h6 (by norm_num) (by linarith)
    linarith
  have h5 : G.cr Cᶜ C = univ.filter (fun a : V × Fin (R + 1) => a.1 = x) := by
    refine eq_of_subset_of_card_le (fun a ha => ?_) (by rw [legs_card, h4])
    obtain ⟨-, h5, h6⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_univ _, hcl a (mem_compl.1 h5) h6⟩
  have h6 : ∀ a, a.1 = x → (G.M a).1 ∈ C := fun a ha => by
    have : a ∈ G.cr Cᶜ C := by rw [h5]; exact mem_filter.2 ⟨mem_univ _, ha⟩
    exact (mem_filter.1 this).2.2
  have h7 : C = {x}ᶜ := by
    by_contra hne
    have hsub : C ⊆ {x}ᶜ := fun y hy => by
      simp only [mem_compl, mem_singleton]; rintro rfl; exact hxC hy
    obtain ⟨y, hy1, hy2⟩ := exists_of_ssubset (hsub.ssubset_of_ne hne)
    obtain ⟨a, ha, -, hb⟩ := hc.2 ({x}ᶜ \ C) (subset_univ _) ⟨y, mem_sdiff.2 ⟨hy1, hy2⟩⟩
      (fun h => by
        have := h ▸ mem_univ x
        simp at this)
    obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
    have ha3 : a.1 ≠ x := by simpa using ha1
    by_cases h8 : (G.M a).1 = x
    · have := h6 (G.M a) h8
      rw [G.M_invol] at this
      exact ha2 this
    · by_cases h9 : (G.M a).1 ∈ C
      · exact ha3 (hcl a ha2 h9)
      · exact hb (mem_sdiff.2 ⟨by simpa using h8, h9⟩)
  exact ⟨h7 ▸ hCc, fun a ha h => hxC (h ▸ h6 a ha)⟩

theorem cr_union_right (K : Finset V) {A B : Finset V} (h : Disjoint A B) :
    (G.cr K (A ∪ B)).card = (G.cr K A).card + (G.cr K B).card := by
  simp only [cr, card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  have h2 : (G.M a).1 ∈ A → (G.M a).1 ∉ B := fun h1 h' => (Finset.disjoint_left.1 h) h1 h'
  by_cases h3 : a.1 ∈ K <;> by_cases h5 : (G.M a).1 ∈ A <;> by_cases h6 : (G.M a).1 ∈ B <;> simp_all

theorem cr_univ (x : V) : (G.cr {x} univ).card = R + 1 := by
  refine Eq.trans ?_ (legs_card (R := R) x); congr 1; ext a; simp [cr]

theorem cr_pos {A B : Finset V} (h : 0 < (G.cr A B).card) : ∃ a, a.1 ∈ A ∧ (G.M a).1 ∈ B := by
  obtain ⟨a, ha⟩ := card_pos.1 h
  exact ⟨a, (mem_filter.1 ha).2⟩

/-- One bubble `z` is added to a connected part `A`, both with connected complement: at the bound, `z` has
`1` or `R` edges to `A`. -/
theorem eq_step (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) {A : Finset V} {z : V} (hz : z ∉ A)
    (hA : G.Con A) (hAz : 0 < (G.cr {z} A).card) (hAc : G.Con ({z} ∪ A)ᶜ) (hA' : G.Con Aᶜ) :
    (G.cr {z} A).card = 1 ∨ (G.cr {z} A).card = R := by
  have hR0 : 0 < R := by omega
  have hd : Disjoint {z} A := disjoint_singleton_left.2 hz
  have hI : G.Con ({z} ∪ A) := G.con_union (G.con_singleton z) hA (G.cr_pos hAz)
  have hu : ∀ K : Finset V, G.Con Kᶜ → K ≠ univ := fun K h h' => by
    have := h.1; rw [h', compl_univ] at this; exact not_nonempty_empty this
  have hu' : ({z} ∪ A)ᶜ ≠ univ := fun h => by
    have : z ∈ ({z} ∪ A)ᶜ := h ▸ mem_univ z
    simp at this
  have i1 : 2 * (R : ℤ) ≤ G.Φ ({z} ∪ A) := by
    have h1 := G.Φ_sub (U := ({z} ∪ A)ᶜ) (C := {z} ∪ A) disjoint_compl_left
    rw [compl_union_eq, hE] at h1
    have h2 := G.part_bound' hR0 hc hAc hu'
    linarith
  have i2 := G.part_bound' hR0 hc (G.con_singleton z) (hu _ (G.eq_no_cut hR hc hE z).1)
  have i3 := G.part_bound' hR0 hc hA (hu _ hA')
  have i4 := G.Φ_attach hd (x := z) (fun a ha => mem_singleton.1 (mem_filter.1 ha).2.1)
  have i5 : (G.cr {z} A).card + (G.out z ({z} ∪ A)).card = R + 1 := by
    refine Eq.trans ?_ (legs_card (R := R) z)
    simp only [out, cr, card_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ => ?_)
    by_cases h1 : a.1 = z
    · have := (G.eq_no_cut hR hc hE z).2 a h1
      by_cases h2 : (G.M a).1 ∈ A <;> simp [h1, h2, this]
    · simp [h1]
  have i6 : 0 < (G.out z ({z} ∪ A)).card := by
    obtain ⟨w, hw⟩ := hAc.1
    rw [mem_compl, mem_union, not_or] at hw
    obtain ⟨a, h1, h2, h3⟩ := hA'.2 {z} (singleton_subset_iff.2 (mem_compl.2 hz))
      (singleton_nonempty z) (fun h => by
        have : w ∈ ({z} : Finset V) := h ▸ mem_compl.2 hw.2
        exact hw.1 this)
    exact card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, mem_singleton.1 h1, fun h =>
      (mem_union.1 h).elim h3 (mem_compl.1 h2)⟩⟩
  by_contra hcon
  rw [not_or] at hcon
  have j1 : (1 : ℤ) ≤ (G.cr {z} A).card - 1 := by omega
  have j2 : (1 : ℤ) ≤ (G.out z ({z} ∪ A)).card - 1 := by omega
  have j3 := mul_le_mul j1 j2 (by norm_num) (by linarith)
  have j4 : ((G.cr {z} A).card : ℤ) + (G.out z ({z} ∪ A)).card = R + 1 := by exact_mod_cast i5
  linarith

/-- **At the bound, a face visits each bubble at most once.** -/
theorem eq_visit (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) {i : Fin R}
    {a b : V × Fin (R + 1)} (hab : a.1 = b.1) (h : G.face (i, a) = G.face (i, b)) :
    b = a ∨ b = G.T i a := by
  have hR0 : 0 < R := by omega
  obtain ⟨hC, hl⟩ := G.eq_no_cut hR hc hE a.1
  have hd : Disjoint ({a.1} : Finset V) {a.1}ᶜ := disjoint_compl_right
  have hu : ({a.1} : Finset V) ∪ {a.1}ᶜ = univ := by rw [union_comm]; exact compl_union_eq _
  have i1 := G.Φ_union hd
  have hne1 : ({a.1} : Finset V)ᶜ ≠ univ := fun h => by
    have : a.1 ∈ ({a.1} : Finset V)ᶜ := h ▸ mem_univ _
    simp at this
  have hne2 : ({a.1} : Finset V) ≠ univ := fun h => by
    have := hC.1; rw [h, compl_univ] at this; exact not_nonempty_empty this
  have i2 := G.part_bound' hR0 hc (G.con_singleton a.1) hne2
  have i3 := G.part_bound' hR0 hc hC hne1
  rw [hu, hE] at i1
  have i4 : R * (G.cr {a.1} {a.1}ᶜ).card ≤ 2 * (G.X {a.1} {a.1}ᶜ).card := by
    have : (R : ℤ) * (G.cr {a.1} {a.1}ᶜ).card ≤ 2 * (G.X {a.1} {a.1}ᶜ).card := by linarith
    exact_mod_cast this
  have i5 := G.card_Y_le {a.1} {a.1}ᶜ
  have hY : ∀ c : V × Fin (R + 1), c.1 = a.1 → (i, c) ∈ G.Y {a.1} {a.1}ᶜ := fun c hc' =>
    mem_filter.2 ⟨mem_univ _, mem_singleton.2 hc', by simpa using hl c hc',
      fun p _ => by rw [hu]; exact mem_univ _⟩
  by_contra hcon
  rw [not_or] at hcon
  have hq : G.face (i, a) ∈ G.X {a.1} {a.1}ᶜ := by
    refine mem_filter.2 ⟨mem_univ _, fun p _ => by rw [hu]; exact mem_univ _, fun h => ?_, fun h => ?_⟩
    · exact hl a rfl (mem_singleton.1 (h (G.mm (i, a)) (G.face_mm _)))
    · have := h (i, a) rfl
      simp at this
  have h3 : 2 < ((G.Y {a.1} {a.1}ᶜ).filter (fun p => G.face p = G.face (i, a))).card := by
    refine two_lt_card.2 ⟨(i, a), mem_filter.2 ⟨hY a rfl, rfl⟩, (i, b), mem_filter.2 ⟨hY b hab.symm, h.symm⟩,
      (i, G.T i a), mem_filter.2 ⟨hY _ rfl, G.face_tt (i, a)⟩, ?_, ?_, ?_⟩
    · exact fun h => hcon.1 (congrArg Prod.snd h).symm
    · exact fun h => G.T_ne i a (congrArg Prod.snd h).symm
    · exact fun h => hcon.2 (congrArg Prod.snd h)
  have h4 : ∑ _q ∈ G.X {a.1} {a.1}ᶜ, 2 < (G.Y {a.1} {a.1}ᶜ).card := by
    rw [G.card_Y _ _ hd]
    exact sum_lt_sum (fun q hq => G.two_le_fiber hd hq) ⟨_, hq, h3⟩
  rw [sum_const_nat (fun _ _ => rfl)] at h4
  omega

end VGraph
end QGMel
