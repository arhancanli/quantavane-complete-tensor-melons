import QGMelTree
import QGMelIns

/-! # Equality: a connected vacuum graph reaches the bound exactly when it is a mirror melon -/

namespace QGMel
open Finset
open scoped Classical

namespace VGraph
variable {R : ℕ} {V : Type} [Fintype V] (G : VGraph R V)

/-- If `R` legs of `y` go to `z`, exactly one leg of `y` does not. -/
theorem one_leg {y z : V} (h : (G.cr {y} {z}).card = R) :
    ∃ k₀, ∀ k, (G.M (y, k)).1 = z ↔ k ≠ k₀ := by
  have h1 : G.cr {y} {z} = (univ.filter (fun k => (G.M (y, k)).1 = z)).image (fun k => (y, k)) := by
    ext ⟨w, k⟩
    simp only [cr, mem_filter, mem_univ, true_and, mem_singleton, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h'⟩; exact ⟨k, h', rfl, rfl⟩
    · rintro ⟨l, h', rfl, rfl⟩; exact ⟨rfl, h'⟩
  rw [h1, card_image_of_injective _ (fun k l h => congrArg Prod.snd h)] at h
  have h2 := card_add_card_compl (univ.filter (fun k => (G.M (y, k)).1 = z))
  rw [h, Fintype.card_fin] at h2
  obtain ⟨k₀, hk⟩ := card_eq_one.1 (by omega : (univ.filter (fun k => (G.M (y, k)).1 = z))ᶜ.card = 1)
  refine ⟨k₀, fun k => ?_⟩
  have h3 : k ∈ (univ.filter (fun k => (G.M (y, k)).1 = z))ᶜ ↔ k = k₀ := by rw [hk, mem_singleton]
  rw [mem_compl, mem_filter] at h3
  constructor
  · rintro h4 h5; exact h3.2 h5 ⟨mem_univ _, h4⟩
  · intro h4; by_contra h5; exact h4 (h3.1 (fun h => h5 h.2))

/-- Two turns joined by two edges have the same colour. -/
theorem colour_two (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) {y z : V}
    (ψ : Equiv.Perm (Fin (R + 1))) {i : Fin R} {k : Fin (R + 1)} (h1 : G.M (y, k) = (z, ψ k))
    (h2 : G.M (y, G.τ y i k) = (z, ψ (G.τ y i k))) : G.τ z i (ψ k) = ψ (G.τ y i k) := by
  have e1 : G.face (i, (z, ψ k)) = G.face (i, (y, k)) := by rw [← h1]; exact G.face_mm (i, _)
  have e2 : G.face (i, (z, ψ (G.τ y i k))) = G.face (i, (y, G.τ y i k)) := by
    rw [← h2]; exact G.face_mm (i, _)
  have e3 : G.face (i, (y, G.τ y i k)) = G.face (i, (y, k)) := G.face_tt (i, (y, k))
  rcases G.eq_visit hR hc hE (i := i) (a := (z, ψ k)) (b := (z, ψ (G.τ y i k))) rfl
    (e1.trans (e3.symm.trans e2.symm)) with h | h
  · exact absurd (ψ.injective (congrArg Prod.snd h)) (G.τ_ne y i k)
  · exact (congrArg Prod.snd h).symm

/-- **At the bound, `R` edges between two bubbles are an inserted elementary two-point graph.** -/
theorem exists_insertion (hR : 3 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R) {y z : V} (hyz : y ≠ z)
    (h : (G.cr {z} {y}).card = R) :
    ∃ G' : VGraph R {w : V // w ≠ y ∧ w ≠ z}, Nonempty (Insertion G' G) := by
  have hR2 : 2 ≤ R := by omega
  obtain ⟨k₀, hk₀⟩ := G.one_leg ((G.card_cr_comm {y} {z}).trans h)
  obtain ⟨k₁, hk₁⟩ := G.one_leg h
  have ly := (G.eq_no_cut hR2 hc hE y).2
  have lz := (G.eq_no_cut hR2 hc hE z).2
  -- the bijection of the legs
  let g : Fin (R + 1) → Fin (R + 1) := fun k => if k = k₀ then k₁ else (G.M (y, k)).2
  have g0 : g k₀ = k₁ := if_pos rfl
  have g1 : ∀ k, k ≠ k₀ → G.M (y, k) = (z, g k) := fun k hk =>
    Prod.ext ((hk₀ k).2 hk) (by simp only [g, if_neg hk])
  have g2 : ∀ k, k ≠ k₀ → g k ≠ k₁ := fun k hk h => by
    have h1 := g1 k hk
    have h2 := congrArg G.M h1
    rw [G.M_invol, h] at h2
    exact (hk₁ k₁).1 (by rw [← h2]) rfl
  have gi : Function.Injective g := by
    intro k l hkl
    by_cases h1 : k = k₀ <;> by_cases h2 : l = k₀
    · rw [h1, h2]
    · rw [h1, g0] at hkl; exact absurd hkl.symm (g2 l h2)
    · rw [h2, g0] at hkl; exact absurd hkl (g2 k h1)
    · have h3 : G.M (y, k) = G.M (y, l) := by rw [g1 k h1, g1 l h2, hkl]
      have h4 := congrArg G.M h3
      rw [G.M_invol, G.M_invol] at h4
      exact congrArg Prod.snd h4
  let ψ : Equiv.Perm (Fin (R + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
  have ψ0 : ψ k₀ = k₁ := g0
  have ψ1 : ∀ k, k ≠ k₀ → G.M (y, k) = (z, ψ k) := g1
  -- colours
  have c1 : ∀ i k, k ≠ k₀ → G.τ y i k = k₀ → G.τ z i (ψ k) = ψ k₀ := by
    intro i k hk ht
    obtain ⟨l, hl⟩ := ψ.surjective (G.τ z i (ψ k))
    by_cases h0 : l = k₀
    · rw [← hl, h0]
    exfalso
    have e1 : G.face (i, (y, l)) = G.face (i, (z, ψ l)) := by
      rw [← ψ1 l h0]; exact (G.face_mm (i, _)).symm
    have e2 : G.face (i, (z, ψ l)) = G.face (i, (z, ψ k)) := by
      rw [hl]; exact G.face_tt (i, (z, ψ k))
    have e3 : G.face (i, (z, ψ k)) = G.face (i, (y, k)) := by
      rw [← ψ1 k hk]; exact G.face_mm (i, _)
    rcases G.eq_visit hR2 hc hE (i := i) (a := (y, k)) (b := (y, l)) rfl
      (e3.symm.trans (e2.symm.trans e1.symm)) with h | h
    · have h5 : l = k := congrArg Prod.snd h
      rw [h5] at hl
      exact G.τ_ne z i (ψ k) hl.symm
    · exact h0 ((congrArg Prod.snd h).trans ht)
  have c2 : ∀ i k, G.τ z i (ψ k) = ψ (G.τ y i k) := by
    intro i k
    by_cases hk : k = k₀
    · have h1 := c1 i (G.τ y i k₀) (G.τ_ne _ _ _) (G.τ_invol _ _ _)
      rw [hk, ← h1, G.τ_invol]
    · by_cases ht : G.τ y i k = k₀
      · rw [ht]; exact c1 i k hk ht
      · exact G.colour_two hR2 hc hE ψ (ψ1 k hk) (ψ1 _ ht)
  -- the smaller graph
  set P := G.M (y, k₀) with hP
  set Q := G.M (z, k₁) with hQ
  have P1 : P.1 ≠ y ∧ P.1 ≠ z := ⟨ly (y, k₀) rfl, fun h => (hk₀ k₀).1 h rfl⟩
  have Q1 : Q.1 ≠ y ∧ Q.1 ≠ z := ⟨fun h => (hk₁ k₁).1 h rfl, lz (z, k₁) rfl⟩
  have MP : G.M P = (y, k₀) := G.M_invol _
  have MQ : G.M Q = (z, k₁) := G.M_invol _
  have PQ : P ≠ Q := fun h => by
    have := congrArg G.M h
    rw [MP, MQ] at this
    exact hyz (congrArg Prod.fst this)
  have hold : ∀ b : V × Fin (R + 1), b.1 ≠ y → b.1 ≠ z → b ≠ P → b ≠ Q →
      (G.M b).1 ≠ y ∧ (G.M b).1 ≠ z := by
    intro b h1 h2 h3 h4
    constructor <;> intro h5
    · have h6 : G.M b = (y, (G.M b).2) := Prod.ext h5 rfl
      by_cases h7 : (G.M b).2 = k₀
      · rw [h7] at h6
        exact h3 (by rw [hP, ← h6, G.M_invol])
      · have h8 := ψ1 _ h7
        rw [← h6, G.M_invol] at h8
        exact h2 (congrArg Prod.fst h8)
    · have h6 : G.M b = (z, (G.M b).2) := Prod.ext h5 rfl
      by_cases h7 : (G.M b).2 = k₁
      · rw [h7] at h6
        exact h4 (by rw [hQ, ← h6, G.M_invol])
      · have h8 := (hk₁ _).2 h7
        rw [← h6, G.M_invol] at h8
        exact h1 h8
  let μ : V × Fin (R + 1) → V × Fin (R + 1) := fun b => if b = P then Q else if b = Q then P else G.M b
  have μP : μ P = Q := if_pos rfl
  have μQ : μ Q = P := by simp only [μ, if_neg PQ.symm, if_true]
  have μo : ∀ b, b ≠ P → b ≠ Q → μ b = G.M b := fun b h1 h2 => by simp only [μ, if_neg h1, if_neg h2]
  let inc : {w : V // w ≠ y ∧ w ≠ z} × Fin (R + 1) → V × Fin (R + 1) := fun a => (a.1.1, a.2)
  have inci : Function.Injective inc := by
    rintro ⟨u, k⟩ ⟨w, l⟩ h
    have e1 : u.1 = w.1 := congrArg (fun a : V × Fin (R + 1) => a.1) h
    have e2 : k = l := congrArg (fun a : V × Fin (R + 1) => a.2) h
    exact Prod.ext (Subtype.ext e1) e2
  have hex : ∀ a, ∃ c, inc c = μ (inc a) := by
    intro a
    have : (μ (inc a)).1 ≠ y ∧ (μ (inc a)).1 ≠ z := by
      by_cases h1 : inc a = P
      · rw [h1, μP]; exact Q1
      · by_cases h2 : inc a = Q
        · rw [h2, μQ]; exact P1
        · rw [μo _ h1 h2]; exact hold _ a.1.2.1 a.1.2.2 h1 h2
    exact ⟨(⟨(μ (inc a)).1, this⟩, (μ (inc a)).2), rfl⟩
  choose M' hM' using hex
  have μμ : ∀ a, μ (μ (inc a)) = inc a := by
    intro a
    by_cases h1 : inc a = P
    · rw [h1, μP, μQ]
    · by_cases h2 : inc a = Q
      · rw [h2, μQ, μP]
      · rw [μo _ h1 h2, μo, G.M_invol]
        · intro h3
          have := congrArg G.M h3
          rw [G.M_invol, MP] at this
          exact a.1.2.1 (congrArg Prod.fst this)
        · intro h3
          have := congrArg G.M h3
          rw [G.M_invol, MQ] at this
          exact a.1.2.2 (congrArg Prod.fst this)
  have μne : ∀ a, μ (inc a) ≠ inc a := by
    intro a
    by_cases h1 : inc a = P
    · rw [h1, μP]; exact PQ.symm
    · by_cases h2 : inc a = Q
      · rw [h2, μQ]; exact PQ
      · rw [μo _ h1 h2]; exact G.M_ne _
  let G' : VGraph R {w : V // w ≠ y ∧ w ≠ z} :=
    { M := M'
      M_invol := fun a => inci (by rw [hM', hM', μμ])
      M_ne := fun a h => μne a (by rw [← hM', h])
      τ := fun u => G.τ u.1
      τ_invol := fun u => G.τ_invol u.1
      τ_ne := fun u => G.τ_ne u.1
      τ_pair := fun u => G.τ_pair u.1 }
  have ep : inc (⟨P.1, P1⟩, P.2) = P := rfl
  have eq : inc (M' (⟨P.1, P1⟩, P.2)) = Q := by rw [hM', ep, μP]
  exact ⟨G', ⟨
    { ι := Subtype.val
      y := y
      z := z
      ψ := ψ
      k₀ := k₀
      p := (⟨P.1, P1⟩, P.2)
      ι_inj := Subtype.val_injective
      yz := hyz
      ι_y := fun u => u.2.1
      ι_z := fun u => u.2.2
      cover := fun w => by
        by_cases h1 : w = y
        · exact Or.inl h1
        · by_cases h2 : w = z
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨⟨w, h1, h2⟩, rfl⟩)
      τ_old := fun _ => rfl
      colour := c2
      M_y := ψ1
      M_y₀ := rfl
      M_z₀ := by rw [ψ0]; exact eq.symm
      M_old := fun a h1 h2 => by
        have h3 : inc a ≠ P := fun h => h1 (inci (h.trans ep.symm))
        have h4 : inc a ≠ Q := fun h => h2 (inci (h.trans eq.symm))
        exact ((hM' a).trans (μo _ h3 h4)).symm }⟩⟩

/-- Two bubbles at the bound form an elementary graph. -/
theorem exists_elementary (hR : 2 ≤ R) (hc : G.Con univ) (hE : G.Φ univ = 4 * R)
    (hV : Fintype.card V = 2) : Nonempty (Elementary G) := by
  obtain ⟨y, z, hyz, hu⟩ := card_eq_two.1 (card_univ.trans hV)
  have cover : ∀ w, w = y ∨ w = z := fun w => by
    have : w ∈ ({y, z} : Finset V) := hu ▸ mem_univ w
    simpa using this
  have g1 : ∀ k, G.M (y, k) = (z, (G.M (y, k)).2) := fun k =>
    Prod.ext ((cover _).resolve_left ((G.eq_no_cut hR hc hE y).2 (y, k) rfl)) rfl
  have gi : Function.Injective (fun k => (G.M (y, k)).2) := by
    intro k l hkl
    have h3 : G.M (y, k) = G.M (y, l) := by rw [g1 k, g1 l]; exact Prod.ext rfl hkl
    have h4 := congrArg G.M h3
    rw [G.M_invol, G.M_invol] at h4
    exact congrArg Prod.snd h4
  exact ⟨
    { y := y
      z := z
      ψ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 gi)
      yz := hyz
      cover := cover
      colour := fun i k => G.colour_two hR hc hE
        (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 gi)) (g1 k) (g1 _)
      M_y := g1 }⟩

end VGraph

/-- The smaller graph is connected if the larger one is. -/
theorem Insertion.con {R : ℕ} {V V' : Type} [Fintype V] [Fintype V'] {G' : VGraph R V'} {G : VGraph R V}
    (D : Insertion G' G) (hc : G.Con univ) : G'.Con univ := by
  refine ⟨⟨D.p.1, mem_univ _⟩, fun A _ hne hA => ?_⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ A := by
    by_contra h; push Not at h; exact hA (eq_univ_iff_forall.2 h)
  set B : Finset V := univ.filter (fun x => (∃ u ∈ A, D.ι u = x) ∨ ((x = D.y ∨ x = D.z) ∧ D.p.1 ∈ A))
    with hB
  have mι : ∀ u, D.ι u ∈ B ↔ u ∈ A := fun u => by
    rw [hB, mem_filter]
    constructor
    · rintro ⟨-, ⟨u', h1, h2⟩ | ⟨h1 | h1, -⟩⟩
      · exact D.ι_inj h2 ▸ h1
      · exact absurd h1 (D.ι_y u)
      · exact absurd h1 (D.ι_z u)
    · exact fun h => ⟨mem_univ _, Or.inl ⟨u, h, rfl⟩⟩
  have my : D.y ∈ B ↔ D.p.1 ∈ A := by
    rw [hB, mem_filter]
    constructor
    · rintro ⟨-, ⟨u', -, h2⟩ | ⟨-, h⟩⟩
      · exact absurd h2 (D.ι_y u')
      · exact h
    · exact fun h => ⟨mem_univ _, Or.inr ⟨Or.inl rfl, h⟩⟩
  have mz : D.z ∈ B ↔ D.p.1 ∈ A := by
    rw [hB, mem_filter]
    constructor
    · rintro ⟨-, ⟨u', -, h2⟩ | ⟨-, h⟩⟩
      · exact absurd h2 (D.ι_z u')
      · exact h
    · exact fun h => ⟨mem_univ _, Or.inr ⟨Or.inr rfl, h⟩⟩
  obtain ⟨a, h1, -, h2⟩ := hc.2 B (subset_univ _) ⟨D.ι u, (mι u).2 hu⟩
    (fun h => hw ((mι w).1 (h ▸ mem_univ _)))
  revert h1 h2
  induction a using D.legs with
  | h1 k =>
    intro h1 h2
    exfalso
    by_cases hk : k = D.k₀
    · rw [hk, D.M_y₀] at h2; exact h2 ((mι _).2 (my.1 h1))
    · rw [D.M_y k hk] at h2; exact h2 (mz.2 (my.1 h1))
  | h2 k =>
    intro h1 h2
    by_cases hk : k = D.k₀
    · rw [hk, D.M_z₀] at h2
      exact ⟨D.p, mz.1 h1, mem_univ _, fun h => h2 ((mι _).2 h)⟩
    · rw [D.M_z k hk] at h2; exact absurd (my.2 (mz.1 h1)) h2
  | h3 a =>
    intro h1 h2
    have h1' : a.1 ∈ A := (mι _).1 h1
    by_cases h3 : a = D.p
    · rw [h3, D.M_up_p] at h2; exact absurd (my.2 (h3 ▸ h1')) h2
    · by_cases h4 : a = G'.M D.p
      · rw [h4, D.M_up_q] at h2
        refine ⟨a, h1', mem_univ _, fun h => h2 (mz.2 ?_)⟩
        rw [h4, G'.M_invol] at h; exact h
      · have h5 : G.M (D.up a) = D.up (G'.M a) := D.M_old a h3 h4
        rw [h5] at h2
        exact ⟨a, h1', mem_univ _, fun h => h2 ((mι _).2 h)⟩

theorem melon_of_eq {R : ℕ} (hR : 3 ≤ R) (n : ℕ) : ∀ (V : Type) [Fintype V] (G : VGraph R V),
    Fintype.card V ≤ n → G.Con univ → G.Φ univ = 4 * R → MirrorMelon G := by
  induction n with
  | zero =>
    intro V _ G h hc _
    obtain ⟨x, -⟩ := hc.1
    exact absurd (Fintype.card_pos_iff.2 ⟨x⟩) (by omega)
  | succ n ih =>
    intro V _ G hV hc hE
    rcases Nat.lt_or_ge (Fintype.card V) 3 with h | h
    · have h2 : Fintype.card V = 2 := by
        obtain ⟨x, -⟩ := hc.1
        have h1 := card_pos.2 (G.two_le_card (by omega) hc hE x)
        rw [card_erase_of_mem (mem_univ x), card_univ] at h1
        omega
      exact (G.exists_elementary (by omega) hc hE h2).elim MirrorMelon.elementary
    · obtain ⟨y, z, hyz, hp⟩ := G.exists_pair hR hc hE h
      obtain ⟨G', ⟨D⟩⟩ := G.exists_insertion hR hc hE hyz hp
      have h1 := D.card_eq
      have h2 := D.numFaces_eq
      refine MirrorMelon.insert (ih _ G' (by omega) (D.con hc) ?_) D
      have h3 := G.Φ_univ
      rw [hE, h1] at h3
      have hR1 : 1 ≤ R := by omega
      zify [hR1] at h2
      rw [G'.Φ_univ]
      push_cast at h3
      linarith

/-- **Mirror melons reach the bound.** -/
theorem MirrorMelon.eq {R : ℕ} (hR : 1 ≤ R) {V : Type} {G : VGraph R V} (h : MirrorMelon G) :
    ∀ [Fintype V], 4 * G.numFaces = 4 * R + Fintype.card V * (R * (R - 1)) := by
  induction h with
  | @elementary V G D =>
    intro _
    have h1 := D.numFaces_eq
    have h2 : Fintype.card V = 2 := by
      have : (univ : Finset V) = {D.y, D.z} := by
        ext w; have := D.cover w; simpa using this
      rw [← card_univ, this, card_pair D.yz]
    rw [h2]
    zify [hR] at h1 ⊢
    linarith
  | @insert V' V G' G _ D ih =>
    intro _
    letI : Fintype V' := Fintype.ofInjective D.ι D.ι_inj
    have h1 := D.numFaces_eq
    have h2 := D.card_eq
    have h3 := ih
    rw [h2]
    zify [hR] at h1 h3 ⊢
    push_cast at h3
    linarith

/-- **Theorem.** `R ≥ 3`; `v` complete bubbles `K_{R+1}` with any proper edge colourings, connected.
Then `F ≤ R + v R(R-1)/4`, and equality holds exactly for the mirror melons. -/
theorem main {R : ℕ} (hR : 3 ≤ R) {V : Type} [Fintype V] (G : VGraph R V) (hc : G.Connected) :
    4 * G.numFaces ≤ 4 * R + Fintype.card V * (R * (R - 1)) ∧
    (4 * G.numFaces = 4 * R + Fintype.card V * (R * (R - 1)) ↔ MirrorMelon G) := by
  refine ⟨G.faces_le hc, fun h => ?_, fun h => h.eq (by omega)⟩
  refine melon_of_eq hR _ V G le_rfl (G.con_univ hc) ?_
  have hR1 : 1 ≤ R := by omega
  rw [G.Φ_univ]
  zify [hR1] at h
  linarith

/-- Mirror melons are connected. -/
theorem MirrorMelon.connected {R : ℕ} (hR : 1 ≤ R) {V : Type} {G : VGraph R V} (h : MirrorMelon G) :
    G.Connected := by
  have sy : ∀ {V : Type} (G : VGraph R V) {x y}, G.Linked x y → G.Linked y x := by
    rintro V G x y ⟨a, rfl, rfl⟩
    exact ⟨G.M a, rfl, by rw [G.M_invol]⟩
  have sy' : ∀ {V : Type} (G : VGraph R V) {x y}, Relation.ReflTransGen G.Linked x y →
      Relation.ReflTransGen G.Linked y x := by
    intro V G x y h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (sy G h) ih
  induction h with
  | @elementary V G D =>
    have h1 : G.Linked D.y D.z := ⟨(D.y, 0), rfl, by rw [D.M_y]⟩
    refine ⟨⟨D.y⟩, fun x w => ?_⟩
    rcases D.cover x with rfl | rfl <;> rcases D.cover w with rfl | rfl
    · exact .refl
    · exact .single h1
    · exact .single (sy G h1)
    · exact .refl
  | @insert V' V G' G _ D ih =>
    obtain ⟨k, hk⟩ : ∃ k, k ≠ D.k₀ := ⟨G.τ D.y ⟨0, hR⟩ D.k₀, G.τ_ne _ _ _⟩
    have hyz : G.Linked D.y D.z := ⟨(D.y, k), rfl, by rw [D.M_y k hk]⟩
    have hyp : G.Linked D.y (D.ι D.p.1) := ⟨(D.y, D.k₀), rfl, by rw [D.M_y₀]⟩
    have hzq : G.Linked D.z (D.ι (G'.M D.p).1) := ⟨(D.z, D.ψ D.k₀), rfl, by rw [D.M_z₀]⟩
    have hpq : Relation.ReflTransGen G.Linked (D.ι D.p.1) (D.ι (G'.M D.p).1) :=
      .head (sy G hyp) (.head hyz (.single hzq))
    have hι : ∀ u w, Relation.ReflTransGen G.Linked (D.ι u) (D.ι w) := by
      intro u w
      have := ih.2 u w
      induction this with
      | refl => exact .refl
      | tail _ h1 ih2 =>
        refine ih2.trans ?_
        obtain ⟨a, rfl, rfl⟩ := h1
        by_cases h3 : a = D.p
        · rw [h3]; exact hpq
        · by_cases h4 : a = G'.M D.p
          · rw [h4, G'.M_invol]; exact sy' G hpq
          · exact .single ⟨D.up a, rfl, by
              have h5 : G.M (D.up a) = D.up (G'.M a) := D.M_old a h3 h4
              rw [h5]; rfl⟩
    have hp : ∀ x, Relation.ReflTransGen G.Linked x (D.ι D.p.1) := by
      intro x
      rcases D.cover x with rfl | rfl | ⟨u, rfl⟩
      · exact .single hyp
      · exact .head (sy G hyz) (.single hyp)
      · exact hι _ _
    exact ⟨⟨D.y⟩, fun x w => (hp x).trans (sy' G (hp w))⟩

end QGMel

#print axioms QGMel.VGraph.faces_le
#print axioms QGMel.Insertion.numFaces_eq
#print axioms QGMel.main
#print axioms QGMel.MirrorMelon.connected
