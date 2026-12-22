import QGMelDef

/-! # Mirror melons: definition, and the number of faces after an insertion -/

namespace QGMel
open Finset
open scoped Classical

/-- The elementary graph: two bubbles `y`, `z`, every leg `k` of `y` joined to the leg `ψ k` of `z`, where the
bijection `ψ` respects the colour of every edge. -/
structure Elementary {R : ℕ} {V : Type} (G : VGraph R V) where
  y : V
  z : V
  ψ : Equiv.Perm (Fin (R + 1))
  yz : y ≠ z
  cover : ∀ w, w = y ∨ w = z
  colour : ∀ i k, G.τ z i (ψ k) = ψ (G.τ y i k)
  M_y : ∀ k, G.M (y, k) = (z, ψ k)

/-- `G` is `G'` with an elementary two-point graph inserted on the edge of colour 0 between the legs `p` and
`G'.M p`: the two new bubbles are `y`, `z`, the legs `k ≠ k₀` of `y` are joined to the legs `ψ k` of `z`, where
the bijection `ψ` respects the colour of every edge, the leg `k₀` of `y` is joined to `p` and the leg `ψ k₀` of `z` to
`G'.M p`. The map `ι` names the old bubbles in `G`; nothing else changes. -/
structure Insertion {R : ℕ} {V' V : Type} (G' : VGraph R V') (G : VGraph R V) where
  ι : V' → V
  y : V
  z : V
  ψ : Equiv.Perm (Fin (R + 1))
  k₀ : Fin (R + 1)
  p : V' × Fin (R + 1)
  ι_inj : Function.Injective ι
  yz : y ≠ z
  ι_y : ∀ u, ι u ≠ y
  ι_z : ∀ u, ι u ≠ z
  cover : ∀ w, w = y ∨ w = z ∨ ∃ u, ι u = w
  τ_old : ∀ u, G.τ (ι u) = G'.τ u
  colour : ∀ i k, G.τ z i (ψ k) = ψ (G.τ y i k)
  M_y : ∀ k, k ≠ k₀ → G.M (y, k) = (z, ψ k)
  M_y₀ : G.M (y, k₀) = (ι p.1, p.2)
  M_z₀ : G.M (z, ψ k₀) = (ι (G'.M p).1, (G'.M p).2)
  M_old : ∀ a, a ≠ p → a ≠ G'.M p → G.M (ι a.1, a.2) = (ι (G'.M a).1, (G'.M a).2)

/-- Mirror melons: obtained from an elementary graph by repeated insertion of elementary two-point graphs. -/
inductive MirrorMelon {R : ℕ} : {V : Type} → VGraph R V → Prop
  | elementary {V : Type} {G : VGraph R V} : Elementary G → MirrorMelon G
  | insert {V' V : Type} {G' : VGraph R V'} {G : VGraph R V} :
      MirrorMelon G' → Insertion G' G → MirrorMelon G

namespace Insertion
variable {R : ℕ} {V V' : Type} {G' : VGraph R V'} {G : VGraph R V} (D : Insertion G' G)
include D

/-- An old leg inside the new graph. -/
def up (a : V' × Fin (R + 1)) : V × Fin (R + 1) := (D.ι a.1, a.2)

theorem M_up_p : G.M (D.up D.p) = (D.y, D.k₀) := by
  have := congrArg G.M D.M_y₀; rw [G.M_invol] at this; exact this.symm
theorem M_up_q : G.M (D.up (G'.M D.p)) = (D.z, D.ψ D.k₀) := by
  have := congrArg G.M D.M_z₀; rw [G.M_invol] at this; exact this.symm
theorem M_z (k) (h : k ≠ D.k₀) : G.M (D.z, D.ψ k) = (D.y, k) := by
  have := congrArg G.M (D.M_y k h); rw [G.M_invol] at this; exact this.symm
theorem T_up (i a) : G.T i (D.up a) = D.up (G'.T i a) := by
  simp only [VGraph.T, up, D.τ_old]
theorem T_y (i k) : G.T i (D.y, k) = (D.y, G.τ D.y i k) := rfl
theorem T_z (i k) : G.T i (D.z, D.ψ k) = (D.z, D.ψ (G.τ D.y i k)) := by
  simp only [VGraph.T, D.colour]

/-- Case split for the legs of the new graph. -/
theorem legs {P : V × Fin (R + 1) → Prop} (h1 : ∀ k, P (D.y, k)) (h2 : ∀ k, P (D.z, D.ψ k))
    (h3 : ∀ a, P (D.up a)) (a) : P a := by
  obtain ⟨w, k⟩ := a
  rcases D.cover w with rfl | rfl | ⟨u, rfl⟩
  · exact h1 k
  · have := h2 (D.ψ.symm k); rwa [Equiv.apply_symm_apply] at this
  · exact h3 (u, k)

noncomputable def Q1 (q : Fin R × (V × Fin (R + 1))) : G'.AFace :=
  if h : ∃ u, D.ι u = q.2.1 then G'.face (q.1, (h.choose, q.2.2)) else G'.face (q.1, D.p)

theorem Q1_up (i a) : D.Q1 (i, D.up a) = G'.face (i, a) := by
  have h : ∃ u, D.ι u = D.ι a.1 := ⟨a.1, rfl⟩
  have h2 : h.choose = a.1 := D.ι_inj h.choose_spec
  have h3 : D.Q1 (i, D.up a) = G'.face (i, (h.choose, a.2)) := dif_pos h
  rw [h3, h2]
theorem Q1_y (i k) : D.Q1 (i, (D.y, k)) = G'.face (i, D.p) := dif_neg (fun ⟨u, hu⟩ => D.ι_y u hu)
theorem Q1_z (i k) : D.Q1 (i, (D.z, k)) = G'.face (i, D.p) := dif_neg (fun ⟨u, hu⟩ => D.ι_z u hu)

theorem Q1_mm (q) : D.Q1 (G.mm q) = D.Q1 q := by
  obtain ⟨i, a⟩ := q
  show D.Q1 (i, G.M a) = D.Q1 (i, a)
  induction a using D.legs with
  | h1 k =>
    by_cases hk : k = D.k₀
    · subst hk
      have h : G.M (D.y, D.k₀) = D.up D.p := D.M_y₀
      rw [h, D.Q1_up, D.Q1_y]
    · rw [D.M_y k hk, D.Q1_y, D.Q1_z]
  | h2 k =>
    by_cases hk : k = D.k₀
    · subst hk
      have h : G.M (D.z, D.ψ D.k₀) = D.up (G'.M D.p) := D.M_z₀
      rw [h, D.Q1_up, D.Q1_z]
      exact G'.face_mm (i, D.p)
    · rw [D.M_z k hk, D.Q1_y, D.Q1_z]
  | h3 a =>
    by_cases h1 : a = D.p
    · rw [h1, D.M_up_p, D.Q1_y, D.Q1_up]
    · by_cases h2 : a = G'.M D.p
      · rw [h2, D.M_up_q, D.Q1_z, D.Q1_up]
        exact (G'.face_mm (i, D.p)).symm
      · have h : G.M (D.up a) = D.up (G'.M a) := D.M_old a h1 h2
        rw [h, D.Q1_up, D.Q1_up]
        exact G'.face_mm (i, a)

theorem Q1_tt (q) : D.Q1 (G.tt q) = D.Q1 q := by
  obtain ⟨i, a⟩ := q
  show D.Q1 (i, G.T i a) = D.Q1 (i, a)
  induction a using D.legs with
  | h1 k => rw [D.T_y, D.Q1_y, D.Q1_y]
  | h2 k => rw [D.T_z, D.Q1_z, D.Q1_z]
  | h3 a => rw [D.T_up, D.Q1_up, D.Q1_up]; exact G'.face_tt (i, a)

noncomputable def Q2 (q : Fin R × (V × Fin (R + 1))) : Finset (Fin (R + 1)) :=
  if q.2.1 = D.y then {q.2.2, G.τ D.y q.1 q.2.2}
  else if q.2.1 = D.z then {D.ψ.symm q.2.2, G.τ D.y q.1 (D.ψ.symm q.2.2)}
  else {D.k₀, G.τ D.y q.1 D.k₀}

theorem Q2_y (i k) : D.Q2 (i, (D.y, k)) = {k, G.τ D.y i k} := by simp [Q2]
theorem Q2_z (i k) : D.Q2 (i, (D.z, D.ψ k)) = {k, G.τ D.y i k} := by simp [Q2, D.yz.symm]
theorem Q2_up (i a) : D.Q2 (i, D.up a) = {D.k₀, G.τ D.y i D.k₀} := by
  simp [Q2, up, D.ι_y, D.ι_z]

theorem Q2_mm (q) : D.Q2 (G.mm q) = D.Q2 q := by
  obtain ⟨i, a⟩ := q
  show D.Q2 (i, G.M a) = D.Q2 (i, a)
  induction a using D.legs with
  | h1 k =>
    by_cases hk : k = D.k₀
    · subst hk
      have h : G.M (D.y, D.k₀) = D.up D.p := D.M_y₀
      rw [h, D.Q2_up, D.Q2_y]
    · rw [D.M_y k hk, D.Q2_y, D.Q2_z]
  | h2 k =>
    by_cases hk : k = D.k₀
    · subst hk
      have h : G.M (D.z, D.ψ D.k₀) = D.up (G'.M D.p) := D.M_z₀
      rw [h, D.Q2_up, D.Q2_z]
    · rw [D.M_z k hk, D.Q2_y, D.Q2_z]
  | h3 a =>
    by_cases h1 : a = D.p
    · rw [h1, D.M_up_p, D.Q2_y, D.Q2_up]
    · by_cases h2 : a = G'.M D.p
      · rw [h2, D.M_up_q, D.Q2_z, D.Q2_up]
      · have h : G.M (D.up a) = D.up (G'.M a) := D.M_old a h1 h2
        rw [h, D.Q2_up, D.Q2_up]

theorem Q2_tt (q) : D.Q2 (G.tt q) = D.Q2 q := by
  obtain ⟨i, a⟩ := q
  show D.Q2 (i, G.T i a) = D.Q2 (i, a)
  induction a using D.legs with
  | h1 k => rw [D.T_y, D.Q2_y, D.Q2_y, G.τ_invol, pair_comm]
  | h2 k => rw [D.T_z, D.Q2_z, D.Q2_z, G.τ_invol, pair_comm]
  | h3 a => rw [D.T_up, D.Q2_up, D.Q2_up]

/-- Along the inserted piece the face of colour `i` goes from `G'.M p` to `p`. -/
theorem face_pq (i) : G.face (i, D.up (G'.M D.p)) = G.face (i, D.up D.p) := by
  have e1 : G.face (i, D.up D.p) = G.face (i, (D.y, D.k₀)) := by
    rw [← D.M_up_p]; exact (G.face_mm (i, D.up D.p)).symm
  have e2 : G.face (i, D.up (G'.M D.p)) = G.face (i, (D.z, D.ψ D.k₀)) := by
    rw [← D.M_up_q]; exact (G.face_mm (i, _)).symm
  have e3 : G.face (i, (D.y, D.k₀)) = G.face (i, (D.y, G.τ D.y i D.k₀)) :=
    (G.face_tt (i, (D.y, D.k₀))).symm
  have e4 : G.face (i, (D.z, D.ψ D.k₀)) = G.face (i, (D.z, D.ψ (G.τ D.y i D.k₀))) := by
    rw [← D.T_z]; exact (G.face_tt (i, _)).symm
  have e5 : G.face (i, (D.y, G.τ D.y i D.k₀)) = G.face (i, (D.z, D.ψ (G.τ D.y i D.k₀))) := by
    rw [← D.M_y _ (G.τ_ne _ _ _)]; exact (G.face_mm (i, _)).symm
  rw [e1, e2, e3, e4, e5]

theorem face_up {r s : Fin R × (V' × Fin (R + 1))} (h : G'.face r = G'.face s) :
    G.face (r.1, D.up r.2) = G.face (s.1, D.up s.2) := by
  refine G'.face_lift (fun r => G.face (r.1, D.up r.2)) ?_ ?_ h
  · rintro ⟨i, a⟩
    show G.face (i, D.up (G'.M a)) = G.face (i, D.up a)
    by_cases h1 : a = D.p
    · rw [h1]; exact D.face_pq i
    · by_cases h2 : a = G'.M D.p
      · rw [h2, G'.M_invol]; exact (D.face_pq i).symm
      · have h : G.M (D.up a) = D.up (G'.M a) := D.M_old a h1 h2
        rw [← h]; exact G.face_mm (i, D.up a)
  · rintro ⟨i, a⟩
    show G.face (i, D.up (G'.T i a)) = G.face (i, D.up a)
    rw [← D.T_up]; exact G.face_tt (i, D.up a)

variable [Fintype V] [Fintype V']

theorem card_eq : Fintype.card V = Fintype.card V' + 2 := by
  have h : (univ : Finset V) = univ.image D.ι ∪ {D.y, D.z} := by
    ext w
    simp only [mem_univ, mem_union, mem_image, true_and, mem_insert, mem_singleton, true_iff]
    rcases D.cover w with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hd : Disjoint (univ.image D.ι) {D.y, D.z} := by
    refine disjoint_left.2 (fun w h1 h2 => ?_)
    obtain ⟨u, -, rfl⟩ := mem_image.1 h1
    rcases mem_insert.1 h2 with h | h
    · exact D.ι_y u h
    · exact D.ι_z u (mem_singleton.1 h)
  rw [← card_univ, h, card_union_of_disjoint hd, card_image_of_injective _ D.ι_inj, card_pair D.yz,
    card_univ]

noncomputable def old : Finset G.AFace :=
  univ.image (fun q' : G'.AFace =>
    G.face ((Function.surjInv G'.face_surj q').1, D.up (Function.surjInv G'.face_surj q').2))

theorem card_old : D.old.card = Fintype.card G'.AFace := by
  rw [old, card_image_of_injective _ ?_, card_univ]
  intro q1 q2 h
  have h2 := G.face_lift D.Q1 D.Q1_mm D.Q1_tt h
  rw [D.Q1_up, D.Q1_up] at h2
  have e := Function.surjInv_eq G'.face_surj
  exact (e q1).symm.trans (h2.trans (e q2))

theorem mem_old (q : G.AFace) : q ∈ D.old ↔ ∃ i a, G.face (i, D.up a) = q := by
  rw [old, mem_image]
  constructor
  · rintro ⟨q', -, h⟩; exact ⟨_, _, h⟩
  · rintro ⟨i, a, h⟩
    refine ⟨G'.face (i, a), mem_univ _, ?_⟩
    rw [← h]
    exact D.face_up (Function.surjInv_eq G'.face_surj _)

/-- The turns at `y` that avoid the leg `k₀`. -/
noncomputable def S : Finset (Fin R × Fin (R + 1)) :=
  univ.filter (fun s => s.2 ≠ D.k₀ ∧ G.τ D.y s.1 s.2 ≠ D.k₀)

theorem card_S : D.S.card + 2 * R = R * (R + 1) := by
  have h : D.Sᶜ = univ.image (fun i : Fin R => (i, D.k₀)) ∪
      univ.image (fun i : Fin R => (i, G.τ D.y i D.k₀)) := by
    ext ⟨i, k⟩
    simp only [S, mem_compl, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      by_cases h1 : k = D.k₀
      · exact Or.inl ⟨i, rfl, h1.symm⟩
      · right
        refine ⟨i, rfl, ?_⟩
        have h2 : G.τ D.y i k = D.k₀ := by by_contra h2; exact h ⟨h1, h2⟩
        rw [← h2, G.τ_invol]
    · rintro (⟨j, rfl, h⟩ | ⟨j, rfl, h⟩) ⟨h1, h2⟩
      · exact h1 h.symm
      · exact h2 (by rw [← h, G.τ_invol])
  have hd : Disjoint (univ.image (fun i : Fin R => (i, D.k₀)))
      (univ.image (fun i : Fin R => (i, G.τ D.y i D.k₀))) := by
    refine disjoint_left.2 (fun s h1 h2 => ?_)
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    obtain ⟨j, -, h3⟩ := mem_image.1 h2
    exact G.τ_ne D.y j D.k₀ (congrArg Prod.snd h3)
  have h1 := card_add_card_compl D.S
  rw [h, card_union_of_disjoint hd, card_image_of_injective _ (fun i j h => congrArg Prod.fst h),
    card_image_of_injective _ (fun i j h => congrArg Prod.fst h), card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  omega

theorem two_new : 2 * D.oldᶜ.card = D.S.card := by
  have hmaps : ∀ s ∈ D.S, G.face (s.1, (D.y, s.2)) ∈ D.oldᶜ := by
    rintro ⟨i, k⟩ hs
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    rw [mem_compl, D.mem_old]
    rintro ⟨j, a, h⟩
    have h3 : j = i := G.face_fst h
    subst h3
    have h4 := G.face_lift D.Q2 D.Q2_mm D.Q2_tt h
    rw [D.Q2_up, D.Q2_y] at h4
    have h5 : k ∈ ({D.k₀, G.τ D.y j D.k₀} : Finset _) := h4 ▸ mem_insert_self _ _
    rcases mem_insert.1 h5 with h6 | h6
    · exact h1 h6
    · refine h2 ?_
      show G.τ D.y j k = D.k₀
      rw [mem_singleton.1 h6, G.τ_invol]
  have hrep : ∀ q ∈ D.oldᶜ, ∃ i k, (i, k) ∈ D.S ∧ G.face (i, (D.y, k)) = q := by
    intro q hq
    rw [mem_compl, D.mem_old] at hq
    have hy : ∀ i k, G.face (i, (D.y, k)) = q → (i, k) ∈ D.S := by
      intro i k h
      have h0 : k ≠ D.k₀ := by
        rintro rfl
        refine hq ⟨i, D.p, ?_⟩
        rw [← h, ← D.M_up_p]; exact (G.face_mm (i, D.up D.p)).symm
      refine mem_filter.2 ⟨mem_univ _, h0, fun h2 => ?_⟩
      refine hq ⟨i, D.p, ?_⟩
      have h3 : G.face (i, D.up D.p) = G.face (i, (D.y, D.k₀)) := by
        rw [← D.M_up_p]; exact (G.face_mm (i, D.up D.p)).symm
      have h4 : G.face (i, (D.y, D.k₀)) = G.face (i, (D.y, k)) := by
        have : G.T i (D.y, k) = (D.y, D.k₀) := Prod.ext rfl h2
        rw [← this]; exact G.face_tt (i, (D.y, k))
      rw [h3, h4, h]
    obtain ⟨⟨i, a⟩, h⟩ := G.face_surj q
    induction a using D.legs with
    | h1 k => exact ⟨i, k, hy i k h, h⟩
    | h2 k =>
      by_cases hk : k = D.k₀
      · exfalso
        refine hq ⟨i, G'.M D.p, ?_⟩
        rw [← h, hk, ← D.M_up_q]; exact (G.face_mm (i, _)).symm
      · have h1 : G.face (i, (D.y, k)) = q := by
          rw [← h, ← D.M_y k hk]; exact (G.face_mm (i, _)).symm
        exact ⟨i, k, hy i k h1, h1⟩
    | h3 a => exact absurd ⟨i, a, h⟩ hq
  have h1 : D.S.card = ∑ q ∈ D.oldᶜ, (D.S.filter (fun s => G.face (s.1, (D.y, s.2)) = q)).card :=
    card_eq_sum_card_fiberwise (f := fun s => G.face (s.1, (D.y, s.2)))
      (fun s hs => mem_coe.2 (hmaps s (mem_coe.1 hs)))
  have h2 : ∀ q ∈ D.oldᶜ, (D.S.filter (fun s => G.face (s.1, (D.y, s.2)) = q)).card = 2 := by
    intro q hq
    obtain ⟨i, k, hs, h⟩ := hrep q hq
    have h3 : D.S.filter (fun s => G.face (s.1, (D.y, s.2)) = q) = {(i, k), (i, G.τ D.y i k)} := by
      ext ⟨j, l⟩
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h4⟩
        have h5 : j = i := G.face_fst (h4.trans h.symm)
        subst h5
        have h6 := G.face_lift D.Q2 D.Q2_mm D.Q2_tt (h4.trans h.symm)
        rw [D.Q2_y, D.Q2_y] at h6
        have h7 : l ∈ ({k, G.τ D.y j k} : Finset _) := h6 ▸ mem_insert_self _ _
        rcases mem_insert.1 h7 with h8 | h8
        · exact Or.inl (Prod.ext rfl h8)
        · exact Or.inr (Prod.ext rfl (mem_singleton.1 h8))
      · rintro (h4 | h4)
        · rw [h4]; exact ⟨hs, h⟩
        · rw [h4]
          obtain ⟨-, h5, h6⟩ := mem_filter.1 hs
          refine ⟨mem_filter.2 ⟨mem_univ _, h6, ?_⟩, ?_⟩
          · show G.τ D.y i (G.τ D.y i k) ≠ D.k₀
            rw [G.τ_invol]; exact h5
          · rw [← h]; exact G.face_tt (i, (D.y, k))
    rw [h3, card_pair]
    exact fun h4 => G.τ_ne D.y i k (congrArg Prod.snd h4).symm
  rw [h1, sum_const_nat h2, mul_comm]

/-- **An insertion adds `R(R-1)/2` faces.** -/
theorem numFaces_eq : 2 * G.numFaces = 2 * G'.numFaces + R * (R - 1) := by
  have h1 := D.two_new
  have h2 := D.card_S
  have h3 := D.card_old
  have h4 := card_add_card_compl D.old
  have e : ∀ {W : Type} [Fintype W] (H : VGraph R W), H.numFaces = Fintype.card H.AFace := by
    intro W _ H
    rw [← Nat.card_eq_fintype_card, Nat.card_sigma, VGraph.numFaces]
  rw [e G, e G']
  have h5 : R * (R + 1) = R * (R - 1) + 2 * R := by
    cases R with
    | zero => rfl
    | succ r => simp only [Nat.add_sub_cancel]; ring
  omega

end Insertion

theorem Elementary.numFaces_eq {R : ℕ} {V : Type} [Fintype V] {G : VGraph R V} (D : Elementary G) :
    2 * G.numFaces = R * (R + 1) := by
  have M_z : ∀ k, G.M (D.z, D.ψ k) = (D.y, k) := fun k => by
    have := congrArg G.M (D.M_y k); rw [G.M_invol] at this; exact this.symm
  have legs : ∀ {P : V × Fin (R + 1) → Prop}, (∀ k, P (D.y, k)) → (∀ k, P (D.z, D.ψ k)) → ∀ a, P a := by
    rintro P h1 h2 ⟨w, k⟩
    rcases D.cover w with rfl | rfl
    · exact h1 k
    · have := h2 (D.ψ.symm k); rwa [Equiv.apply_symm_apply] at this
  let Q : Fin R × (V × Fin (R + 1)) → Finset (Fin (R + 1)) := fun q =>
    if q.2.1 = D.y then {q.2.2, G.τ D.y q.1 q.2.2} else {D.ψ.symm q.2.2, G.τ D.y q.1 (D.ψ.symm q.2.2)}
  have Qy : ∀ i k, Q (i, (D.y, k)) = {k, G.τ D.y i k} := fun i k => by simp [Q]
  have Qz : ∀ i k, Q (i, (D.z, D.ψ k)) = {k, G.τ D.y i k} := fun i k => by simp [Q, D.yz.symm]
  have Qm : ∀ q, Q (G.mm q) = Q q := by
    rintro ⟨i, a⟩
    show Q (i, G.M a) = Q (i, a)
    revert a
    refine legs (fun k => ?_) (fun k => ?_)
    · rw [D.M_y, Qy, Qz]
    · rw [M_z, Qy, Qz]
  have Qt : ∀ q, Q (G.tt q) = Q q := by
    rintro ⟨i, a⟩
    show Q (i, G.T i a) = Q (i, a)
    revert a
    refine legs (fun k => ?_) (fun k => ?_)
    · have : G.T i (D.y, k) = (D.y, G.τ D.y i k) := rfl
      rw [this, Qy, Qy, G.τ_invol, pair_comm]
    · have : G.T i (D.z, D.ψ k) = (D.z, D.ψ (G.τ D.y i k)) := Prod.ext rfl (D.colour i k)
      rw [this, Qz, Qz, G.τ_invol, pair_comm]
  have hrep : ∀ q, ∃ i k, G.face (i, (D.y, k)) = q := by
    intro q
    obtain ⟨⟨i, a⟩, h⟩ := G.face_surj q
    revert h; revert a
    refine legs (fun k h => ⟨i, k, h⟩) (fun k h => ⟨i, k, ?_⟩)
    rw [← h, ← D.M_y k]; exact (G.face_mm (i, _)).symm
  have h1 : (univ : Finset (Fin R × Fin (R + 1))).card = ∑ q ∈ (univ : Finset G.AFace),
      (univ.filter (fun s : Fin R × Fin (R + 1) => G.face (s.1, (D.y, s.2)) = q)).card :=
    card_eq_sum_card_fiberwise (f := fun s : Fin R × Fin (R + 1) => G.face (s.1, (D.y, s.2)))
      (fun s _ => mem_coe.2 (mem_univ _))
  have h2 : ∀ q ∈ (univ : Finset G.AFace),
      (univ.filter (fun s : Fin R × Fin (R + 1) => G.face (s.1, (D.y, s.2)) = q)).card = 2 := by
    intro q _
    obtain ⟨i, k, h⟩ := hrep q
    have h3 : univ.filter (fun s : Fin R × Fin (R + 1) => G.face (s.1, (D.y, s.2)) = q)
        = {(i, k), (i, G.τ D.y i k)} := by
      ext ⟨j, l⟩
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h4⟩
        have h5 : j = i := G.face_fst (h4.trans h.symm)
        subst h5
        have h6 := G.face_lift Q Qm Qt (h4.trans h.symm)
        rw [Qy, Qy] at h6
        have h7 : l ∈ ({k, G.τ D.y j k} : Finset _) := h6 ▸ mem_insert_self _ _
        rcases mem_insert.1 h7 with h8 | h8
        · exact Or.inl (Prod.ext rfl h8)
        · exact Or.inr (Prod.ext rfl (mem_singleton.1 h8))
      · rintro (h4 | h4)
        · rw [h4]; exact ⟨mem_univ _, h⟩
        · rw [h4]
          refine ⟨mem_univ _, ?_⟩
          rw [← h]; exact G.face_tt (i, (D.y, k))
    rw [h3, card_pair]
    exact fun h4 => G.τ_ne D.y i k (congrArg Prod.snd h4).symm
  rw [sum_const_nat h2, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  rw [h1, VGraph.numFaces, ← Nat.card_sigma, Nat.card_eq_fintype_card, mul_comm]

end QGMel
