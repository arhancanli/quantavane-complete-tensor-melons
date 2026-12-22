import QGMelMain
import Mathlib.Data.Fin.VecNotation

/-! # Controls: `K_4` with one and two bubbles, faces counted from the definition by `decide` -/

namespace QGMel
open Finset

namespace VGraph
variable {R : ℕ} {V : Type} (G : VGraph R V)

theorem mk_iter (i : Fin R) (a) (n : ℕ) :
    Quot.mk (G.faceRel i) ((fun b => G.M (G.T i b))^[n] a) = Quot.mk (G.faceRel i) a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    exact ((Quot.sound (r := G.faceRel i) (Or.inr rfl)).trans
      (Quot.sound (r := G.faceRel i) (Or.inl rfl))).symm

/-- Counting faces with a representative of each face. -/
theorem numFaces_of_rep [Fintype V] [DecidableEq V] (N : ℕ)
    (rep : Fin R → V × Fin (R + 1) → V × Fin (R + 1))
    (h1 : ∀ i a, rep i (G.M a) = rep i a) (h2 : ∀ i a, rep i (G.T i a) = rep i a)
    (h3 : ∀ i a, ∃ n ∈ range N, (fun b => G.M (G.T i b))^[n] a = rep i a ∨
      G.M ((fun b => G.M (G.T i b))^[n] a) = rep i a) :
    G.numFaces = ∑ i, (univ.image (rep i)).card := by
  refine sum_congr rfl (fun i _ => ?_)
  have h4 : ∀ a, Quot.mk (G.faceRel i) a = Quot.mk (G.faceRel i) (rep i a) := by
    intro a
    obtain ⟨n, -, h | h⟩ := h3 i a
    · rw [← h]; exact (G.mk_iter i a n).symm
    · rw [← h]
      exact (G.mk_iter i a n).symm.trans (Quot.sound (r := G.faceRel i) (Or.inl rfl))
  let F : G.Face i → {x // x ∈ univ.image (rep i)} :=
    Quot.lift (fun a => ⟨rep i a, mem_image_of_mem _ (mem_univ a)⟩) (by
      rintro a b (rfl | rfl)
      · exact Subtype.ext (h1 i a).symm
      · exact Subtype.ext (h2 i a).symm)
  have hF : Function.Bijective F := by
    constructor
    · intro p q
      obtain ⟨a, rfl⟩ := Quot.exists_rep p
      obtain ⟨b, rfl⟩ := Quot.exists_rep q
      intro h
      have h5 : rep i a = rep i b := congrArg Subtype.val h
      rw [h4 a, h4 b, h5]
    · rintro ⟨x, hx⟩
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact ⟨Quot.mk _ a, rfl⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- First leg, in the order of the list, on the face of colour `i` through `a`. -/
def rep₀ {v : ℕ} (G : VGraph 3 (Fin v)) (i : Fin 3) (a : Fin v × Fin 4) : Fin v × Fin 4 :=
  (((List.finRange v).flatMap (fun x => (List.finRange 4).map (fun k => (x, k)))).find? (fun c =>
    (List.range (4 * v)).any (fun n => (fun b => G.M (G.T i b))^[n] a = c ∨
      G.M ((fun b => G.M (G.T i b))^[n] a) = c))).getD a
end VGraph

/-- The only edge colouring of `K_4`. -/
def k4 : Fin 3 → Fin 4 → Fin 4 := ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- A graph with bubbles `K_4` from its matching. -/
def ofM {v : ℕ} (M : Fin v × Fin 4 → Fin v × Fin 4) (h1 : ∀ a, M (M a) = a) (h2 : ∀ a, M a ≠ a) :
    VGraph 3 (Fin v) where
  M := M
  M_invol := h1
  M_ne := h2
  τ _ := k4
  τ_invol _ := by decide
  τ_ne _ := by decide
  τ_pair _ := by unfold ExistsUnique; decide

/-- One bubble, the legs joined along the colour `c`. -/
def one (c : Fin 3) : VGraph 3 (Fin 1) :=
  ofM (fun a => (a.1, k4 c a.2)) (by revert c; decide) (by revert c; decide)
/-- Two bubbles, `(0,k)` joined to `(1, σ k)`. -/
def two (σ : Fin 4 → Fin 4) (h : ∀ k, σ (σ k) = k) : VGraph 3 (Fin 2) :=
  ofM (fun a => (1 - a.1, σ a.2)) (by
    have h1 : ∀ x : Fin 2, 1 - (1 - x) = x := by decide
    rintro ⟨x, k⟩; exact Prod.ext (h1 x) (h k)) (by
    have h1 : ∀ x : Fin 2, 1 - x ≠ x := by decide
    rintro ⟨x, k⟩ h2; exact h1 x (congrArg Prod.fst h2))

/-- `v = 1`: every matching gives 4 faces, below `3 + 3/2`. -/
theorem one_faces : ∀ c, (one c).numFaces = 4 := by
  intro c
  rw [(one c).numFaces_of_rep 4 (one c).rep₀ (by revert c; decide +kernel)
    (by revert c; decide +kernel) (by revert c; decide +kernel)]
  revert c; decide +kernel

/-- `v = 2`: the mirror graph has 6 faces, which is the bound. -/
theorem two_id_faces : (two id (fun _ => rfl)).numFaces = 6 := by
  rw [(two id (fun _ => rfl)).numFaces_of_rep 8 (two id (fun _ => rfl)).rep₀ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- `v = 2`, legs 0 and 1 exchanged (not a colour automorphism): 4 faces, below the bound. -/
theorem two_swap_faces : (two ![1, 0, 2, 3] (by decide)).numFaces = 4 := by
  rw [(two ![1, 0, 2, 3] (by decide)).numFaces_of_rep 8 (two ![1, 0, 2, 3] (by decide)).rep₀
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- The mirror graph is a mirror melon in the sense of the definition, and the other graph is not. -/
theorem two_id_melon : MirrorMelon (two id (fun _ => rfl)) :=
  .elementary
    { y := 0
      z := 1
      ψ := Equiv.refl _
      yz := by decide
      cover := by decide
      colour := fun _ _ => rfl
      M_y := fun _ => rfl }

theorem two_swap_not_melon : ¬ MirrorMelon (two ![1, 0, 2, 3] (by decide)) := by
  intro h
  have := h.eq (by norm_num)
  rw [two_swap_faces, Fintype.card_fin] at this
  omega

end QGMel

#print axioms QGMel.one_faces
#print axioms QGMel.two_id_faces
#print axioms QGMel.two_swap_faces
#print axioms QGMel.two_swap_not_melon
