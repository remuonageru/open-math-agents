import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-! Split the two-anchor pentagon case according to the number of vertices with one neighbour on the pentagon. -/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

/-- At most six vertices have a unique neighbour on the specified dominating pentagon. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i, G.Adj x (v i)) →
    (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)) → (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (v i)).card ≤ 6 →
    (∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ))

/-- Exactly seven vertices have a unique neighbour on the specified dominating pentagon. -/
def H2 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i, G.Adj x (v i)) →
    (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)) → (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (v i)).card = 7 →
    (∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ))

/-- Exactly eight vertices have a unique neighbour on the specified dominating pentagon. -/
def H3 : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j,w i j
    let S := ∑ i,d i
    200 ≤ S → S ≤ 242 →
    (∀ i, 2*(∑ j,w i j*d j)+51 ≤ S) →
    (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
      (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
      (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
    (∀ p q, G.Adj p q → ¬∃ g : Fin 25 → Fin 5,
      ∀ i, i≠p → i≠q → ∀ j, j≠p → j≠q → G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
    ∀ v : Fin 5 → Fin 25, (∀ i : Fin 5, G.Adj (v i) (v (i+1))) → (∀ x : Fin 25, ∃ i, G.Adj x (v i)) →
    (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)) → (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (v i)).card = 8 →
    (∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ))

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  intro small seven eight G tri
  dsimp only
  intro low high rooted induced deleted v cyc dom supp bound
  let E := (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (v i)).card
  change E ≤ 8 at bound
  by_cases h : E ≤ 6
  · exact small G tri low high rooted induced deleted v cyc dom supp h
  by_cases h7 : E = 7
  · exact seven G tri low high rooted induced deleted v cyc dom supp h7
  exact eight G tri low high rooted induced deleted v cyc dom supp (by change E=8; omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H1_R1
