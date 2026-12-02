import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-! Exhaust the canonical sizes for the specified number of vertices with exactly one neighbour on the dominating pentagon. -/

-- General

/- Fifteen vertex cells of a graph with a dominating pentagon and arbitrary
exceptional edges. The five roots are distinguished from the regular cells. -/
namespace PentagonGeneral
open SimpleGraph Finset
open scoped Classical

abbrev Vertex := Fin 25
abbrev Cell := Fin 15
abbrev Phase := Fin 5

def rootCell (i : Phase) : Cell := ⟨i.val, by omega⟩
def coreCell (i : Phase) : Cell := ⟨5+i.val, by omega⟩
def excCell (i : Phase) : Cell := ⟨10+i.val, by omega⟩
def anchor (a : Cell) : Phase := ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩

def cycleMask (i : Phase) : Finset Phase := univ.filter fun j => j=i+1 ∨ i=j+1

def cellMask (a : Cell) : Finset Phase :=
  if a.val<10 then cycleMask (anchor a) else {anchor a}

def fixedEdge (a b : Cell) : Bool := decide
  ((a.val<5 ∧ anchor a ∈ cellMask b) ∨ (b.val<5 ∧ anchor b ∈ cellMask a))

def variableEdge (a b : Cell) : Bool := decide
  (5≤a.val ∧ 5≤b.val ∧ Disjoint (cellMask a) (cellMask b))

structure Cellulation (G : SimpleGraph Vertex) (v : Phase → Vertex) (g : Vertex → Cell) : Prop where
  root : ∀ i x, g x = rootCell i ↔ x = v i
  neighbors : ∀ x i, G.Adj x (v i) ↔ i ∈ cellMask (g x)

private theorem mask_root : ∀ i, cellMask (rootCell i) = cycleMask i := by decide +kernel
private theorem mask_core : ∀ i, cellMask (coreCell i) = cycleMask i := by decide +kernel
private theorem mask_exc : ∀ i, cellMask (excCell i) = {i} := by decide +kernel
private theorem root_case : ∀ a : Cell, a.val<5 → a=rootCell (anchor a) := by decide +kernel
private theorem core_not_root : ∀ a b, coreCell a ≠ rootCell b := by decide +kernel
private theorem exc_not_root : ∀ a b, excCell a ≠ rootCell b := by decide +kernel
private theorem root_eq : ∀ a b, rootCell a=rootCell b ↔ a=b := by decide +kernel

/-- The five cycle vertices are distinct even though the hypotheses give only a closed walk. -/
theorem classify (G : SimpleGraph Vertex) (htri : G.CliqueFree 3)
    (v : Phase → Vertex) (hcycle : ∀ i, G.Adj (v i) (v (i+1)))
    (hdom : ∀ x, ∃ i, G.Adj x (v i)) : ∃ g, Cellulation G v g := by
  classical
  let T (x : Vertex) := univ.filter fun i : Phase => G.Adj x (v i)
  have mem (x i) : i ∈ T x ↔ G.Adj x (v i) := by simp [T]
  have separate x : ∀ i ∈ T x, i+1 ∉ T x := by
    intro i hi hj
    exact htri _ (is3Clique_triple_iff.mpr ⟨(mem x i).mp hi,(mem x _).mp hj,hcycle i⟩)
  have characterize : ∀ (i : Phase) (s : Finset Phase), (∀ j ∈ s, j+1 ∉ s) →
      i+1 ∈ s → i-1 ∈ s → s = cycleMask i := by decide +kernel
  have tv (i : Phase) : T (v i) = cycleMask i := by
    apply characterize i _ (separate _) ((mem _ _).mpr (hcycle i))
    apply (mem _ _).mpr
    simpa using (hcycle (i-1)).symm
  have uniqueMask : ∀ a b, cycleMask a=cycleMask b → a=b := by decide +kernel
  have vinj : Function.Injective v := by
    intro i j he
    apply uniqueMask i j
    rw [← tv, ← tv, he]
  have casesMask : ∀ s : Finset Phase, s.Nonempty → (∀ j ∈ s, j+1 ∉ s) →
      (∃ i, s={i}) ∨ ∃ i, s=cycleMask i := by decide +kernel
  have pick (x : Vertex) : ∃ a, (∀ i, a = rootCell i ↔ x = v i) ∧ T x=cellMask a := by
    by_cases h : ∃ i, x=v i
    · obtain ⟨i,rfl⟩ := h
      exact ⟨rootCell i,fun j => (root_eq i j).trans vinj.eq_iff.symm,(tv i).trans (mask_root i).symm⟩
    · obtain ⟨j,hj⟩ := hdom x
      rcases casesMask (T x) ⟨j,(mem x j).mpr hj⟩ (separate x) with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact ⟨excCell i,fun j => iff_of_false (exc_not_root i j) (fun he => h ⟨j,he⟩),hi.trans (mask_exc i).symm⟩
      · exact ⟨coreCell i,fun j => iff_of_false (core_not_root i j) (fun he => h ⟨j,he⟩),hi.trans (mask_core i).symm⟩
  choose g hg using pick
  exact ⟨g,fun i x => (hg x).1 i,fun x i => (mem x i).symm.trans (by rw [(hg x).2])⟩

theorem fixed_adj {G v g} (h : Cellulation G v g) {x y : Vertex}
    (hf : fixedEdge (g x) (g y) = true) : G.Adj x y := by
  rcases of_decide_eq_true hf with ⟨hx,hi⟩ | ⟨hy,hi⟩
  · have hx' := (h.root (anchor (g x)) x).1 (root_case _ hx)
    exact hx' ▸ ((h.neighbors y _).2 hi).symm
  · have hy' := (h.root (anchor (g y)) y).1 (root_case _ hy)
    exact hy' ▸ (h.neighbors x _).2 hi

theorem unique_exc {G v g} (h : Cellulation G v g) (x : Vertex)
    (hx : 10 ≤ (g x).val) : ∃! i, G.Adj x (v i) := by
  have hm : cellMask (g x) = {anchor (g x)} := if_neg (by omega)
  refine ⟨anchor (g x), (h.neighbors _ _).2 (by simp [hm]), ?_⟩
  intro j hj
  simpa [hm] using (h.neighbors _ _).1 hj

/-- Every graph edge belongs to one of the 20 forced or 30 variable cell pairs. -/
theorem edge_allowed {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    {x y : Vertex} (hxy : G.Adj x y) : fixedEdge (g x) (g y) = true ∨ variableEdge (g x) (g y) = true := by
  by_cases hx : (g x).val < 5
  · left; apply decide_eq_true
    left; refine ⟨hx,(h.neighbors _ _).1 ?_⟩
    exact (h.root _ _).1 (root_case _ hx) ▸ hxy.symm
  by_cases hy : (g y).val < 5
  · left; apply decide_eq_true
    right; refine ⟨hy,(h.neighbors _ _).1 ?_⟩
    exact (h.root _ _).1 (root_case _ hy) ▸ hxy
  right
  apply decide_eq_true
  refine ⟨by omega,by omega,Finset.disjoint_left.mpr ?_⟩
  intro i hi hj
  exact htri _ (is3Clique_triple_iff.mpr ⟨hxy,(h.neighbors _ _).2 hi,(h.neighbors _ _).2 hj⟩)

def fiber (g : Vertex → Cell) (a : Cell) : Finset Vertex := univ.filter fun x => g x=a

def cellSize (g : Vertex → Cell) (a : Cell) := (fiber g a).card

noncomputable def cellEdges (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) : ℕ :=
  ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, if G.Adj x y then 1 else 0

@[simp] theorem mem_fiber {g : Vertex → Cell} {x : Vertex} {a : Cell} :
    x ∈ fiber g a ↔ g x=a := by simp [fiber]

theorem root_size {G v g} (h : Cellulation G v g) (i : Phase) : cellSize g (rootCell i)=1 := by
  have e : fiber g (rootCell i) = {v i} := by ext x; simp [h.root]
  simp [cellSize,e]

theorem fiber_sum (g : Vertex → Cell) (f : Vertex → ℕ) :
    (∑ a, ∑ x ∈ fiber g a, f x) = ∑ x, f x := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem total_size (g : Vertex → Cell) : ∑ a, cellSize g a = 25 := by
  simpa [cellSize] using fiber_sum g (fun _ => 1)

theorem root_fibers_disjoint {G v g} (h : Cellulation G v g) : Function.Injective v := by
  intro i j he
  apply (root_eq _ _).mp
  have hi := (h.root i (v i)).mpr rfl
  have hj := (h.root j (v i)).mpr he
  exact hi.symm.trans hj

theorem cell_edges_symm (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) :
    cellEdges G g a b = cellEdges G g b a := by
  unfold cellEdges
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  rw [G.adj_comm]

theorem cell_edges_le (G : SimpleGraph Vertex) (g : Vertex → Cell) (a b : Cell) :
    cellEdges G g a b ≤ cellSize g a * cellSize g b := by
  calc
    _ ≤ ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, 1 := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; split <;> omega
    _ = _ := by simp [cellSize]

theorem fixed_count {G v g} (h : Cellulation G v g) (a b : Cell) (hf : fixedEdge a b = true) :
    cellEdges G g a b = cellSize g a * cellSize g b := by
  calc
    _ = ∑ x ∈ fiber g a, ∑ y ∈ fiber g b, 1 := by
      apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
      exact if_pos (fixed_adj h (by rwa [mem_fiber.mp hx,mem_fiber.mp hy]))
    _ = _ := by simp [cellSize]

theorem impossible_count {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (a b : Cell) (hf : fixedEdge a b = false) (hv : variableEdge a b = false) :
    cellEdges G g a b = 0 := by
  apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
  apply if_neg; intro he
  have ha := edge_allowed h htri he
  simp [mem_fiber.mp hx,mem_fiber.mp hy,hf,hv] at ha

/-- Move any test on two cell labels outside both vertex sums. `P` need not be symmetric. -/
theorem count_where (G : SimpleGraph Vertex) (g : Vertex → Cell) (P : Cell → Cell → Prop) [DecidableRel P] :
    (∑ x, ∑ y, if G.Adj x y ∧ P (g x) (g y) then 1 else 0) =
      ∑ a, ∑ b, if P a b then cellEdges G g a b else 0 := by
  classical
  let F (x y : Vertex) : ℕ := if G.Adj x y ∧ P (g x) (g y) then 1 else 0
  change (∑ x, ∑ y, F x y) = _
  rw [← fiber_sum g (fun x => ∑ y, F x y)]
  apply sum_congr rfl; intro a _
  calc
    _ = ∑ x ∈ fiber g a, ∑ b, ∑ y ∈ fiber g b, F x y := by
      apply sum_congr rfl; intro x _; exact (fiber_sum g (F x)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro b _
      by_cases ok : P a b
      · rw [if_pos ok]
        apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
        simp [F,mem_fiber.mp hx,mem_fiber.mp hy,ok]
      · rw [if_neg ok]
        apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
        simp [F,mem_fiber.mp hx,mem_fiber.mp hy,ok]

/-- Twice the number of monochromatic edges for the cut induced by `paint`. -/
theorem cut_cost (G : SimpleGraph Vertex) (g : Vertex → Cell) (paint : Cell → Bool) :
    (∑ x, ∑ y, if G.Adj x y ∧ paint (g x)=paint (g y) then 1 else 0) =
      ∑ a, ∑ b, if paint a=paint b then cellEdges G g a b else 0 := by
  exact count_where G g (fun a b => paint a=paint b)

/-- The original vertex set behind a chosen set of cells. -/
def chosenVertices (g : Vertex → Cell) (keep : Cell → Bool) : Finset Vertex :=
  univ.filter fun x => keep (g x)

/-- Number of twice-counted graph edges induced by the chosen cells. -/
theorem induced_cost (G : SimpleGraph Vertex) (g : Vertex → Cell) (keep : Cell → Bool) :
    (∑ x ∈ chosenVertices g keep, ∑ y ∈ chosenVertices g keep, if G.Adj x y then 1 else 0) =
    ∑ a, ∑ b, if keep a = true ∧ keep b = true then cellEdges G g a b else 0 := by
  rw [← count_where G g (fun a b => keep a = true ∧ keep b = true)]
  simp only [chosenVertices,sum_filter]
  apply sum_congr rfl; intro x _
  by_cases hx : keep (g x) = true
  · simp only [hx,if_true,true_and]
    apply sum_congr rfl; intro y _
    by_cases hy : keep (g y) = true <;> simp [hy]
  · simp [hx]

/-- A proper coloring on the selected part of the template pulls back to one on `G`. -/
theorem chosen_proper {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (paint keep : Cell → Bool)
    (hproper : ∀ a b, keep a = true → keep b = true →
      (fixedEdge a b = true ∨ variableEdge a b = true) → paint a ≠ paint b) :
    ∀ x ∈ chosenVertices g keep, ∀ y ∈ chosenVertices g keep, G.Adj x y → paint (g x) ≠ paint (g y) := by
  intro x hx y hy he
  exact hproper _ _ ((Finset.mem_filter.mp hx).2) ((Finset.mem_filter.mp hy).2) (edge_allowed h htri he)

/-- Unordered edges of the compressed graph, listed in certificate order: five core-core,
fifteen exceptional-core, ten cross-anchor exceptional pairs, five root-root, ten root-core, and five root-exceptional pairs. -/
def edgePair : Fin 50 → Cell × Cell := ![
  (5,6), (6,7), (7,8), (8,9), (9,5),
  (10,5), (10,7), (10,8), (11,6), (11,8),
  (11,9), (12,7), (12,9), (12,5), (13,8),
  (13,5), (13,6), (14,9), (14,6), (14,7),
  (10, 11), (10, 12), (10, 13), (10, 14), (11, 12), (11, 13), (11, 14), (12, 13), (12, 14), (13, 14),
  (0,1), (1,2), (2,3), (3,4), (4,0),
  (0,6), (0,9), (1,7), (1,5), (2,8),
  (2,6), (3,9), (3,7), (4,5), (4,8),
  (0,10), (1,11), (2,12), (3,13), (4,14)]

private def oriented (q : Fin 50 × Bool) : Cell × Cell :=
  if q.2 then edgePair q.1 else (edgePair q.1).swap

private def allEdges : Finset (Cell × Cell) := univ.image oriented

set_option maxHeartbeats 4000000 in
private theorem contains_edge : ∀ a b, (a,b) ∈ allEdges ↔ (fixedEdge a b=true ∨ variableEdge a b=true) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem orient_inj : Function.Injective oriented := by
  change ∀ a b, oriented a = oriented b → a=b
  decide +kernel

/-- Edges 0–29 are variable, and edges 30–49 are forced. -/
theorem edgePair_types : ∀ i : Fin 50, (fixedEdge (edgePair i).1 (edgePair i).2 = decide (30 ≤ i.val)) ∧
    (variableEdge (edgePair i).1 (edgePair i).2 = decide (i.val < 30)) := by decide +kernel

set_option maxRecDepth 8000 in
/-- Any symmetric cell statistic vanishing off the template can be evaluated by summing
its values once over the fifty pairs and multiplying by two. -/
theorem sum_edges (F : Cell → Cell → ℕ) (hsym : ∀ a b, F a b = F b a)
    (hoff : ∀ a b, fixedEdge a b=false → variableEdge a b=false → F a b=0) :
    (∑ a, ∑ b, F a b) = 2 * ∑ e : Fin 50, F (edgePair e).1 (edgePair e).2 := by
  classical
  let ff (z : Cell × Cell) := F z.1 z.2
  have hzero : ∀ z ∈ (univ : Finset (Cell × Cell)), z ∉ allEdges → ff z=0 := by
    rintro ⟨a,b⟩ _ h
    have hn := mt (contains_edge a b).mpr h
    apply hoff <;> simp_all
  calc
    _ = ∑ z, ff z := (Fintype.sum_prod_type ff).symm
    _ = ∑ z ∈ allEdges, ff z := (Finset.sum_subset (subset_univ _) hzero).symm
    _ = ∑ z, ff (oriented z) := Finset.sum_image (fun _ _ _ _ he => orient_inj he)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply sum_congr rfl; intro e _
      rw [Fintype.sum_bool]
      change F (edgePair e).1 (edgePair e).2 + F (edgePair e).2 (edgePair e).1 = _
      rw [hsym (edgePair e).2 (edgePair e).1, two_mul]

noncomputable def edgeMass (G : SimpleGraph Vertex) (g : Vertex → Cell) (e : Fin 50) : ℕ :=
  cellEdges G g (edgePair e).1 (edgePair e).2

theorem weighted_edges {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (P : Cell → Cell → Prop) [DecidableRel P] (hs : ∀ a b, P a b ↔ P b a) :
    (∑ a, ∑ b, if P a b then cellEdges G g a b else 0) =
      2 * ∑ e, if P (edgePair e).1 (edgePair e).2 then edgeMass G g e else 0 := by
  apply sum_edges
  · intro a b
    split_ifs with h1 h2 h2
    · exact cell_edges_symm G g a b
    · exact (h2 ((hs a b).1 h1)).elim
    · exact (h1 ((hs a b).2 h2)).elim
    · rfl
  · intro a b hf hv
    simp [impossible_count h htri a b hf hv]

theorem total_edges {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3) :
    (∑ x, ∑ y, if G.Adj x y then 1 else 0) = 2 * ∑ e, edgeMass G g e := by
  have h1 := count_where G g (fun _ _ => True)
  have h2 := weighted_edges h htri (fun _ _ => True) (fun _ _ => Iff.rfl)
  simpa using h1.trans h2

theorem fifty_cut {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (paint : Cell → Bool) :
    (∑ x, ∑ y, if G.Adj x y ∧ paint (g x)=paint (g y) then 1 else 0) =
      2 * ∑ e, if paint (edgePair e).1=paint (edgePair e).2 then edgeMass G g e else 0 := by
  rw [cut_cost]
  exact weighted_edges h htri (fun a b => paint a=paint b) (fun _ _ => eq_comm)

theorem fifty_induced {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (keep : Cell → Bool) :
    (∑ x ∈ chosenVertices g keep, ∑ y ∈ chosenVertices g keep, if G.Adj x y then 1 else 0) =
      2 * ∑ e, if keep (edgePair e).1 = true ∧ keep (edgePair e).2 = true then edgeMass G g e else 0 := by
  rw [induced_cost]
  exact weighted_edges h htri (fun a b => keep a = true ∧ keep b = true) (fun _ _ => and_comm)

end PentagonGeneral


namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

noncomputable def neighborsIn (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (x : Vertex) (a : Cell) : ℕ := ∑ u ∈ fiber g a, if G.Adj x u then 1 else 0

theorem neighborsIn_le (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (x : Vertex) (a : Cell) : neighborsIn G g x a ≤ cellSize g a := by
  change _ ≤ (fiber g a).card
  calc _ ≤ ∑ u ∈ fiber g a, 1 := by
         apply sum_le_sum; intro u _; split <;> omega
       _ = _ := by simp

/-- The neighbors of a vertex in two cells form a rectangle of forced missing edges. -/
theorem missing_rectangle (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (x : Vertex) (a b : Cell) :
    cellEdges G g a b + neighborsIn G g x a * neighborsIn G g x b ≤
      cellSize g a * cellSize g b := by
  classical
  let wa (u v : Vertex) : ℕ := if G.Adj u v then 1 else 0
  have each (u v : Vertex) : wa u v + wa x u * wa x v ≤ 1 := by
    by_cases hu : G.Adj x u <;> by_cases hv : G.Adj x v
    · have huv : ¬G.Adj u v := fun h => tri _ (is3Clique_triple_iff.mpr ⟨hu,hv,h⟩)
      simp [wa,hu,hv,huv]
    all_goals by_cases huv : G.Adj u v <;> simp [wa,hu,hv,huv]
  have bounds := sum_le_sum (s:=fiber g a) (fun u _ =>
    sum_le_sum (s:=fiber g b) (fun v _ => each u v))
  simp only [sum_add_distrib,← Finset.mul_sum] at bounds
  rw [← Finset.sum_mul] at bounds
  simpa [wa,cellEdges,neighborsIn,cellSize] using bounds

end PentagonGeneral


/- A degree threshold forces all neighbors across an edge to satisfy a complementary
threshold in a third cell. The resulting edge count is an integral graph inequality. -/
namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

/-- Adjacent vertices have disjoint neighborhoods in any chosen cell. -/
theorem adjacent_neighbors_bound (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) {x y : Vertex} (he : G.Adj x y) (C : Cell) :
    neighborsIn G g x C + neighborsIn G g y C ≤ cellSize g C := by
  unfold neighborsIn
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ z ∈ fiber g C, 1 := by
      apply sum_le_sum; intro z _
      by_cases hx : G.Adj x z
      · have hy : ¬G.Adj y z := fun h => tri _ (is3Clique_triple_iff.mpr ⟨he,hx,h⟩)
        simp [hx,hy]
      · simp [hx]; split <;> omega
    _ = _ := by simp [cellSize]

/-- All edges from high-`C`-degree vertices in `A` to `B` end at low-`C`-degree
vertices in `B`. The bound holds for any threshold and any three cells. -/
theorem hall_threshold (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (A B C : Cell) (T : ℕ) :
    (∑ x ∈ (fiber g A).filter (fun x => T ≤ neighborsIn G g x C), neighborsIn G g x B) ≤
    ∑ y ∈ (fiber g B).filter (fun y => neighborsIn G g y C ≤ cellSize g C - T), neighborsIn G g y A := by
  classical
  let high := (fiber g A).filter (fun x => T ≤ neighborsIn G g x C)
  let low := (fiber g B).filter (fun y => neighborsIn G g y C ≤ cellSize g C - T)
  let w (x y : Vertex) : ℕ := if G.Adj x y then 1 else 0
  have restrict (x : Vertex) (hx : x ∈ high) : neighborsIn G g x B = ∑ y ∈ low, w y x := by
    have hx' := (mem_filter.mp hx).2
    unfold neighborsIn
    simp only [low, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases he : G.Adj x y
    · have sumBound := adjacent_neighbors_bound G tri g he C
      have hy : neighborsIn G g y C ≤ cellSize g C - T := by omega
      simp [w,he,he.symm,hy]
    · have hback : ¬G.Adj y x := fun h => he h.symm
      simp [w,he,hback]
  change (∑ x ∈ high, _) ≤ ∑ y ∈ low, _
  calc
    _ = ∑ x ∈ high, ∑ y ∈ low, w y x := sum_congr rfl (fun x hx => restrict x hx)
    _ = ∑ y ∈ low, ∑ x ∈ high, w y x := sum_comm
    _ ≤ _ := by
      apply sum_le_sum; intro y _
      exact sum_le_sum_of_subset (filter_subset _ _)

/-- Summing rooted degree inequalities over a cell only needs the incident
neighbor counts and the given vertex weights `d`. -/
theorem rooted_cell_sum (G : SimpleGraph Vertex) (g : Vertex → Cell) (A : Cell) (d : Vertex → ℕ) :
    (∑ x ∈ fiber g A, ∑ y, (if G.Adj x y then 1 else 0)*d y) =
    ∑ y, d y * neighborsIn G g y A := by
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  simp only [neighborsIn, Finset.mul_sum]
  apply sum_congr rfl; intro x _
  rw [G.adj_comm, Nat.mul_comm]

/-- Cellwise form of the parent bound `2*rootWeight + 51 ≤ S`. -/
theorem rooted_cell_bound (G : SimpleGraph Vertex) (g : Vertex → Cell) (A : Cell) (d : Vertex → ℕ)
    (S : ℕ) (bound : ∀ x, 2*(∑ y, (if G.Adj x y then 1 else 0)*d y)+51 ≤ S) :
    2*(∑ y, d y * neighborsIn G g y A)+51*cellSize g A ≤ S*cellSize g A := by
  have agg := sum_le_sum (s := fiber g A) (fun x _ => bound x)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const,smul_eq_mul] at agg
  rw [rooted_cell_sum] at agg
  simpa [cellSize,mul_comm 51,mul_comm S] using agg

end PentagonGeneral


/- Optimizing a cut one vertex at a time over an independent set. All edge
counts in the statement are directed, hence twice the usual cut cost. -/
namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

noncomputable def monoAt (G : SimpleGraph Vertex) (b : Vertex → Bool) (x y : Vertex) : ℕ :=
  if G.Adj x y ∧ b x = b y then 1 else 0

noncomputable def crossAt (G : SimpleGraph Vertex) (b : Vertex → Bool) (x y : Vertex) : ℕ :=
  if G.Adj x y ∧ b x ≠ b y then 1 else 0

noncomputable def monoDegree (G : SimpleGraph Vertex) (b : Vertex → Bool) (x : Vertex) : ℕ :=
  ∑ y, monoAt G b x y

noncomputable def vertexDegree (G : SimpleGraph Vertex) (x : Vertex) : ℕ :=
  ∑ y, if G.Adj x y then 1 else 0

private theorem sum_incident (S : Finset Vertex) (f : Vertex → Vertex → ℕ) :
    (∑ x, ∑ y, if x∈S then f x y else 0) = ∑ x ∈ S, ∑ y, f x y := by
  calc
    _ = ∑ x, (if x∈S then ∑ y, f x y else 0) := by
      apply sum_congr rfl; intro x _
      by_cases h : x∈S <;> simp [h]
    _ = _ := by classical simp

private theorem sum_incident_rev (S : Finset Vertex) (f : Vertex → Vertex → ℕ)
    (hs : ∀ x y, f x y=f y x) :
    (∑ x, ∑ y, if y∈S then f x y else 0) = ∑ x ∈ S, ∑ y, f x y := by
  rw [sum_comm]
  conv_lhs => enter [2,y,2,x]; rw [hs x y]
  exact sum_incident S f

/-- Flipping precisely the profitable vertices of an independent set improves
the cut by the sum of their individual improvements. -/
theorem flexible_cut (G : SimpleGraph Vertex) (b : Vertex → Bool) (I : Finset Vertex)
    (indep : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    ∃ b' : Vertex → Bool,
      (∑ x, ∑ y, monoAt G b' x y) +
        2*(∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x)) =
      ∑ x, ∑ y, monoAt G b x y := by
  classical
  let S := I.filter fun x => vertexDegree G x < 2*monoDegree G b x
  let b' (x : Vertex) : Bool := if x ∈ S then !(b x) else b x
  refine ⟨b',?_⟩
  have localId (x y : Vertex) :
      monoAt G b' x y + (if x ∈ S then monoAt G b x y else 0) +
          (if y ∈ S then monoAt G b x y else 0) =
        monoAt G b x y + (if x ∈ S then crossAt G b x y else 0) +
          (if y ∈ S then crossAt G b x y else 0) := by
    by_cases ex : x∈S <;> by_cases ey : y∈S
    · have h := indep x (mem_filter.mp ex).1 y (mem_filter.mp ey).1
      simp [monoAt,crossAt,h]
    all_goals
      by_cases h : G.Adj x y <;> cases hx : b x <;> cases hy : b y <;>
        simp [monoAt,crossAt,b',ex,ey,h,hx,hy]
  have symMono (x y : Vertex) : monoAt G b x y=monoAt G b y x := by
    simp [monoAt,G.adj_comm y x,@eq_comm _ (b y) (b x)]
  have symCross (x y : Vertex) : crossAt G b x y=crossAt G b y x := by
    simp [crossAt,G.adj_comm y x,@ne_comm _ (b y) (b x)]
  have agg := congrArg (fun f : Vertex → Vertex → ℕ => ∑ x, ∑ y, f x y)
    (funext fun x => funext fun y => localId x y)
  simp only [sum_add_distrib, sum_incident, sum_incident_rev _ _ symMono,
    sum_incident_rev _ _ symCross] at agg
  have deg (x : Vertex) : monoDegree G b x + (∑ y, crossAt G b x y) = vertexDegree G x := by
    unfold monoDegree vertexDegree
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y _
    by_cases e : G.Adj x y <;> by_cases c : b x=b y <;> simp [monoAt,crossAt,e,c]
  have gain : (∑ x ∈ S, monoDegree G b x) =
        (∑ x ∈ S, ∑ y, crossAt G b x y) + ∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x) := by
    have restr : (∑ x ∈ I, (2*monoDegree G b x - vertexDegree G x)) =
        ∑ x ∈ S, (2*monoDegree G b x - vertexDegree G x) := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro x hx hxs
      have hn : ¬vertexDegree G x < 2*monoDegree G b x := fun h => hxs (mem_filter.mpr ⟨hx,h⟩)
      omega
    rw [restr, ← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    have pos := (mem_filter.mp hx).2
    have hd := deg x
    omega
  change (∑ x, ∑ y, monoAt G b' x y) + (∑ x ∈ S, monoDegree G b x) +
      (∑ x ∈ S, monoDegree G b x) = _ at agg
  omega

/-- The cellwise degree vector recovers the monochromatic degree of a vertex
for any cut which is constant on cells. -/
theorem monoDegree_cells (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (b : Cell → Bool) (x : Vertex) :
    monoDegree G (fun y => b (g y)) x =
      ∑ a, if b (g x) = b a then neighborsIn G g x a else 0 := by
  rw [monoDegree, ← fiber_sum g]
  apply sum_congr rfl; intro a _
  by_cases he : b (g x)=b a
  · rw [if_pos he]
    apply sum_congr rfl; intro y hy
    simp [monoAt, mem_fiber.mp hy, he]
  · rw [if_neg he]
    apply sum_eq_zero; intro y hy
    simp [monoAt, mem_fiber.mp hy, he]

theorem vertexDegree_cells (G : SimpleGraph Vertex) (g : Vertex → Cell) (x : Vertex) :
    vertexDegree G x = ∑ a, neighborsIn G g x a := (fiber_sum g _).symm

/-- Any independent set of template cells lifts to an independent set of vertices. -/
theorem chosen_independent {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (keep : Cell → Bool) (hkeep : ∀ a b, keep a=true → keep b=true →
      fixedEdge a b=false ∧ variableEdge a b=false) :
    ∀ x ∈ chosenVertices g keep, ∀ y ∈ chosenVertices g keep, ¬G.Adj x y := by
  intro x hx y hy he
  obtain ⟨hf,hv⟩ := hkeep _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rcases edge_allowed h htri he with hf'|hv' <;> simp_all

/-- The numerical flexible-cut row, with unordered edge masses in certificate order.
It holds whenever the target graph has no cut meeting its bound. -/
theorem fifty_flexible_lower {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (nocut : ∀ c : Vertex → Bool, 50 < ∑ x, ∑ y, monoAt G c x y)
    (b keep : Cell → Bool) (hkeep : ∀ a z, keep a=true → keep z=true →
      fixedEdge a z=false ∧ variableEdge a z=false) :
    26 + (∑ x ∈ chosenVertices g keep,
      (2*(∑ a, if b (g x)=b a then neighborsIn G g x a else 0) - ∑ a, neighborsIn G g x a)) ≤
      ∑ e, if b (edgePair e).1=b (edgePair e).2 then edgeMass G g e else 0 := by
  obtain ⟨b',he⟩ := flexible_cut G (fun x => b (g x)) _
    (chosen_independent h htri keep hkeep)
  have hn := nocut b'
  have ho := fifty_cut h htri b
  change (∑ x, ∑ y, monoAt G (fun x => b (g x)) x y) = _ at ho
  simp_rw [monoDegree_cells G g b, vertexDegree_cells G g] at he
  omega

end PentagonGeneral


/- Degree coordinates of a vertex and evaluation of classwise lower bounds,
without allocating histograms. -/
namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

theorem neighborsIn_fixed {G v g} (h : Cellulation G v g) (x : Vertex) (a : Cell)
    (hf : fixedEdge (g x) a=true) : neighborsIn G g x a = cellSize g a := by
  unfold neighborsIn
  calc
    _ = ∑ y ∈ fiber g a, 1 := by
      apply sum_congr rfl; intro y hy
      exact if_pos (fixed_adj h (by rwa [mem_fiber.mp hy]))
    _ = _ := by simp [cellSize]

theorem neighborsIn_impossible {G v g} (h : Cellulation G v g) (htri : G.CliqueFree 3)
    (x : Vertex) (a : Cell) (hf : fixedEdge (g x) a=false) (hv : variableEdge (g x) a=false) :
    neighborsIn G g x a = 0 := by
  apply sum_eq_zero; intro y hy
  apply if_neg; intro he
  have allowed := edge_allowed h htri he
  rw [mem_fiber.mp hy, hf, hv] at allowed
  exact allowed.elim Bool.false_ne_true Bool.false_ne_true

/-- The endpoint coordinate of a template edge adds up to the same
unordered edge mass from either endpoint. -/
theorem sum_neighbors_edge (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (e : Fin 50) (a b : Cell)
    (ends : (a,b) = edgePair e ∨ (b,a) = edgePair e) :
    (∑ x ∈ fiber g a, neighborsIn G g x b) = edgeMass G g e := by
  change cellEdges G g a b = cellEdges G g (edgePair e).1 (edgePair e).2
  rcases ends with he|he
  · rw [←he]
  · rw [←he]
    exact cell_edges_symm G g _ _

/-- A lower bound on every realized type in a cell can be aggregated with
integer coefficients and arbitrary signs. -/
theorem sum_type_lower (G : SimpleGraph Vertex) (g : Vertex → Cell) (lo : Cell → ℤ)
    (r : Cell → (Cell → ℕ) → ℤ)
    (bound : ∀ x, lo (g x) ≤ r (g x) (neighborsIn G g x)) :
    (∑ a, (cellSize g a : ℤ)*lo a) ≤ ∑ x, r (g x) (neighborsIn G g x) := by
  have rearr : (∑ a, ∑ x ∈ fiber g a, r (g x) (neighborsIn G g x)) =
      ∑ x, r (g x) (neighborsIn G g x) := by
    simp only [fiber, sum_filter]
    rw [sum_comm]
    simp
  rw [←rearr]
  apply sum_le_sum; intro a _
  calc
    _ = ∑ _x ∈ fiber g a, lo a := by simp [cellSize]
    _ ≤ _ := by
      apply sum_le_sum; intro x hx
      simpa only [mem_fiber.mp hx] using bound x

/-- The odd per-vertex cutoff rounds to 26 before summing over the cell. -/
theorem rooted_cell_bound_rounded (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (a : Cell) (d : Vertex → ℕ) (m : ℕ)
    (bound : ∀ x, 2*(∑ y, (if G.Adj x y then 1 else 0)*d y)+51 ≤ 2*m) :
    (∑ y, d y * neighborsIn G g y a) + 26*cellSize g a ≤ m*cellSize g a := by
  have each x : (∑ y, (if G.Adj x y then 1 else 0)*d y)+26 ≤ m := by
    have hx := bound x
    omega
  have agg := sum_le_sum (s := fiber g a) (fun x _ => each x)
  simp only [sum_add_distrib, sum_const,smul_eq_mul] at agg
  rw [rooted_cell_sum] at agg
  simpa [cellSize,mul_comm 26,mul_comm m] using agg

end PentagonGeneral

namespace PentagonGeneral
open Finset

abbrev EIx := Fin 50
abbrev Neighborhood := Cell → ℕ

def maskColor (bits : ℕ) (j : Cell) : Bool := bits.testBit j.val

def edgeCap (s : Cell → ℕ) (e : EIx) := s (edgePair e).1 * s (edgePair e).2

def tri0 (i : Phase) : EIx := ⟨(i+2).val,by omega⟩
def tri1 (i : Phase) : EIx := ⟨5+3*i.val+1,by omega⟩
def tri2 (i : Phase) : EIx := ⟨5+3*i.val+2,by omega⟩

def sourceCell (rev : Bool) (e : EIx) : Cell := if rev then (edgePair e).2 else (edgePair e).1
def targetCell (rev : Bool) (e : EIx) : Cell := if rev then (edgePair e).1 else (edgePair e).2

def sided (neg : Bool) (x : ℤ) := if neg then -x else x

inductive ProofRow
  | low
  | high
  | cut (color : ℕ)
  | bip (keep color : ℕ)
  | triExtra
  | tri (i : Phase)
  | rooted (a : Cell)
  | flex (color keep : ℕ)
  | hall (a b c : Cell) (t : ℕ)
  | link (e : EIx) (rev neg : Bool)
  deriving Repr, DecidableEq

def ProofRow.OK : ProofRow → Prop
  | .bip keep color => ∀ e : EIx, maskColor keep (edgePair e).1 = true →
      maskColor keep (edgePair e).2 = true → maskColor color (edgePair e).1 ≠ maskColor color (edgePair e).2
  | .flex _ keep => ∀ e : EIx, ¬(maskColor keep (edgePair e).1 = true ∧ maskColor keep (edgePair e).2 = true)
  | _ => True

instance (r : ProofRow) : Decidable r.OK := by cases r <;> unfold ProofRow.OK <;> infer_instance

def ProofRow.ec (r : ProofRow) (s : Cell → ℕ) (e : EIx) : ℤ := match r with
  | .low => -1
  | .high => 1
  | .cut p | .flex p _ => if maskColor p (edgePair e).1 = maskColor p (edgePair e).2 then -1 else 0
  | .bip k _ => if maskColor k (edgePair e).1 ∧ maskColor k (edgePair e).2 then 0 else -1
  | .triExtra => (if e=20 then (s 8 : ℤ) else 0) +
      (if e=7 then (s 11 : ℤ) else 0) + (if e=9 then (s 10 : ℤ) else 0)
  | .tri i => (if e=tri0 i then (s (excCell i) : ℤ) else 0) +
      (if e=tri1 i then (s (coreCell (i+3)) : ℤ) else 0) +
      (if e=tri2 i then (s (coreCell (i+2)) : ℤ) else 0)
  | .rooted a => -(s a : ℤ)
  | .hall _ _ _ _ => 0
  | .link j _ neg => if e=j then sided neg (-1) else 0

def ProofRow.vc (r : ProofRow) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : ℤ := match r with
  | .rooted a => ((∑ d, n d)*n a : ℕ)
  | .flex p k => if maskColor k c then
      ((2*(∑ d, if maskColor p c = maskColor p d then n d else 0) - ∑ d, n d : ℕ) : ℤ) else 0
  | .hall a b d t => (if c=a ∧ t ≤ n d then (n b : ℤ) else 0) -
      (if c=b ∧ n d ≤ s d - t then (n a : ℤ) else 0)
  | .link e rev neg => if c=sourceCell rev e then sided neg (n (targetCell rev e) : ℤ) else 0
  | _ => 0

def ProofRow.rhs (r : ProofRow) (s : Cell → ℕ) : ℤ := match r with
  | .low => -100
  | .high => 121
  | .cut _ | .flex _ _ => -26
  | .bip _ _ => -51
  | .triExtra => (2*s 8*s 10*s 11 : ℕ)
  | .tri i => (2*s (excCell i)*s (coreCell (i+2))*s (coreCell (i+3)) : ℕ)
  | .rooted a => -26*(s a : ℤ)
  | .hall _ _ _ _ | .link _ _ _ => 0

end PentagonGeneral


namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

noncomputable def rowValid (G : SimpleGraph Vertex) (g : Vertex → Cell) (r : ProofRow) : Prop :=
  (∑ e, r.ec (cellSize g) e * (edgeMass G g e : ℤ)) +
    (∑ x, r.vc (cellSize g) (g x) (neighborsIn G g x)) ≤ r.rhs (cellSize g)

structure RowAssumptions (G : SimpleGraph Vertex) (v : Phase → Vertex) (g : Vertex → Cell) : Prop where
  cells : Cellulation G v g
  tri : G.CliqueFree 3
  low : 200 ≤ ∑ x, vertexDegree G x
  high : (∑ x, vertexDegree G x) ≤ 242
  rooted : ∀ x, 2*(∑ y, (if G.Adj x y then 1 else 0)*vertexDegree G y)+51 ≤ ∑ y, vertexDegree G y
  bip : ∀ W : Finset Vertex, ∀ b : Vertex → Bool,
    (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) →
    (∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0)+102 ≤ ∑ y, vertexDegree G y
  nocut : ∀ b : Vertex → Bool, 50 < ∑ x, ∑ y, monoAt G b x y

end PentagonGeneral

namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

/-- Summing the independent-neighbor rectangle over one cell gives a linear
constraint on the three actual edge counts of a possible cell triangle. -/
theorem triangle_capacity (G : SimpleGraph Vertex) (tri : G.CliqueFree 3)
    (g : Vertex → Cell) (A B C : Cell) :
    cellSize g A * cellEdges G g B C + cellSize g C * cellEdges G g A B +
      cellSize g B * cellEdges G g A C ≤ 2 * cellSize g A * cellSize g B * cellSize g C := by
  have point (x : Vertex) : cellEdges G g B C + cellSize g C * neighborsIn G g x B +
      cellSize g B * neighborsIn G g x C ≤ 2 * cellSize g B * cellSize g C := by
    have hb := neighborsIn_le G g x B
    have hc := neighborsIn_le G g x C
    have rect := missing_rectangle G tri g x B C
    zify at hb hc rect ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  have allBounds := sum_le_sum (s:=fiber g A) (fun x _ => point x)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at allBounds
  change _ + _ * cellEdges G g A B + _ * cellEdges G g A C ≤ _ at allBounds
  simpa only [cellSize, mul_assoc, mul_left_comm, mul_comm] using allBounds

end PentagonGeneral


namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

private theorem template_pair : ∀ a b : Cell, (fixedEdge a b=true ∨ variableEdge a b=true) →
    ∃ e, (a,b)=edgePair e ∨ (b,a)=edgePair e := by decide +kernel

private theorem extend_pairs (P : Cell → Cell → Prop) (sym : ∀ a b, P a b → P b a)
    (tests : ∀ e, P (edgePair e).1 (edgePair e).2) (a b : Cell)
    (allowed : fixedEdge a b=true ∨ variableEdge a b=true) : P a b := by
  obtain ⟨e,he|he⟩ := template_pair a b allowed
  · simpa only [←he] using tests e
  · apply sym
    simpa only [←he] using tests e

private theorem degree_total {G v g} (H : RowAssumptions G v g) :
    (∑ x, vertexDegree G x) = 2*∑ e, edgeMass G g e := total_edges H.cells H.tri

private theorem neg_mask_sum (G : SimpleGraph Vertex) (g : Vertex → Cell)
    (p : EIx → Prop) [DecidablePred p] :
    (∑ e, (if p e then (-1 : ℤ) else 0) * edgeMass G g e) =
      -((∑ e, if p e then edgeMass G g e else 0 : ℕ) : ℤ) := by
  push_cast
  rw [←sum_neg_distrib]
  apply sum_congr rfl; intro e _
  by_cases h : p e <;> simp [h]

theorem row_low {G v g} (H : RowAssumptions G v g) : rowValid G g .low := by
  have eq := degree_total H
  have lb := H.low
  have hb : 100 ≤ ∑ e, edgeMass G g e := by omega
  change (∑ e, (-1 : ℤ)*edgeMass G g e) + (∑ _ : Vertex, (0:ℤ)) ≤ -100
  simp only [neg_one_mul,sum_neg_distrib,sum_const_zero,add_zero,neg_le_neg_iff]
  exact_mod_cast hb

theorem row_high {G v g} (H : RowAssumptions G v g) : rowValid G g .high := by
  have eq := degree_total H
  have ub := H.high
  have hb : (∑ e, edgeMass G g e) ≤ 121 := by omega
  change (∑ e, (1 : ℤ)*edgeMass G g e) + (∑ _ : Vertex, (0:ℤ)) ≤ 121
  simp only [one_mul,sum_const_zero,add_zero]
  exact_mod_cast hb

theorem row_cut {G v g} (H : RowAssumptions G v g) (t : ℕ) : rowValid G g (.cut t) := by
  let c := maskColor t
  have hc := fifty_cut H.cells H.tri c
  have hd := H.nocut (fun x => c (g x))
  change 50 < ∑ x, ∑ y, if G.Adj x y ∧ c (g x)=c (g y) then 1 else 0 at hd
  have lb : 26 ≤ ∑ e, if c (edgePair e).1 = c (edgePair e).2 then edgeMass G g e else 0 := by omega
  change (∑ e, (if c (edgePair e).1 = c (edgePair e).2 then (-1:ℤ) else 0)*_) +
      (∑ _ : Vertex, (0:ℤ)) ≤ -26
  rw [neg_mask_sum]
  simp only [sum_const_zero,add_zero,neg_le_neg_iff]
  exact_mod_cast lb

theorem row_flex {G v g} (H : RowAssumptions G v g) (p k : ℕ)
    (ok : (ProofRow.flex p k).OK) : rowValid G g (.flex p k) := by
  let c := maskColor p
  let keep := maskColor k
  let gain (x : Vertex) := 2*(∑ a, if c (g x)=c a then neighborsIn G g x a else 0) -
      ∑ a, neighborsIn G g x a
  have tests : ∀ a b, (fixedEdge a b=true ∨ variableEdge a b=true) →
      ¬(keep a=true ∧ keep b=true) :=
    extend_pairs _ (fun a b ht h => ht h.symm) ok
  have indep (a b : Cell) (ha : keep a=true) (hb : keep b=true) :
      fixedEdge a b=false ∧ variableEdge a b=false := by
    have hh : ¬(fixedEdge a b=true ∨ variableEdge a b=true) := fun he => tests a b he ⟨ha,hb⟩
    simp_all
  have hf := fifty_flexible_lower H.cells H.tri H.nocut c keep indep
  change 26 + (∑ x ∈ chosenVertices g keep, gain x) ≤ _ at hf
  have castGain : (∑ x, if keep (g x)=true then (gain x : ℤ) else 0) =
      ((∑ x ∈ chosenVertices g keep, gain x : ℕ) : ℤ) := by
    simp only [chosenVertices, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  change (∑ e, (if c (edgePair e).1=c (edgePair e).2 then (-1:ℤ) else 0)*_) +
    (∑ x, if keep (g x)=true then (gain x : ℤ) else 0) ≤ -26
  rw [neg_mask_sum,castGain]
  let M := ∑ e, if c (edgePair e).1=c (edgePair e).2 then edgeMass G g e else 0
  let A := ∑ x ∈ chosenVertices g keep, gain x
  change 26+A ≤ M at hf
  change -(M:ℤ)+(A:ℤ) ≤ -26
  have castH : 26 + (A:ℤ) ≤ M := by exact_mod_cast hf
  linarith

theorem row_bip {G v g} (H : RowAssumptions G v g) (k p : ℕ)
    (ok : (ProofRow.bip k p).OK) : rowValid G g (.bip k p) := by
  let c := maskColor p
  let K := maskColor k
  let P (e : EIx) := K (edgePair e).1=true ∧ K (edgePair e).2=true
  have proper (a b : Cell) (ha : K a=true) (hb : K b=true)
      (allow : fixedEdge a b=true ∨ variableEdge a b=true) : c a ≠ c b :=
    extend_pairs (fun a b => K a=true → K b=true → c a ≠ c b)
      (fun _ _ hi u v => (hi v u).symm) ok a b allow ha hb
  have raw := H.bip (chosenVertices g K) (fun x => c (g x))
    (chosen_proper H.cells H.tri c K proper)
  rw [fifty_induced H.cells H.tri K,degree_total H] at raw
  change 2*(∑ e, if P e then edgeMass G g e else 0) + 102 ≤ _ at raw
  have total : (∑ e, if P e then edgeMass G g e else 0) +
      (∑ e, if ¬P e then edgeMass G g e else 0) = ∑ e, edgeMass G g e := by
    rw [←sum_add_distrib]
    apply sum_congr rfl; intro e _
    by_cases he : P e <;> simp [he]
  have lb : 51 ≤ ∑ e, if ¬P e then edgeMass G g e else 0 := by omega
  change (∑ e, (if P e then (0:ℤ) else -1)*_) + (∑ _ : Vertex, (0:ℤ)) ≤ -51
  have flip (e : EIx) : (if P e then (0:ℤ) else -1) = (if ¬P e then -1 else 0) := by
    by_cases he : P e <;> simp [he]
  simp_rw [flip]
  rw [neg_mask_sum]
  simp only [sum_const_zero,add_zero,neg_le_neg_iff]
  exact_mod_cast lb

theorem row_rooted {G v g} (H : RowAssumptions G v g) (a : Cell) : rowValid G g (.rooted a) := by
  let m := ∑ e, edgeMass G g e
  have bound := rooted_cell_bound_rounded G g a (vertexDegree G) m (fun x => by
    have h := H.rooted x
    rwa [degree_total H] at h)
  simp_rw [vertexDegree_cells G g] at bound
  change (∑ e, -(cellSize g a : ℤ)*(edgeMass G g e : ℤ)) +
    (∑ x, (((∑ d, neighborsIn G g x d)*neighborsIn G g x a : ℕ) : ℤ)) ≤ -26*(cellSize g a : ℤ)
  rw [←Finset.mul_sum,←Nat.cast_sum,←Nat.cast_sum]
  have hc : ((∑ x, (∑ d, neighborsIn G g x d)*neighborsIn G g x a : ℕ) : ℤ) +
      26*(cellSize g a : ℤ) ≤ (m : ℤ)*(cellSize g a : ℤ) := by exact_mod_cast bound
  change -(cellSize g a : ℤ)*(m : ℤ) + _ ≤ _
  linarith

end PentagonGeneral


namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

private theorem filtered_fiber (g : Vertex → Cell) (a : Cell) (P : Vertex → Prop) [DecidablePred P]
    (f : Vertex → ℕ) :
    (∑ x ∈ (fiber g a).filter P, f x) = ∑ x, if g x=a ∧ P x then f x else 0 := by
  simp only [fiber,filter_filter,sum_filter]

theorem row_hall {G v g} (H : RowAssumptions G v g) (a b c : Cell) (t : ℕ) :
    rowValid G g (.hall a b c t) := by
  have h := hall_threshold G H.tri g a b c t
  simp only [filtered_fiber] at h
  have hi : (∑ x, if g x=a ∧ t ≤ neighborsIn G g x c then (neighborsIn G g x b : ℤ) else 0) ≤
    ∑ x, if g x=b ∧ neighborsIn G g x c ≤ cellSize g c - t then (neighborsIn G g x a : ℤ) else 0 := by
    exact_mod_cast h
  simpa only [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,zero_mul,sum_const_zero,zero_add,
    sum_sub_distrib] using sub_nonpos.mpr hi

theorem row_link {G v g} (H : RowAssumptions G v g) (e : EIx) (rev neg : Bool) :
    rowValid G g (.link e rev neg) := by
  have h := sum_neighbors_edge G g e (sourceCell rev e) (targetCell rev e)
    (by cases rev <;> simp [sourceCell,targetCell])
  simp only [fiber,sum_filter] at h
  have hi : (∑ x, if g x = sourceCell rev e then (neighborsIn G g x (targetCell rev e) : ℤ) else 0) =
      (edgeMass G g e : ℤ) := by exact_mod_cast h
  have negsum : (∑ x, if g x = sourceCell rev e then -(neighborsIn G g x (targetCell rev e) : ℤ) else 0)
      = -(edgeMass G g e : ℤ) := by
    rw [← hi,←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    split <;> simp
  cases neg <;> simp [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,sided,ite_mul,hi,negsum]

private theorem triPairs : ∀ i : Phase,
    edgePair (tri0 i) = (coreCell (i+2), coreCell (i+3)) ∧
    edgePair (tri1 i) = (excCell i, coreCell (i+2)) ∧
    edgePair (tri2 i) = (excCell i, coreCell (i+3)) := by decide +kernel

theorem row_tri {G v g} (H : RowAssumptions G v g) (i : Phase) :
    rowValid G g (.tri i) := by
  have h := triangle_capacity G H.tri g (excCell i) (coreCell (i+2)) (coreCell (i+3))
  obtain ⟨h0,h1,h2⟩ := triPairs i
  simp [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,add_mul,ite_mul,sum_add_distrib,
    edgeMass,h0,h1,h2]
  exact_mod_cast h

theorem row_tri_extra {G v g} (H : RowAssumptions G v g) : rowValid G g .triExtra := by
  have h := triangle_capacity G H.tri g 8 10 11
  have h7 : edgePair 7 = (10,8) := by decide
  have h9 : edgePair 9 = (11,8) := by decide
  have h20 : edgePair 20 = (10,11) := by decide
  simp [rowValid,ProofRow.ec,ProofRow.vc,ProofRow.rhs,add_mul,ite_mul,sum_add_distrib,
    edgeMass,h7,h9,h20,cell_edges_symm G g 10 8,cell_edges_symm G g 11 8]
  exact_mod_cast h

end PentagonGeneral

namespace PentagonGeneral
open Finset

abbrev Certificate := List (ℕ × ProofRow)

def wsum (L : Certificate) (f : ProofRow → ℤ) : ℤ := match L with
  | [] => 0
  | (w,r)::rs => (w:ℤ)*f r + wsum rs f

def eWeight (L : Certificate) (s : Cell → ℕ) (e : EIx) := wsum L (fun r => r.ec s e)
def vWeight (L : Certificate) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) := wsum L (fun r => r.vc s c n)
def budget (L : Certificate) (s : Cell → ℕ) := wsum L (fun r => r.rhs s)

def admissible (L : Certificate) : Bool := L.all fun wr => decide wr.2.OK

theorem combine (L : Certificate) (s : Cell → ℕ) (edges : EIx → ℕ) (g : Vertex → Cell)
    (n : Vertex → Neighborhood) (goods : admissible L = true)
    (valid : ∀ r : ProofRow, r.OK → (∑ e, r.ec s e*(edges e : ℤ)) +
      (∑ x : Vertex, r.vc s (g x) (n x)) ≤ r.rhs s) :
    (∑ e, eWeight L s e*(edges e : ℤ)) + (∑ x, vWeight L s (g x) (n x)) ≤ budget L s := by
  induction L with
  | nil => simp [eWeight,vWeight,budget,wsum]
  | cons z L ih =>
    rcases z with ⟨w,r⟩
    simp [admissible] at goods
    have h₁ := mul_le_mul_of_nonneg_left (valid r goods.1) (Int.natCast_nonneg w)
    have h₂ := ih (by simpa [admissible] using goods.2)
    change (∑ e, ((w:ℤ)*r.ec s e + eWeight L s e)*(edges e : ℤ)) +
      (∑ x, ((w:ℤ)*r.vc s (g x) (n x) + vWeight L s (g x) (n x))) ≤
      (w:ℤ)*r.rhs s + budget L s
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    linarith

def edgeLower (s : Cell → ℕ) (L : Certificate) (e : EIx) : ℤ :=
  let z := eWeight L s e
  if 30 ≤ e.val ∨ z < 0 then z*(edgeCap s e : ℤ) else 0

theorem edgeLower_sound (s : Cell → ℕ) (L : Certificate) (edges : EIx → ℕ)
    (cap : ∀ e, edges e ≤ edgeCap s e) (fixed : ∀ e : EIx, 30 ≤ e.val → edges e=edgeCap s e) :
    ∑ e, edgeLower s L e ≤ ∑ e, eWeight L s e*(edges e : ℤ) := by
  apply sum_le_sum
  intro e _
  unfold edgeLower
  by_cases h : 30 ≤ e.val
  · simp [h,fixed e h]
  · simp only [h,false_or]
    split
    next neg => exact mul_le_mul_of_nonpos_left (by exact_mod_cast cap e) (le_of_lt neg)
    next nonneg => exact mul_nonneg (by omega) (Int.natCast_nonneg _)

def variableAxes (s : Cell → ℕ) (c : Cell) : List Cell :=
  (List.finRange 15).filter fun d => variableEdge c d && decide (0 < s d)

def initialN (s : Cell → ℕ) (c d : Cell) : ℕ := if fixedEdge c d then s d else 0

def possibilities (s : Cell → ℕ) : List Cell → Neighborhood → List Neighborhood
  | [], base => [base]
  | i::is, base => (List.range (s i + 1)).flatMap fun z =>
      possibilities s is (fun j => if j=i then z else base j)

def allowedN (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : Prop :=
  (∀ d, n d ≤ s d) ∧ (∀ d, fixedEdge c d = true → n d=s d) ∧
  (∀ d, fixedEdge c d = false → variableEdge c d = false → n d=0)

private theorem possibilities_mem (s : Cell → ℕ) (axes : List Cell) (base n : Neighborhood)
    (cap : ∀ d, n d ≤ s d) (outside : ∀ d, d ∉ axes → base d=n d) : n ∈ possibilities s axes base := by
  induction axes generalizing base with
  | nil =>
    have be : base=n := funext fun d => outside d (by simp)
    simp [possibilities,be]
  | cons i is ih =>
    simp only [possibilities,List.mem_flatMap,List.mem_range]
    refine ⟨n i,by have := cap i; omega,ih _ ?_⟩
    intro d hd
    by_cases hh : d=i
    · simp [hh]
    · simp only [if_neg hh]; exact outside d (by simp [hh,hd])

theorem allowed_mem {s c n} (ha : allowedN s c n) :
    n ∈ possibilities s (variableAxes s c) (initialN s c) := by
  apply possibilities_mem _ _ _ _ ha.1
  intro d hd
  unfold initialN
  by_cases hf : fixedEdge c d = true
  · simp [hf,ha.2.1 d hf]
  · have ff : fixedEdge c d=false := Bool.eq_false_iff.mpr hf
    simp only [ff,Bool.false_eq_true,if_false]
    by_cases hv : variableEdge c d = true
    · have z : s d=0 := by
        by_contra! nz
        exact hd (by simp [variableAxes,hv,show 0<s d by omega])
      have := ha.1 d; omega
    · exact (ha.2.2 d ff (Bool.eq_false_iff.mpr hv)).symm

def coarseRow : ProofRow → Bool
  | .rooted _ | .flex _ _ | .hall _ _ _ _ | .link _ _ _ => false
  | _ => true

theorem coarse_zero (L : Certificate) (h : L.all (fun wr => coarseRow wr.2) = true)
    (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : vWeight L s c n=0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rcases z with ⟨w,r⟩
    simp only [List.all_cons,Bool.and_eq_true] at h
    have zr : r.vc s c n=0 := by cases r <;> simp_all [coarseRow,ProofRow.vc]
    change (w:ℤ)*r.vc s c n + vWeight L s c n=0
    simp [zr,ih h.2]

def checkLocal (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  (List.finRange 15).all fun c => decide (s c = 0) ||
    (possibilities s (variableAxes s c) (initialN s c)).all fun n => decide (lo c ≤ vWeight L s c n)

theorem checkLocal_sound {s : Cell → ℕ} {L lo} (h : checkLocal s L lo = true)
    {c n} (hc : s c ≠ 0) (hn : allowedN s c n) : lo c ≤ vWeight L s c n := by
  have good := List.all_eq_true.mp h c (by simp)
  simp only [hc,decide_false,Bool.false_or] at good
  exact of_decide_eq_true ((List.all_eq_true.mp good) n (allowed_mem hn))

/-- The finite data used by the weight checker. -/
structure MassData (s : Cell → ℕ) where
  edges : EIx → ℕ
  g : Vertex → Cell
  n : Vertex → Neighborhood
  cap : ∀ e, edges e ≤ edgeCap s e
  fixed : ∀ e : EIx, 30 ≤ e.val → edges e=edgeCap s e
  active : ∀ x, s (g x)≠0
  possible : ∀ x, allowedN s (g x) (n x)
  sumCell : ∀ f : Cell → ℤ, (∑ x, f (g x)) = ∑ c, (s c : ℤ)*f c
  rows : ∀ r : ProofRow, r.OK → (∑ e, r.ec s e*(edges e : ℤ)) +
    (∑ x, r.vc s (g x) (n x)) ≤ r.rhs s

theorem reject_local {s : Cell → ℕ} (M : MassData s) (L : Certificate) (lo : Cell → ℤ)
    (valid : admissible L = true) (point : ∀ x, lo (M.g x) ≤ vWeight L s (M.g x) (M.n x))
    (gap : budget L s < (∑ e, edgeLower s L e) + ∑ c, (s c : ℤ)*lo c) : False := by
  have a := combine L s M.edges M.g M.n valid M.rows
  have b := edgeLower_sound s L M.edges M.cap M.fixed
  have c := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [M.sumCell] at c
  linarith

end PentagonGeneral


namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

theorem row_sound {G v g} (H : RowAssumptions G v g) (r : ProofRow)
    (ok : r.OK) : rowValid G g r := by
  cases r with
  | low => exact row_low H
  | high => exact row_high H
  | cut p => exact row_cut H p
  | bip k p => exact row_bip H k p ok
  | triExtra => exact row_tri_extra H
  | tri i => exact row_tri H i
  | rooted a => exact row_rooted H a
  | flex p k => exact row_flex H p k ok
  | hall a b c t => exact row_hall H a b c t
  | link e rev neg => exact row_link H e rev neg

theorem sum_cell_function (g : Vertex → Cell) (f : Cell → ℤ) :
    (∑ x, f (g x)) = ∑ a, (cellSize g a : ℤ)*f a := by
  calc
    _ = ∑ a, ∑ x ∈ fiber g a, f (g x) := by
      simp only [fiber, sum_filter]
      rw [sum_comm]
      simp
    _ = _ := by
      apply sum_congr rfl; intro a _
      calc
        _ = ∑ _x ∈ fiber g a, f a := by
          apply sum_congr rfl; intro x hx
          rw [mem_fiber.mp hx]
        _ = _ := by simp [cellSize]

noncomputable def graphMassData {G v g} (H : RowAssumptions G v g) :
    MassData (cellSize g) where
  edges := edgeMass G g
  g := g
  n := neighborsIn G g
  cap _ := cell_edges_le G g _ _
  fixed e he := fixed_count H.cells _ _ ((edgePair_types e).1.trans (decide_eq_true he))
  active x := Finset.card_ne_zero.mpr ⟨x,mem_fiber.mpr rfl⟩
  possible x := ⟨neighborsIn_le G g x, neighborsIn_fixed H.cells x,
    neighborsIn_impossible H.cells H.tri x⟩
  sumCell := sum_cell_function g
  rows := row_sound H

end PentagonGeneral

namespace PentagonGeneral
open Finset

def testCoarse (s : Cell → ℕ) (L : Certificate) : Bool := decide (budget L s < ∑ e, edgeLower s L e)
def testStrong (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  decide (budget L s < (∑ e, edgeLower s L e) + ∑ c, (s c : ℤ)*lo c) && checkLocal s L lo

theorem testCoarse_sound {s : Cell → ℕ} (M : MassData s) (L : Certificate)
    (rv : admissible L=true) (coarse : L.all (fun wr => coarseRow wr.2)=true)
    (h : testCoarse s L=true) : False := by
  refine reject_local M L (fun _ => 0) rv ?_ ?_
  · intro x; simp [coarse_zero L coarse]
  · simpa using (of_decide_eq_true h : budget L s < ∑ e, edgeLower s L e)

theorem testStrong_sound {s : Cell → ℕ} (M : MassData s) (L : Certificate) (lo : Cell → ℤ)
    (rv : admissible L=true) (h : testStrong s L lo=true) : False := by
  simp only [testStrong,Bool.and_eq_true] at h
  obtain ⟨gap,point⟩ := h
  exact reject_local M L lo rv (fun x => checkLocal_sound point (M.active x) (M.possible x))
    (of_decide_eq_true gap)

end PentagonGeneral

-- Keys

namespace PentagonGeneral
/-- Seven base-32 digits, in order T₀,T₁,C₀,C₁,C₂,C₃,C₄. -/
def packedSize (key : ℕ) (c : Cell) : ℕ :=
  if c.val < 5 then 1
  else if c.val < 10 then (key / 32^(9-c.val))%32
  else if c.val < 12 then (key / 32^(16-c.val))%32
  else 0

private def hardBlock (j : ℕ) : ℕ :=
  (if j < 46 then (if j < 23 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 0x10843190821086230c4210c452084211084108421948210843214420906420841208a41082321082104641944208c652084118c8510823114a21044521042088a328841110a410822210a2104432944208864308410948510821214a2100632184120c6510824110a2104822106208c6420c4118c661082318ca3104622906208c4519041188842082219084 else 0x18420314830800740461000e710c20018c4180a2214230142528460284a410c04114821808221c0301044304602088510c0409882180803904300c833046018c8608c03190a2180622982300c4528860188a418c03098c1180613144300c2620c60184c320c0102100108641144210c6320c4218c4610843188a310844190621088228c4210c841884218ca3) else (if j < 3 then 0x184422906308845190611088610c22110a318442210830882628861104c418c220986418441298430882528c61104a420c2201ca218440390630880630861100c518c220188418423214630846421061088a610c21114a318422290830844519461084c708c21098c218421314630842621061084a520c2101d001842039c230840730861080e518c21018c3 else (if j < 4 then 0x184812904309024304612048510c24090831848031423090062086118c8410c2318cc1184631944308c45208611888608c23110a2184622106308c43308611886518c2309882184612982308c2528861184a418c23090a3184612108308c0720861180c608c23018a2184603106308c06190611106510c22190a21844321063088633086110c6518c22114a2 else 0x18801298631002529062004a428c40094661880121c6310024310620048528c400908618801198a31000640462000c710c40018c318800314831000621462000a810c40014e318800298831000529462000a430c40010e418800218a310003394612886508c25090a1184a12104309063284612088508c24110821848219c0309043304612086510c24094a1))) else (if j < 8 then (if j < 6 then 0x188212908310425194620848710c41090c3188212148310424214620846620c4108ca518820390631040640062080c708c41018c218820314631040621062080c328c41014e218820298631040529062080a428c41010e31882021883104042946200c6520c4018c8518803114a31004430c620088520c4011085188021988310043294620086430c40094e2 else (if j < 7 then 0x1884029c231080530862100a518c42014841884028ca31080430c621008520c4120c8318824118431048228c6208c8418c411906418823198431046328c6208c6420c41188c318823114831044520c62088a320c41110e118822218431044428c620888420c4110cc3188221948310443214620884620c41098831882130c831042538462084a610c41094a3 else 0x188602146310882304621104510c42204e11884319823108632886210c6418c42188e118843118431086228c621088608c42110a2188422106310843384621086610c4210ca318842190831084230c62104a608c42094a2188412906310825190621048708c42090c2188412146310824210621046618c4208ca418840318231080628862100c418c4201864)) else (if j < 9 then 0x188821942311043208622084700c44108c1188812142311024208622046608c4408ca2188802942311005208622008510c4318c82188631182310c62288621888410c4310cc1188621944310c4320c621884708c43108c2188612904310c24304621848510c4309083188611984310c2328c62180c410c43014c1188602944310c0520c62180a320c43010c2 else (if j < 10 then 0x18c012148318024214630048330c6008d0218c0119c6318023310630046528c6008c8618c011206318022390630044628c60088a618c010a08318021394630040828c600148518c0028cc318004310630008528c600108618c001a06318003390630006628c6000ca618c001208318002394630004630c600050518c0009cc311423284622808508c44188a1 else 0x18c0320c83180633086300c6518c6018c8418c0311863180622906300c4428c60184c418c0228c8318044384630088610c60110a318c022108318044194630086710c6010cc318c021948318043214630084718c60108c418c02114a318041390630082628c600986418c0129c231802530863004a518c600948418c0128ca318024404630048710c60090c3)))) else (if j < 17 then (if j < 14 then (if j < 12 then 0x18c23118431846228c6308c4420c61184e218c230986318444288630888418c611106418c2219c2318443308630886518c6110c8418c2211c431844230c630884520c61104e318c220988318424210630848328c6108cc318c211948318423214630844718c61088c418c21114a318421390630142518c60208c218c041146318082210630102618c60204a4 else (if j < 13 then 0x2000049c0400009304800010801000020e120000418440000748080000e80900001ce2200003986318c622086318c2608c62204c118c4409443188803846310c4608c62188a218c4311063188613846310c2610c6210c8318c42118431884228c631082710c62104c318c250944318482288630904418c61204c218c2409463184632886308c6418c61188e1 else 0x200213108400409300800810701001020c120020414440040740080080e70900101cc220020394640040721080080c901001019012002031c440040630c80080c521001018852000331c040006630480008e70100011cc120002320040004638480008c6110000a0e020001418240002740080004e70900009cc220001324040002640480004c711000098c3)) else (if j < 15 then 0x2004038c840080640080100c709002018c2200403146400806210800948601001214c02002421c0400484304800908511001198c02002329c04004653048008ca51100111cc02002231c040044630480088c511001115002002229c240044530880088a5190011148420021418040042738080084e60900109ca220021320040042638480084c611001098a3 else (if j < 16 then 0x200442142400883380801106609002194c02004329424008643808010c8609002190a220042318040084628480108a701002114c120042294440084520c80104e60100209ca12004131c040082630480104c511002098832004130c840082540080104a709002094c2200412946400825210801010601002020a12004039c040080730480100e51100201c83 else 0x2008121c040102430480204851100401c8120080318040100628480200c411003190c0200632142400c6338080188a601003114a1200622904400c44380801888609003110a2200613180400c2628480184c411003094e0200612982400c2528880184a41900301cc0200603942400c0720880180e319003018e0200603182400c0628880180c419002210c0))) else (if j < 20 then (if j < 18 then 0x2040041c040800830481000e80102001ce120400398440800728c81000c901020019012040031c440800630c81000c52102001885204002a4240800540881000a719020014c420400294a40800521880300a501005094a0200a1218040140628080280c409005014c0200a02942401045204802088601004110a120081310240102530080204a50900409482 else (if j < 19 then 0x204202a0240840538881080a619021014a420420290a4080843048100ca701020194c120403218440806428c81008c701020118c1204022a0040804538481008a611020114a320402218640804429081008842902009ce020401398240802640081004c709020098c220401314640802548081004a809020094e220401298640802529081004a429020090c4 else 0x20422218440844428c81088842102110ca420421398040842638081084c609021098a220421310640842619081084a801021094e120421298440842528c81084a421021090e2204212186408424290810848429021020c02042039c040840730481080e51102101c832042038c840840640081080c709021018c220420314640840621081080c32902101520)) else (if j < 21 then 0x2044038c640880638081100c609022018a220440310640880619081100a801022014e120440298440880528c81100a421022010c320425198040848430081090670102120cc12042419444084653008108c8701021190c120423214440846420c8108c661102118ca320422318040844538081088a609021114a2204222906408445190810888801021110e1 else (if j < 22 then 0x2044321804088642848110c841102218ce020443198240886328881108a601022114a1204422904408844380811088609022110a220442210640884338481108661102210ca320441318040882628481104c411022098632044129c040882530481104a51102209483204412200408824384811048611022090a320441210840880730081100e50902201c82 else 0x2048021824090042888118c660102318ca12046311c0408c44300811888509023110822046219c0408c43304811886511023094c0204612942408c25208811848701023090c1204612144408c2420c811846611023018c0204603142408c0620881180c319023014e0204602982408c0528881180a419023010c2204602146408883300811106509022208e0))))) else (if j < 34 then (if j < 28 then (if j < 25 then (if j < 24 then 0x20800294841000521482000a3310400112120800220441000438c820008621040010a520800210c41000340c82000672104000cc5204c02140409424280812846601025014a0204a029024094043008128085090241108120482198040904328481204a409024090c020481214240902420881204670102408cc120480310240900530081200a50902401482 else 0x208012a0041002538482004a611040094a3208012908410025194820048901040091012080121c441002430c82004852104009085208011a0441002338c82004662104008ca52080111c841002231482000e70104001cc120800394441000720c82000c801040018e120800318441000628c82000c42104001865208002a4041000540482000a711040014c3) else (if j < 26 then 0x208041982410083288820106419040208a32080321c04100643048200c8511040190832080319c24100633088200c651904018c8420803118641006229082008a701040114c120802294441004520c820088801040110e120802218441004428c82008842104010ce2208021986410043290820086429040108c42080131c041002630482004c51104009883 else (if j < 27 then 0x208211a0241042338882084661904108ca42082111c641042231082080e60104101ca120820390441040718c82080c701041018c120820314441040620c82080c321041015002082029c241040530882080a519041014842082028ca410404480820808809041010e220820218641040429082080842904100d022082019c6410403310820806529040288a2 else 0x2082311c24104623088208c4519041114c020822294241044520882088a319041110e020822218241044428882088841904110d002082219c241044330882088651904110c842082211c441044230c82084c601041098a120821310441042618c82084a701041094c120821294441042520c82084a321041091002082121c241042430882084851904109084))) else (if j < 31 then (if j < 29 then 0x20840318041080628482100c411042018632084029c041080530482100a511042014832084028c8410804400821008709042010c220840214641080421082100671104200cc32084019484104a230082094450904120cc0208241942410483208820904701041208c12082411444104643008208c8509041190822082319c04104633048208c651104118c83 else (if j < 30 then 0x2084411424108813808210c660104218ca12084319044108623808210c4609042188a22084309c2410844300821088509042110822084219c041084330482108651104210c832084211c241084230882104a601042094a120841290441082518c821048701042090c120841214441082420c82104680104208ce120841198441082328c821044711042088c3 else 0x20880214241100420882200660904400ca2208631180410c622848218c270104310cc0208621942410c43208821884701043108c1208612180410c2428482184841104308ce0208611982410c23288821844709043088c2208602980410c0528482180a411043014632086021c0410c04304821808511043010832086019c2410c03308821806519042208c0)) else (if j < 32 then 0x20c00210a41800419883000690906000d0220c0019c641800331083000652906000c8620c00124441800240c830004721060008c520c00114c41800148c830002821060004e5208c01940411423280822844601045010a0208a0210241140330082280650904410c8120882118041102420482204660104408ca12088111c041102230482200a409044010c0 else (if j < 33 then 0x20c01210841802419483004690106008d0120c0119c441802330c83004652106008c8520c01120441802238c830044621060088a520c010a064180213908300426290600810420c0031c041800630483000c5110600188320c0030c841800540083000a709060014c220c00294641800521083000a3290600112020c002202418004388830008619060010a4 else 0x20c0319064180623848300c4611060188a320c0311084180613888300c2619060110e020c0221824180442888300884190601106420c021a0041804338483008661106010ca320c021908418042404830084711060108c320c02114841804138c830082621060094e020c01298241802528883004a4190600946420c012200418024384830048611060090a3)))) else (if j < 40 then (if j < 37 then (if j < 35 then 0x20c2029c041840530483080a5110610148320c2028c8418404400830808709061010c220c20214641840421083080832906100d2020c201a0241840338883080661906100ca420c20190a418402408830804719061008c420c20114a41840140c830802721060284a220c041182418082288830104419060204c220c0409464180633808300c660906018ca2 else (if j < 36 then 0x20c221906418442400830884709061108c220c221146418441388830882619061094c020c21294241842520883084a319061090e020c2121824184242888308484190610906420c211a0041842338483084661106108ca320c211908418422404830844711061088c320c211148418421408830842719061084c420c20318041840628483080c41106101863 else 0x20c40198441880328c8310064210620090120c4011c441880230c831004521062004e320c2509804184a1284830904601061208a120c241104418481380830902609061204a220c2319804184632848308c6411061188e020c2311824184622888308c4419061184e120c2309844184443008308885090611108220c2220c641844338083088660906110ca2)) else (if j < 38 then 0x20c421942418843208831084701062108c120c421144418841384831082611062090c020c41214241882420883104831906208ce020c4119824188232888310464190620890020c4111c2418822308831044519062084e220c41098641880530083100a5090620148220c4028c6418804380831008609062010a220c40210641880419083100680106200ce1 else (if j < 39 then 0x20c621142418c4138083188260906308cc020c611942418c23208831844701063088c120c611144418c21384831842611063010c020c602142418c0420883180831906300ce020c601982418c03288831806419063008e120c601184418c0228c831802711062204c020c4409424188803808310c4601062188a120c4311044188613808310c260906210cc0 else 0x21000118842000229484000443108000522210000a06420001390840002629080004a6210000246420000410840000729066008a020ca1114041942130083280650106500c8120ca0118041940228483208260106408c8120c811180419022284832042701064084c120c80210241900330083200650906400c8220c8011824190022888318c2601063108c0))) else (if j < 43 then (if j < 41 then 0x21001218242002428884004841908009064210011a0042002338484004661108008ca3210011908420023194840044901080089012100111c442002230c84004452108008885210010a42420021408840042719080084c421001094a420020488840040819080080e421001018a42000421084000832908000cc3210001948420003214840004811080008e3 else (if j < 42 then 0x2100319044200623808400c4609080188a22100311064200613848400c2611080184a32100301c442006030c840088509080110822100219c042004330484008651108010c832100218c8420042400840084709080108c2210021146420042210840082809080104e2210020986420041290840080811080100e321002018842002528484004a411080090e0 else 0x210221106420441400840882709081104c2210220946420440404840880711081100c3210211906420423190840844611081088a3210211108420421404840842711081084c3210210948420420408840840719081080c42100601424200a1284840142411080280c1210050144420082284840104411080204c121004094442008120c84010061108018ca1)) else (if j < 44 then 0x2104401804208613008410c2509082180e0210430182420842208841082609082104a22104201c2420840308840940601081280a1210240980420481284840902411081200e02102401824204623008408c4509081188822102309c04204613048408c2511081180e121023018442044330084088650908110c822102218c6420442380840884609081108a2 else (if j < 45 then 0x28001318450002628ca0004a901400095012800129c450002530ca0004a52140009485280005140500009300a00012509400020e0280004182500008288a0000e80140001ce128000398450000728ca0000c901400019012800031c450000630ca0000c52140001885280002a80500005484a0000a811400014e3280002988500005294a0000a431083180c0 else 0x28020290a5000c4280a0014a501400290c0280052142500086280a0010a601400214a1280033940500066300a000cc509400194e0280032982500065288a0009050140011cc0280023942500046380a0008c609400118a2280022a00500045384a0008a611400114a3280014940500028300a0005050940009ce0280013982500027288a0004c801400098e1)))))) else (if j < 69 then (if j < 57 then (if j < 51 then (if j < 48 then (if j < 47 then 0x280222146500428280a0084e60140109ca1280213904500426380a0084c609401098a2280213106500425400a0084a709401094c2280212946500425210a00812501401020c0280204142500408208a0080e70140101cc128020394450040720ca0080c801401018e128020318450040628ca0080c42140101520280202a02500405388a0080a619401014a4 else 0x2804038c6500806380a0100c609402018a2280403106500805400a0100a709402014c2280402946500805210a00948501401214a0280242180500484284a008cc501401194c0280232942500465208a008c8701401190c1280232144500447280a0088c601401118a1280223104500445380a0088a609401114a2280222906500444400a00888709401110c2) else (if j < 49 then 0x280442140500865280a010ca409402190c0280432142500863380a0108c50140211881280422980500845284a0108a411402110e0280422182500844288a0104e50140209c81280413180500826284a0104c411402094e0280412982500825288a0104a419402091002804121c2500824308a01048519402020a0280404102500807300a0100e50940201c82 else (if j < 50 then 0x28400214a501405280a0204a501404090c0280803140501006204a0200a601404014a1280632140500c45280a0188a409403110c0280622142500c43380a0184c50140309881280612980500c25284a0184a411403090e0280612182500c24288a0180e50140301c812806038c4500c06300a0180c509403018822806029c0500c05304a0180a51140301483 else 0x284012946508025210a10048901420091012840121c450802430ca1004852142009085284004940508008300a1001050942001ce0284003982508007288a1000e419420019002840031c2508006308a1000c519420018842840030ca508005480a1000a809420014e2284002986508005290a1000a42942001140284002242508004408a10008719420010c4))) else (if j < 54 then (if j < 52 then 0x284032980508065284a100c8701420190c128403214450806420ca100c661142018ca3284023940508046300a1008c509420114e0284022982508045288a1008a419420111002840221c2508044308a1008851942011084284021986508043290a1005050142009cc0284013942508026380a1004c609420098a2284013106508025400a1004a709420094c2 else (if j < 53 then 0x2842119c450842330ca1081050142101cc0284203942508407208a1080e319421018e0284203182508406288a1080c41942101864284202a00508405384a1080a611421014a3284202908508404480a10808809421010e2284202186508404290a10186501420290a02840519805080a3284a1010a501420210c0284042142508083304a10106511420198a0 else 0x284232180508464284a108c841142118ce0284231982508463288a1088c501421114c0284222942508445208a10888701421110c128422214450844420ca1088680142110ce128422198450844328ca1084e501421098c0284213142508426208a1084c319421094e0284212982508425288a1084a419421091002842121c2508424308a1084851942109084)) else (if j < 55 then 0x284413102508826188a1104a601422094a1284412904508824380a11048609422090a2284412106508823400a1104670942208cc2284403940508807204a1100e311422018c0284403142508806208a1100c319422014e0284402982508805288a1100a419422011002844021c2508804308a1100851942128ca0284242140508483300a10906509421194a0 else (if j < 56 then 0x2846211c0508c25280a1184a409423090c0284612142508c24208a1184670142308cc1284603140508c06204a1180c311423014c0284602942508c05208a11808701423010c1284602144508883280a110c850142219081284431980508863284a110c4701422114a0284422902508844300a11088509422110822844219c0508843304a11086511422098a0 else 0x288002a00510005384a2000a611440014a3288002908510005194a20008901440011012880021c451000430ca2000852144001085288001a80510003484a2000681144000ce3288001988510003294a20004819440008e4284a02140509024280a12046601424014a0284802902509004300a1200850942318ca0284622140508c44204a1188660142310ca1)))) else (if j < 63 then (if j < 60 then (if j < 58 then 0x288021186510027280a2004c601440098a1288013104510025380a2004a609440094a2288012906510025190a20048801440090e128801218451002428ca2004842144008d20288011a02510023388a2004661944008ca428801120451002238ca20044621440020a0288003980510007284a2000e411440018e0288003182510006288a2000c41944001864 else (if j < 59 then 0x288051142510084280a2010660144020ca1288041904510082304a20104511440194a0288032180510064284a200c841144018ce0288031982510063288a200c6419440188e128803118451006228ca2008c501440114c0288022942510045208a20088701440110c128802214451004420ca2008680144010ce128802198451004328ca20086421440108e2 else 0x2882119c2510423308a20846519441089012882111c451042230ca2080e50144101c81288203180510406284a2080c411441018632882029c0510405304a2080a511441014832882028c8510404400a20808709441010c2288202146510404210a2080690144100d012882019c451040330ca20806521441009022882011c65100c2280a20146501440288c0)) else (if j < 61 then 0x288241142510464280a208c840944118cc0288231942510463208a208c4701441188c1288231144510445280a2088a409441110c0288222142510444208a2088670144110cc128822194451044320ca20884801441108e1288221184510426280a2084c409441094c0288212942510425208a2084a319441090e0288212182510424288a2084841944108d00 else (if j < 62 then 0x288412940510825204a2104a311442090c0288412142510824208a2104670144208cc1288411944510822400a21044709442088c2288403140510806204a2100c311442014c0288402942510805208a2100a319442010e0288402182510804288a2100841944200d002884019c2510803308a21006519442008e2288251140510483280a20906409441208c0 else 0x288621940510c43204a21884601443090a0288612102510c23300a21846509443088e0288611182510c05280a2180a40944301462288602180510c04284a2180841144300ce0288601982510c03288a21804709442208a0288431940510863204a210c4601442188a12884309c0510844280a2108840944210cc0288421942510843208a21084701442108c1))) else (if j < 66 then (if j < 64 then 0x28c00294451800520ca3000a3214600110028c0021c2518004308a300085194600108428c0020ca518003480a3000680946000ce228c001986518003290a300064294600094028c001242518002408a30004719460008c428c00114a518001488a30002819460004e4288a01940511023280a22044601444010a0288802102511003300a22006509443188a0 else (if j < 65 then 0x28c020986518026280a3004a601460094a128c01290451802518ca30048701460090c128c01214451802420ca3004832146008d0028c0119c2518023308a3004651946008c8428c011240518022404a30044711460088c328c011148518021408a30042719460084c428c010206518007280a3000c601460018a128c00310451800618ca3000a701460014c1 else 0x28c050942518083280a30104601460208a128c041104518081304a30102511460190a028c031980518063284a300c6411460188e028c031182518062288a300c4419460184e128c030984518045280a30088601460110a128c02210451804418ca3008670146010cc128c02194451804320ca30084801460108e128c02118451804228ca30082809460104e2)) else (if j < 67 then 0x28c2111c2518422308a308445194610850128c2109c451842130ca3080c5014610188128c202980518405284a3080a4114610146328c2021c0518404304a308085114610108328c2020c8518403400a3080670946100cc228c201946518403210a308049014610090128c2011c451840230ca308045214610050228c2009c65180c1280a30144501460284c0 else (if j < 68 then 0x28c241102518481300a3090250946118ca028c231902518462300a308c45094611888228c2309c0518461304a308885014611108128c221980518443284a30886411461108e028c221182518442288a30882801461104e128c220984518425280a3084a409461090c028c212142518424208a3084831946108ce028c211982518423288a3084641946108900 else 0x28c420982518824280a310484094620906228c411980518823284a31046411462088e028c411182518822288a31042801462084e128c410984518805280a3100a4094620146228c402180518804284a310084114620106328c4019c0518803304a3100651146200c8328c401200518802384a31004611462008a328c400a02518801388a30942501461208a0))))) else (if j < 81 then (if j < 75 then (if j < 72 then (if j < 70 then 0x28c810980519003280a32006409464008c028c801142518c42280a3188260146308ca028c611902518c22300a31844509463084e028c610982518c04280a318084094630106228c601980518c03284a31806411463008e028c601182518c02288a31802709462204a028c431140518862204a310c260146210ca028c421902518842300a31084509462104e0 else (if j < 71 then 0x300012a00600025384c0004a611800094a3300012908600024480c00048809800090e2300012186600024290c0001250180002481300004180600008284c0001041180001ce0300003982600007288c0000e419800019003000031c2600006308c0000c51980001884300002a40600005404c0000a711800014c3300002948600005214a32804501464088a0 else 0x300042180600084284c000cc50180019881300032980600065284c000ca411800190e0300032182600064288c0008e50180011c81300023180600046284c0008c411800114e0300022982600045288c0008a419800111003000221c2600044308c000885198000a0a0300014102600027300c0004e50980009c823000131c0600026304c0004c51180009883)) else (if j < 73 then 0x300213104600425380c0084a609801094a2300212906600424400c00848709801090c2300212146600409200c0081050180102081300203980600407284c0080e41180101c633002031c0600406304c0080c51180101883300202a00600405384c0080a611801014a3300202908600404480c00808809801010e23002021866000a4280c0010a50180021481 else (if j < 74 then 0x3004038c4600806300c0100c509802018823004029c0600805304c0100a51180201483300402200600804384c01008611801210a0300233100600465280c008ca409801190c0300232142600463380c0088e401801118a0300223102600445300c0088a509801114823002221c0600444304c008885118010a080300213940600427204c0084c601801098a1 else 0x300803100601005280c0200860180309880300612940600c24300c0180e401803018a0300603102600c05300c0180a509803010e0300602182600864280c0108c401802114a0300422902600844300c0108850980210ce0300413900600826280c0104c409802094c0300412942600825208c01048701802090c1300412144600808200c0100e50180201c81))) else (if j < 78 then (if j < 76 then 0x3040121c2608024308c1004851982009084304011a40608023404c1004671182008cc3304004140608008204c1000e60182001ca1304003904608006380c1000c609820018a2304003106608006190c1000a801820014e130400298460800528cc1000a42182001120304002202608004388c10008619820010a4304001a42608003408c1000671982000cc4 else (if j < 77 then 0x304041942608065280c100ca409820190c0304032142608064208c100c670182018cc1304031944608046280c1008c409820114c0304022942608045208c10088701820110c130402214460804420cc1008680182010ce130402198460804328cc1004e50182009c81304013180608026284c1004c411820094e0304012982608025288c1004a41982009100 else 0x304212904608424380c10848609821090a2304212106608423400c1084670982108cc2304204100608407280c1080e40982101c62304203180608406284c1080c411821018633042029c0608405304c1080a51182101483304202200608404384c10808611821010a3304201a40608403404c1080671182100cc3304051940608084280c1010840982020cc0)) else (if j < 79 then 0x3044030c4608805300c1100a509822014823044021c0608804304c1100851182200d003044019c2608803308c1090650182119480304232140608464204c108c660182118ca13042311c0608446200c1088a50182111481304222180608444284c1088841182110ce0304221982608443288c1084e401821098a0304213102608426188c1084a601821094a1 else (if j < 80 then 0x308001188609005200c1200850182400cc0304612900608c24280c1184660182301880304602940608c05204c11808601823010a13046019c0608c03304c110c650182211480304422140608844204c1108660182210ca13044211c0608826200c1104a50182209481304412180608824284c1104841182208ce0304411982608807200c1100c50182201881 else 0x308011a00610023384c2004661184008ca3308011240610022404c20044711840088c3308003940610007204c2000c601840018a130800310461000618cc2000a701840014c130800294461000520cc2000a321840011003080021c2610004308c2000851984001084308001a40610003404c2000671184000cc3308001948610002484c20004811840008e3)))) else (if j < 87 then (if j < 84 then (if j < 82 then 0x308041180610082284c200c850184019081308031980610063284c200c6411840188e0308031182610062288c2008a50184011481308022180610044284c2008841184010ce0308021982610043288c20086419840109003080211c2610042308c2004c50184009881308012980610025284c2004a411840094633080121c0610024304c2004851184009083 else (if j < 83 then 0x308212180610424284c2084841184108ce0308211982610423288c20844801841088e1308211184610407200c2080c501841018813082030c4610405300c2080a509841014823082028c6610404380c20808609841010a2308202106610403400c2080670984100cc2308201946610402480c20804809841008e23082011866100a2280c2010650184020c81 else 0x308403100610805280c2100a40984201462308402180610804284c2100841184200ce0308401982610803288c21004801842008e1308401184610482280c208c840184118ca0308231902610462300c208c4509841184e0308222900610444280c2088840984110cc0308221942610443208c20884701841108c1308213100610425280c2084a40984109462)) else (if j < 85 then 0x38000298470000528ce0000a421c0001120380002202700004388e0000861984401080308801940611002300c2184840184308ca0308611180610c05200c2180850184301081308601980610c03284c21804701843008c1308431140610844200c2108650184210c81308421180610825200c2104850184209081308411980610823284c21044701842088c1 else (if j < 86 then 0x380022980700045284e0008a411c00110e0380022182700044288e00050401c0009ca0380013902700026300e0004c509c00098823800129c0700025304e0004a511c0009483380012200700024384e00048611c00090a3380004900700008280e00010409c0001cc0380003942700007208e0000c701c00018c138000314470000620ce0000a801c00014e1 else 0x380213900700426280e0084c409c01094c0380212942700425208e00848701c01090c1380212144700408200e0080e501c0101c813802038c4700406300e0080c509c01018823802029c0700405304e0080a511c0101483380202200700404384e00808611c00210a0380033100700065280e000ca409c00190c0380032142700047200e0008c501c0011881))) else (if j < 90 then (if j < 88 then 0x3840029c0708005304e1000a511c2001483384002200708004384e10008611c20010a3384001a40708003404e10006711c2000cc3380603100700c05280e01808601c0209880380412940700824300e0100e401c02018a0380403102700805300e0100a509c02010e0380402182700464280e0088c401c01114a0380222902700444300e00888509c0110ce0 else (if j < 89 then 0x384031942708046200e1008a501c2011481384022180708044284e10088411c2010ce0384021982708043288e1004e401c20098a0384013102708026188e1004a601c20094a1384012904708024380e10048609c20090a2384012106708023400e10046709c2008cc2384004100708007280e1000e409c2001c62384003180708006284e1000c411c2001863 else 0x384222102708443300e10886509c21108e0384213100708426184e1084a501c2109481384212180708424284e10848411c2108ce0384211982708407200e1080e309c21018a0384203102708406188e1080a601c21014a1384202904708404380e10808609c21010a2384201a00708403384e10806611c2020ca0384032900708064280e100c8409c2018cc0)) else (if j < 91 then 0x4000119c280000820100001030a00001ca040000390280000718900000c602000018a140000310480000538100000a60a000014a240000290680000440100000870a000010c2384602900708c04280e11806601c2209480384412140708823300e1100c401c22014a0384402902708804300e11008509c2200ce0384401982708463280e1088a401c21110a0 else (if j < 92 then 0x40040294080080430100084c402001094a040021218080040818100080e402001018a040020310280040530100080a50a001010e04002021828004034010000c850200011880400022940800045205000088602000110a14000219c080002720100004e30a000098a040001310280002530100004a50a000094824000121c080002430500004851200008d00 else 0x200201880)))))))
def hardKey (i : ℕ) : ℕ := (hardBlock (i/32) >>> (35*(i%32))) % 34359738368

end PentagonGeneral

-- EasyTable

namespace PentagonGeneral
open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjMask (k : ℕ) := if k < 34 then (if k < 17 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then (0) else (46)) else (if k < 3 then (47) else (108))) else (if k < 6 then (if k < 5 then (109) else (159)) else (if k < 7 then (171) else (213)))) else (if k < 12 then (if k < 10 then (if k < 9 then (218) else (233)) else (if k < 11 then (263) else (267))) else (if k < 14 then (if k < 13 then (293) else (297)) else (if k < 15 then (299) else (if k < 16 then (301) else (329)))))) else (if k < 25 then (if k < 21 then (if k < 19 then (if k < 18 then (330) else (331)) else (if k < 20 then (360) else (361))) else (if k < 23 then (if k < 22 then (362) else (363)) else (if k < 24 then (401) else (405)))) else (if k < 29 then (if k < 27 then (if k < 26 then (417) else (421)) else (if k < 28 then (425) else (429))) else (if k < 31 then (if k < 30 then (645) else (660)) else (if k < 32 then (661) else (if k < 33 then (677) else (693))))))) else (if k < 51 then (if k < 42 then (if k < 38 then (if k < 36 then (if k < 35 then (724) else (802)) else (if k < 37 then (834) else (842))) else (if k < 40 then (if k < 39 then (850) else (858)) else (if k < 41 then (899) else (1098)))) else (if k < 46 then (if k < 44 then (if k < 43 then (1114) else (1291)) else (if k < 45 then (1322) else (1323))) else (if k < 48 then (if k < 47 then (1354) else (1355)) else (if k < 49 then (1370) else (if k < 50 then (1386) else (1387)))))) else (if k < 59 then (if k < 55 then (if k < 53 then (if k < 52 then (1550) else (1558)) else (if k < 54 then (1566) else (1610))) else (if k < 57 then (if k < 56 then (1618) else (1622)) else (if k < 58 then (1626) else (1630)))) else (if k < 63 then (if k < 61 then (if k < 60 then (1684) else (1686)) else (if k < 62 then (1748) else (1750))) else (if k < 65 then (if k < 64 then (1834) else (1858)) else (if k < 66 then (1866) else (if k < 67 then (1874) else (1882)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjTerms (k : ℕ) := if k < 34 then (if k < 17 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then (([(1,2),(2,3),(3,4),(4,5),(5,1),(6,1),(6,3),(6,4),(7,2),(7,4),(7,5),(6,7),(0,0),(0,0),(0,0),(0,0),(0,0),(0,2),(0,5),(0,3),(0,1),(0,4),(0,2),(0,5),(0,3),(0,1),(0,4),(0,6),(0,7)] : List (ℕ × ℕ))) else (([(2,3),(3,4),(4,5),(6,3),(6,4),(7,2),(7,4),(7,5),(6,7),(0,0),(0,0),(0,0),(0,2),(0,5),(0,1),(0,4),(0,6)] : List (ℕ × ℕ)))) else (if k < 3 then (([(2,3),(3,4),(4,5),(6,3),(6,4),(7,2),(7,4),(7,5),(6,7),(0,0),(0,0),(0,0),(0,1),(0,4)] : List (ℕ × ℕ))) else (([(1,2),(3,4),(4,5),(6,3),(6,4),(7,4),(7,5),(6,7),(0,0),(0,0),(0,0),(0,5),(0,3),(0,2),(0,4),(0,6),(0,7)] : List (ℕ × ℕ))))) else (if k < 6 then (if k < 5 then (([(1,2),(3,4),(4,5),(6,3),(6,4),(7,4),(7,5),(6,7),(0,0),(0,2),(0,3),(0,2),(0,4),(0,7)] : List (ℕ × ℕ))) else (([(1,2),(4,5),(5,1),(6,1),(6,4),(7,2),(7,4),(7,5),(6,7),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,3)] : List (ℕ × ℕ)))) else (if k < 7 then (([(4,5),(6,4),(7,2),(7,4),(7,5),(6,7),(0,0),(0,3),(0,1),(0,4),(0,2),(0,3),(0,4)] : List (ℕ × ℕ))) else (([(2,3),(4,5),(5,1),(6,1),(6,4),(7,4),(7,5),(6,7),(0,0),(0,2),(0,1),(0,2),(0,5),(0,7)] : List (ℕ × ℕ)))))) else (if k < 12 then (if k < 10 then (if k < 9 then (([(2,3),(4,5),(5,1),(6,1),(6,4),(7,4),(7,5),(6,7),(0,0),(0,5),(0,3),(0,4),(0,3),(0,6)] : List (ℕ × ℕ))) else (([(1,2),(2,3),(4,5),(6,4),(7,4),(7,5),(6,7),(0,0),(0,2),(0,4),(0,3),(0,4),(0,7)] : List (ℕ × ℕ)))) else (if k < 11 then (([(1,2),(2,3),(5,1),(6,1),(6,3),(7,2),(7,5),(6,7),(0,0),(0,0),(0,0),(0,4),(0,5),(0,3),(0,1)] : List (ℕ × ℕ))) else (([(1,2),(2,3),(5,1),(6,1),(6,3),(7,2),(7,5),(6,7),(0,0),(0,2),(0,1)] : List (ℕ × ℕ))))) else (if k < 14 then (if k < 13 then (([(2,3),(6,3),(7,2),(7,5),(6,7),(0,0),(0,3),(0,4),(0,5),(0,3),(0,7)] : List (ℕ × ℕ))) else (([(2,3),(6,3),(7,2),(7,5),(6,7),(0,0),(0,3),(0,2),(0,7)] : List (ℕ × ℕ)))) else (if k < 15 then (([(2,3),(6,3),(7,2),(7,5),(6,7),(0,0),(0,1),(0,2)] : List (ℕ × ℕ))) else (if k < 16 then (([(2,3),(6,3),(7,2),(7,5),(6,7),(0,0),(0,3),(0,4),(0,7)] : List (ℕ × ℕ))) else (([(5,1),(6,1),(6,3),(7,5),(6,7),(0,0),(0,2),(0,3),(0,1),(0,1),(0,7)] : List (ℕ × ℕ)))))))) else (if k < 25 then (if k < 21 then (if k < 19 then (if k < 18 then (([(5,1),(6,1),(6,3),(7,5),(6,7),(0,0),(0,5),(0,1),(0,6)] : List (ℕ × ℕ))) else (([(5,1),(6,1),(6,3),(7,5),(6,7),(0,0),(0,2),(0,1)] : List (ℕ × ℕ)))) else (if k < 20 then (([(1,2),(6,3),(7,5),(6,7),(0,0),(0,0),(0,0),(0,5),(0,3),(0,6),(0,7)] : List (ℕ × ℕ))) else (([(1,2),(6,3),(7,5),(6,7),(0,0),(0,2),(0,3),(0,7)] : List (ℕ × ℕ))))) else (if k < 23 then (if k < 22 then (([(1,2),(6,3),(7,5),(6,7),(0,0),(0,5),(0,1),(0,6)] : List (ℕ × ℕ))) else (([(1,2),(6,3),(7,5),(6,7),(0,0),(0,2),(0,1)] : List (ℕ × ℕ)))) else (if k < 24 then (([(1,2),(3,4),(5,1),(6,1),(7,2),(7,5),(6,7),(0,0),(0,0),(0,0),(0,1),(0,2),(0,5),(0,4),(0,7)] : List (ℕ × ℕ))) else (([(1,2),(3,4),(5,1),(6,1),(7,2),(7,5),(6,7),(0,0),(0,1),(0,4),(0,5),(0,4),(0,7)] : List (ℕ × ℕ)))))) else (if k < 29 then (if k < 27 then (if k < 26 then (([(3,4),(7,2),(7,5),(6,7),(0,0),(0,0),(0,0),(0,2),(0,5),(0,7)] : List (ℕ × ℕ))) else (([(3,4),(7,2),(7,5),(6,7),(0,0),(0,4),(0,5),(0,7)] : List (ℕ × ℕ)))) else (if k < 28 then (([(3,4),(7,2),(7,5),(6,7),(0,0),(0,2),(0,3),(0,7)] : List (ℕ × ℕ))) else (([(3,4),(7,2),(7,5),(6,7),(0,0),(0,4),(0,3),(0,7)] : List (ℕ × ℕ))))) else (if k < 31 then (if k < 30 then (([(1,2),(6,1),(6,4),(7,2),(7,4),(6,7),(0,0),(0,5),(0,1),(0,1),(0,4),(0,7)] : List (ℕ × ℕ))) else (([(1,2),(6,1),(6,4),(7,2),(7,4),(6,7),(0,0),(0,2),(0,1),(0,6),(0,7)] : List (ℕ × ℕ)))) else (if k < 32 then (([(1,2),(6,1),(6,4),(7,2),(7,4),(6,7),(0,0),(0,5),(0,1),(0,7)] : List (ℕ × ℕ))) else (if k < 33 then (([(5,1),(6,4),(7,2),(7,4),(6,7),(0,0),(0,5),(0,4),(0,7)] : List (ℕ × ℕ))) else (([(5,1),(6,4),(7,2),(7,4),(6,7),(0,0),(0,5),(0,1),(0,7)] : List (ℕ × ℕ))))))))) else (if k < 51 then (if k < 42 then (if k < 38 then (if k < 36 then (if k < 35 then (([(2,3),(6,1),(6,4),(7,4),(6,7),(0,0),(0,1),(0,2),(0,6),(0,7)] : List (ℕ × ℕ))) else (([(2,3),(4,5),(5,1),(6,3),(7,2),(6,7),(0,0),(0,0),(0,0),(0,2),(0,1),(0,2),(0,3),(0,6)] : List (ℕ × ℕ)))) else (if k < 37 then (([(4,5),(6,1),(6,3),(6,7),(0,0),(0,0),(0,0),(0,3),(0,1),(0,6)] : List (ℕ × ℕ))) else (([(4,5),(6,1),(6,3),(6,7),(0,0),(0,5),(0,1),(0,6)] : List (ℕ × ℕ))))) else (if k < 40 then (if k < 39 then (([(4,5),(6,1),(6,3),(6,7),(0,0),(0,3),(0,4),(0,6)] : List (ℕ × ℕ))) else (([(4,5),(6,1),(6,3),(6,7),(0,0),(0,5),(0,4),(0,6)] : List (ℕ × ℕ)))) else (if k < 41 then (([(1,2),(3,4),(4,5),(6,1),(7,2),(6,7),(0,0),(0,0),(0,0),(0,5),(0,3),(0,2),(0,1)] : List (ℕ × ℕ))) else (([(3,4),(4,5),(5,1),(7,4),(7,5),(0,0),(0,5),(0,4),(0,1),(0,4)] : List (ℕ × ℕ)))))) else (if k < 46 then (if k < 44 then (if k < 43 then (([(3,4),(4,5),(5,1),(7,4),(7,5),(0,0),(0,5),(0,4)] : List (ℕ × ℕ))) else (([(1,2),(2,3),(5,1),(6,4),(7,2),(7,5),(0,0),(0,2),(0,1),(0,6)] : List (ℕ × ℕ)))) else (if k < 45 then (([(2,3),(6,1),(6,4),(7,2),(7,5),(0,0),(0,2),(0,5),(0,1),(0,2)] : List (ℕ × ℕ))) else (([(2,3),(6,1),(6,4),(7,2),(7,5),(0,0),(0,1),(0,2),(0,6)] : List (ℕ × ℕ))))) else (if k < 48 then (if k < 47 then (([(5,1),(6,4),(7,5),(0,0),(0,5),(0,1)] : List (ℕ × ℕ))) else (([(5,1),(6,4),(7,5),(0,0),(0,2),(0,1),(0,6)] : List (ℕ × ℕ)))) else (if k < 49 then (([(5,1),(6,4),(7,5),(0,0),(0,5),(0,4)] : List (ℕ × ℕ))) else (if k < 50 then (([(1,2),(6,1),(6,4),(7,5),(0,0),(0,5),(0,1)] : List (ℕ × ℕ))) else (([(1,2),(6,1),(6,4),(7,5),(0,0),(0,2),(0,1),(0,6)] : List (ℕ × ℕ)))))))) else (if k < 59 then (if k < 55 then (if k < 53 then (if k < 52 then (([(1,2),(2,3),(3,4),(7,2),(7,4),(0,0),(0,0),(0,0),(0,2),(0,5),(0,1),(0,4)] : List (ℕ × ℕ))) else (([(1,2),(2,3),(3,4),(7,2),(7,4),(0,0),(0,2),(0,3)] : List (ℕ × ℕ)))) else (if k < 54 then (([(1,2),(2,3),(3,4),(7,2),(7,4),(0,0),(0,0),(0,0),(0,2),(0,5)] : List (ℕ × ℕ))) else (([(3,4),(7,4),(0,0),(0,4),(0,5),(0,1),(0,4)] : List (ℕ × ℕ))))) else (if k < 57 then (if k < 56 then (([(3,4),(7,4),(0,0),(0,4),(0,3)] : List (ℕ × ℕ))) else (([(3,4),(7,4),(0,0),(0,2),(0,3)] : List (ℕ × ℕ)))) else (if k < 58 then (([(3,4),(7,4),(0,0),(0,4),(0,5)] : List (ℕ × ℕ))) else (([(3,4),(7,4),(0,0),(0,0),(0,0),(0,2),(0,5)] : List (ℕ × ℕ)))))) else (if k < 63 then (if k < 61 then (if k < 60 then (([(1,2),(6,3),(7,2),(7,4),(0,0),(0,2),(0,1),(0,7)] : List (ℕ × ℕ))) else (([(1,2),(6,3),(7,2),(7,4),(0,0),(0,2),(0,3)] : List (ℕ × ℕ)))) else (if k < 62 then (([(2,3),(6,3),(7,4),(0,0),(0,1),(0,2),(0,7)] : List (ℕ × ℕ))) else (([(2,3),(6,3),(7,4),(0,0),(0,3),(0,2)] : List (ℕ × ℕ))))) else (if k < 65 then (if k < 64 then (([(2,3),(4,5),(5,1),(6,1),(6,4),(7,2),(0,0),(0,2),(0,1),(0,2),(0,5)] : List (ℕ × ℕ))) else (([(4,5),(6,4),(0,0),(0,0),(0,0),(0,3),(0,1)] : List (ℕ × ℕ)))) else (if k < 66 then (([(4,5),(6,4),(0,0),(0,5),(0,1)] : List (ℕ × ℕ))) else (if k < 67 then (([(4,5),(6,4),(0,0),(0,3),(0,4)] : List (ℕ × ℕ))) else (([(4,5),(6,4),(0,0),(0,5),(0,4)] : List (ℕ × ℕ)))))))))
end PentagonGeneral

-- EasyTapes

namespace PentagonGeneral
def adjTape (k : ℕ) := if k < 2080 then (if k < 1089 then (if k < 552 then (if k < 515 then (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then (0x3000ff005ff010ff010ff010ff010ff00b40044000000804402000070440400a060440600a050440800a040440a00a030440c00a020440e00a010441000a000442700a) else (if k < 2 then (0x73010ff010ff010ff010ff01035044000000704402000060440400b050440600b040440800b030440a00b020440c00b010440e00b000442300bd1044) else (0xf90241f01a15026ff016ff0132b04400000060440200d050440400d040440600d030440800d020440a00d010440c00c000441f00c68044ff044))) else (if k < 4 then (0xb40242101a220261f01a2c0262400fc30162204400000050440200e040440400d030440600d020440800d010440a00c000441b00ccb044ff044) else (if k < 5 then (0xb40242101a220261f01a270262900d1a044000060404402016030440400d020440600d010440800c000441700c01044ff044ff044) else (0xb40242601a13044000060304402019020440400d010440600c000441300c11044ff044ff044)))) else (if k < 9 then (if k < 7 then (0x770190d04400006020440200f010440400c000440f00c02044ff044ff044) else (if k < 8 then (0x370190804400006010440200c000440b00cdb044ff044) else (0x1300604044000060004407002a3044ff044))) else (if k < 10 then (0x3002010440300261044ff044) else (if k < 11 then (0x11c044ff044) else (0xdb044))))) else (if k < 18 then (if k < 15 then (if k < 13 then (0xa4044) else (if k < 14 then (0x77044) else (0x53044))) else (if k < 16 then (0x37044) else (if k < 17 then (0x22044) else (0x13044)))) else (if k < 512 then (if k < 19 then (0x9044) else (if k < 20 then (0x3044) else (0x44))) else (if k < 513 then (0x3000ff011ff011ff011ff011ff011ff00b) else (if k < 514 then (0x31011ff011ff012ff012ff012ff00b) else (0xd7020210262001a1e0402e016110404b016ac015ff015ff00e)))))) else (if k < 527 then (if k < 521 then (if k < 518 then (if k < 516 then (0xb40262201a210422001a26042040202100f1e0423b0160c0425e01698015ff00e) else (if k < 517 then (0x9f01a140422201a2104220019260422600d1e0421d0162601a62016ff015) else (0x9f019140422201a1f0422200d1e0422e00d110422c016ff016))) else (if k < 519 then (0x9f0191404222019180422900d2804228019c2016) else (if k < 520 then (0xb301a2300d2004227019a5016) else (0xe00198a00f)))) else (if k < 524 then (if k < 522 then (0xa60197600f) else (if k < 523 then (0xdb019) else (0xa4019))) else (if k < 525 then (0x7700d) else (if k < 526 then (0x5300c) else (0x3700c))))) else (if k < 545 then (if k < 530 then (if k < 528 then (0x2200c) else (if k < 529 then (0x1300c) else (0x9000))) else (if k < 531 then (0x3000) else (if k < 544 then (0x0) else (0x73011ff011ff012ff012ff01235044000000704402000060440400b050440600b040440800b030440a00b020440c00b010440e00b000442300b)))) else (if k < 548 then (if k < 546 then (0xc2024180392d030130383302f1903ec3016ff0162b04400000060440201605044040160404406016030440800e020440a00e010440c00d000441f00daa044) else (if k < 547 then (0xc20261503829040020371403e260400301104037030111a03e25041040150303706016040402103e3a0322d03e22044000000504402016040440401603044060160204408016010440a00f000441b00d20044ff044) else (0x870251703922042160382804117038260420302e00037040421f03e1a044000190404402036030440001603037020440603e010440803d000441700d68044ff044))) else (if k < 550 then (if k < 549 then (0x870261703922042180381304400019030440201a02044040370104406038000441300f89044ff044) else (0x7701a0d04400019020440201a010440401a000440f00f8a044ff044)) else (if k < 551 then (0x3701a08044000190104402019000440b00f72044ff044) else (0x1301a0404400019000440700f48044ff044))))))) else (if k < 1037 then (if k < 1025 then (if k < 558 then (if k < 555 then (if k < 553 then (0x3008010440300c13044ff044) else (if k < 554 then (0x2da044) else (0xa4044))) else (if k < 556 then (0x77044) else (if k < 557 then (0x53044) else (0x37044)))) else (if k < 561 then (if k < 559 then (0x22044) else (if k < 560 then (0x13044) else (0x9044))) else (if k < 562 then (0x3044) else (if k < 1024 then (0x44) else (0xd0011ff01f520111501f620121901f6e0121801e7e0121f01e8a0121f01ea800b))))) else (if k < 1031 then (if k < 1028 then (if k < 1026 then (0x80011ff021400161901e4d0161a01e5b0161b01e6a0161c01e790161e0229500e) else (if k < 1027 then (0xb40202401a1f0412301a23020270141d0413d0161c041480161801e5c0161a01e6a016160228900e) else (0xa001a130422401a1f041230191e0200401a02021260191f02003019350141c0414b016150415b016150227800e))) else (if k < 1029 then (0xa0019130422401a1f041210191d04102021040192700d1d0433c016160424e0160e0226d00e) else (if k < 1030 then (0xa001913042230191e0422300d1d0432e00d170424100e0d0225e00e) else (0xa00191304223019170422900d170421000d2d0195400e)))) else (if k < 1034 then (if k < 1032 then (0xd801918042310194700d) else (if k < 1033 then (0xde0193e00d) else (0xdb019))) else (if k < 1035 then (0xa4019) else (if k < 1036 then (0x77019) else (0x5300d)))))) else (if k < 1062 then (if k < 1056 then (if k < 1040 then (if k < 1038 then (0x3700c) else (if k < 1039 then (0x2200c) else (0x1300c))) else (if k < 1041 then (0x9002) else (if k < 1042 then (0x3000) else (0x0)))) else (if k < 1059 then (if k < 1057 then (0xea011ff02e3e0123202f440123c02f4a0123d02f5a03b3d02f7203b) else (if k < 1058 then (0xc2030180382b02e1503e2c02f050121a03d2c02f0401204037030101f03d3602f020100703b260163602f0100e0803b350163702f4c03b3002d6a03b) else (0x870401903920040160382004104037020111a0381f030030370302e04037020111d03e1f030030410301600045030370401602037020412203e23031040160303b030140503b0200d2e03d2c03107016020413e03b2502d6203b))) else (if k < 1060 then (0x72037140421a0391f041150381e0420202e0403701011190381d0410202e0004b030370101101049000372203e1d0430202e01047020360301600046030370100d2a03e1c041030160303b0200e0503b0100d3803c1d0415a03b) else (if k < 1061 then (0x72037140421803920042170381f0410004e000371f03e1f0410104c00037030412603e1d0430301600038030413403e160415203b) else (0x7201a14042180381b0421b03e1b0422603e190433203e120424a03b))))) else (if k < 1068 then (if k < 1065 then (if k < 1063 then (0x7201a140421801a150422103e130422d03e0d0424203b) else (if k < 1064 then (0xa003a190422503a3c03c) else (0xa60193403c))) else (if k < 1066 then (0xa4019) else (if k < 1067 then (0x77019) else (0x53019)))) else (if k < 1071 then (if k < 1069 then (0x3700c) else (if k < 1070 then (0x2200c) else (0x1300c))) else (if k < 1073 then (if k < 1072 then (0x900c) else (0x3000)) else (if k < 1088 then (0x0) else (0xd202e080373302e03040090383102e04037030100403803024090383602f05012040370401004038030240a0383602f050120004f030370601204037040100703d0200b0a0384102f050120503b050100603b0400b0803d0200b0b0384102f050120503b050120603b0500b0703b0400b0903c0300b0b0382b04400000060440201d050440401e040440602b030440000b0703b020440100b0803b010440200b0903b000440300b0a03b0300b0c034)))))))) else (if k < 1583 then (if k < 1544 then (if k < 1101 then (if k < 1095 then (if k < 1092 then (if k < 1090 then (0x950400b03726041020110d038250410302e0403702010030380304007038250410302e0005e03037030120005d0403703011040380202408038250410302e0105b02036030160105903037040160005804037030110503e0302409038240410302e0105602037030160105403038040160105203037040140603e0300d0703e020240b0382204400000050440201e04044000510303b0304400016000500403b02044020160503b010440200e0703c000440200b0903e0200b0b03887044) else (if k < 1091 then (0x950400b0372104100037050410e0382004100068030370202e0006704037020110f0382004100066030410202e01064030370201501062040370200e0503e020260a0381a0440001e040440203703044000610303802044000160105f0303701044010140603e000440100d0603e020260b038e0044) else (0x630400e039210420d0381f0410006c04037010111003813044000360304402036020440006b03037010440106904037000440000d1203e11044ff044))) else (if k < 1093 then (0x63040130380d0440003602044020360104404037000440f03821044ff044) else (if k < 1094 then (0x37037080440002a0104402036000440b03717044ff044) else (0x13027040440001a0004407036fa044)))) else (if k < 1098 then (if k < 1096 then (0x301c010440301cd1044) else (if k < 1097 then (0x8a3044) else (0x77044))) else (if k < 1099 then (0x53044) else (if k < 1100 then (0x37044) else (0x22044))))) else (if k < 1538 then (if k < 1104 then (if k < 1102 then (0x13044) else (if k < 1103 then (0x9044) else (0x3044))) else (if k < 1536 then (0x44) else (if k < 1537 then (0xaa01a280111601f2a0111601f370121b01f3e0122201f460122101e550122901f5e0123101f660123101f7d00b) else (0x9c01a170212001a21021210141f0212f0161d0203e016230214401623021530162302163016230210006d070216b00e)))) else (if k < 1541 then (if k < 1539 then (0xa101a120402601a1d021230192302129014230213601623021440162302153016230216300e) else (if k < 1540 then (0xa1019120402601a17020040410007723019170200404101075040192900d170200404102072030193601417020040410306e020194400e1b0205b00e) else (0xa101912042240191604101021040192300d16043010210007d030190207a040192700d160430102100079030193d016150410102100078030434c00d))) else (if k < 1542 then (0xa101912042240191704100080040192300d170430107e030192f00d160434500d) else (if k < 1543 then (0xd9019160432900d110423e00d) else (0xe50193700d)))))) else (if k < 1570 then (if k < 1550 then (if k < 1547 then (if k < 1545 then (0xdb019) else (if k < 1546 then (0xa4019) else (0x77019))) else (if k < 1548 then (0x53019) else (if k < 1549 then (0x3700d) else (0x2200c)))) else (if k < 1553 then (if k < 1551 then (0x1300c) else (if k < 1552 then (0x900c) else (0x3002))) else (if k < 1568 then (0x0) else (if k < 1569 then (0xc002e130122a02e180123102e1d0122f02e020100602e220122d02e020110602e010102f03b2c02e020120602e020100603b010243403b2c02e020120602e030120603b0100b4303b2c02c0000b010820602b0300b000810502b0200b0803b0000b4903b) else (0x8702e1c0391d02e180382302e020111a0382302e0301604037040141b03d2302e02016010930303704016040370200e2003c2302e010160308f0202f040160403b020120603b010242503b2302e000160308b0302f030160008a0403b0200e0703b0000b3403b2302e030860402b0200e010840402d0200e0703b0000b4403b))))) else (if k < 1576 then (if k < 1573 then (if k < 1571 then (0x73037130421a0391d04101011160381d0410102e000aa0403701011190381d0410102e010a80303701016010a6040370100e1d03e1c0410102e020a30203601016020a003037040162703e1c0410102e0209d02037010160209a03038030160503b0100d2e03b1c0410102e010980302d0100e020950303b0200e0603b0000b3f03b) else (if k < 1572 then (0x73037130421a0391804100037040411703818041000be04041010bc040370000d1a03e18041000bb04041020b80303701016010b62403e17041000b504041020b20303802016010b0030370000d2b03e17041000af04041030ab020340200e0503b0000d3a03b) else (0x73037130421a03817041000cb030371903e17041010c903037020c62003e17043010c40303800016020c12b03e17043010bf030430200e3b03c))) else (if k < 1574 then (0x7301a130421a03817041000ce1d03e17041010cc2703e160430100e3603c) else (if k < 1575 then (0xa103a130422303e110433103c) else (0xad0192d03c)))) else (if k < 1579 then (if k < 1577 then (0xa4019) else (if k < 1578 then (0x77019) else (0x53019))) else (if k < 1581 then (if k < 1580 then (0x37019) else (0x2200c)) else (if k < 1582 then (0x1300c) else (0x900c))))))) else (if k < 1639 then (if k < 1610 then (if k < 1604 then (if k < 1601 then (if k < 1584 then (0x3004) else (if k < 1600 then (0x0) else (0xcb02e0f0382c02e020100403802024090382c02e04012040370301004038020240a0382c02e03012010ed0303704012000ec04037030100603e020240a0382c02e02012020e90303803012020e60303705012050380300b0703e020240b0382c02e01012040e10201e02012030dd0303804012000dc0503b050120603b0300b0903e0200b0b0382c02c0000b040d70302b0100b040d20303b0300b010d00503b0400b000cf0603b0400b0803b0300b0a03c0200b0c034))) else (if k < 1602 then (0x63030100391e041010110c0371d0410202e04037010110e0381d0410202e0011d03037010110111b04037020110f0381d0410202e0111902036010160211603037020160111404037020110603e01024080381d0410202e0111202036000120310e03038020160210b03037030160010a050380200d0703e010240a0381c0410202e011080203700016041030203701016030ff0303803016010fd04038040160603c0200b0903e0100b0a0381c0410202e000fc0302d050f6020340100e030f20303b0200e020ef0403b0400e0603b0300d0803c0200b0a03c0100b0c034) else (if k < 1603 then (0x63040100391f0410d0381e041011420403700011001410e0381e0410213e03037000110213b04037010121003e1e04102138030380001503134030370201600133050380100d1303e1d0410312f02037000160312b03038020160112904038030160603e0100d0803e010240a0381d04103125020340000e04120020340200e0111e0403b0300e0603c0200d0803c0100b0903c010240c034) else (0x4e03714042100381904100037040410d03818041001590404101157040370000d0f03e18041001560404102153030370001401151050380000d1103e1804100150040410214d03038010160114b040380200e0603e0000d1403e170410014a0404103146020340100e011440403c0200d0603c0100d0803c0000b1703c)))) else (if k < 1607 then (if k < 1605 then (0x4e03714042100381804300165000371203e170410116303037011611603e170410115f03038000160115d040380100d1903e170430115b030430100e0015a0403c0100d0603c0000d1f03c) else (if k < 1606 then (0x4e037140421003818043140381704100167040380000d1703e17041001660403c0000d2403c) else (0x7303a130421903e120422603c))) else (if k < 1608 then (0x7e03a2503c) else (if k < 1609 then (0x77038) else (0x5301c))))) else (if k < 1632 then (if k < 1613 then (if k < 1611 then (0x3701a) else (if k < 1612 then (0x22019) else (0x1300c))) else (if k < 1614 then (0x900c) else (if k < 1615 then (0x3004) else (0x0)))) else (if k < 1635 then (if k < 1633 then (0x7002e060371e02e0203703024060371f02e0303702011001aa0403702010060371f02e0303701011021a70303702011011a50403703011060371f02e001a40203601012021a103037020120219e03037030120019d0503803010070381f02e0019c030410419702036010120319303037020120219004038030120118e0503804012070381f02e0018d030410418802037000110518202037010120417d0303702012031790403803012011770603e0401200176070382204400000050440203404044011740203403044021710303b020440316d0403b010440100b0216a0503b000440300b011680603b0500b08034) else (if k < 1634 then (0x70040030371e04101011001cc0403701011040371d0410102e011ca0303701011011c80403702016040371d0410102e011c60303700011031c20303701011011c00503802012050381d0410102e021bd0203600012031b90303701016021b60403802016011b40503803016070381a0440001e040440203703044011b20203702044021af030370104400016021ac040380004402016001ab0603e040160703868044) else (0x70041030371f041011d80403700011001d7040371e041021d40303700011011d20503801014070381304400036030440203602044001d10303701044011cf040380004400016011cd050380201407038a8044))) else (if k < 1637 then (if k < 1636 then (0x47040070371a0410003704041060370d04400036020440203601044001db0303700044001da050380000d07038c6044) else (0x37037080440002a0104402036000440b037c9044)) else (if k < 1638 then (0x1303604044000290004407037b8044) else (0x3029010440302a9a044)))))) else (if k < 2052 then (if k < 1645 then (if k < 1642 then (if k < 1640 then (0x2976044) else (if k < 1641 then (0x53044) else (0x37044))) else (if k < 1643 then (0x22044) else (if k < 1644 then (0x13044) else (0x9044)))) else (if k < 2049 then (if k < 1646 then (0x3044) else (if k < 2048 then (0x44) else (0xb301a210121a01f270122001f2c0122001f390122001f011f30501f400121f01f011f10501f021ee0501f460121f01f011ec0501f021e90501f031e50501f4c0121f01f011e30501e021e00501e031dc0501e6100b))) else (if k < 2050 then (0xa001a130212301a170210021e0502123016160210021d050210221a0401a2801415021002190502102216040213501615041002150502102212040210420d030193a014150410020c050210220904021042040301e49016150410020305021022000401f041fb0301e051f50301b5000e) else (if k < 2051 then (0xa2019110412401a16041012440401901242210191604101240040210223d0401928014150410123b0402103237030193501615041012350402104230020190422b030193a00e15041012290402104224020190421f0301b4a00e) else (0xa20191104124019160410125c040190025b2301915041022580301902255040192800d1504102252030190324e030193500e150410324a0201903246030194400e))))) else (if k < 2058 then (if k < 2055 then (if k < 2053 then (0xa20191104124019110410026b0301901269040192400d100410026803019022650301902262040192800d1004100261030410225e030193e00e) else (if k < 2054 then (0xd90191004300271040190027029019100430126e030190126c040193100d) else (0xd90191004300272040192c00d))) else (if k < 2056 then (0xdb019) else (if k < 2057 then (0xa4019) else (0x77019)))) else (if k < 2061 then (if k < 2059 then (0x53019) else (if k < 2060 then (0x37019) else (0x2200c))) else (if k < 2063 then (if k < 2062 then (0x1300c) else (0x900c)) else (if k < 2064 then (0x3002) else (0x1))))))))) else (if k < 2634 then (if k < 2180 then (if k < 2120 then (if k < 2092 then (if k < 2086 then (if k < 2083 then (if k < 2081 then (0x7102a1502e170392002e01010140381f02e010110502e02010170381e02e000110029f0502e030120402e010101c03b1d02e0129d0502e010120129b0402e030120503b0000b2103b1c02e012990502e032950402e02012022920302e020102e03b1b02e012900502e0328c0402e052860302e03012002850503b0100b3303b1b02c012830502c0327f0402b052790301e0000b052730301e0300b0703b0000b3803b) else (if k < 2082 then (0x740371202e1a03916041002d80502e010111603816041002d70502e022d404037010111903816041002d30502e032cf0303701016012cd04037020121c03815041002cc0502e042c70202e042c20303703016002c1040370100d2003b15041002c00502e042bb0202e042b60303801016032b2030370200e2d03b15041002b10502e042ac0201e052a60201e052a0030340300e0603b0000b3403b) else (0x75037110411a0391604101306040370030517038160410230203037022ff04037010161903816041022fc03039032f80303700016022f5040370000d1e03e15041032f102036032ed03038042e803037030162803c15041032e402034042df02034042da030340200e002d90503b0000d3003b))) else (if k < 2084 then (0x75037110411a0381604101321040370032017038160410231d030370231a020371e03e150410231703038033130303701016003122503e150410330e020340330a030340100e013083203c) else (if k < 2085 then (0x75037110411a0381104100331030370132f020371a03e110410032e030380232b03037013292203e10041003280304102325030340000e013232e03c) else (0xa203a10041003370403a003361e038100430133403034013322a03c)))) else (if k < 2089 then (if k < 2087 then (0xa203a10041003382603c) else (if k < 2088 then (0xa4019) else (0x77019))) else (if k < 2090 then (0x53019) else (if k < 2091 then (0x37019) else (0x22019))))) else (if k < 2114 then (if k < 2095 then (if k < 2093 then (0x1300c) else (if k < 2094 then (0x900c) else (0x3004))) else (if k < 2112 then (0x2) else (if k < 2113 then (0x6302e0f0391f02e010100d0371c02e01011003850403701010100381b02e00011023820302e02012003810403702010110381b02e0337d0302e0001103379030370201201377040370301005038010240a0381b02e033730302e0436e03038010120336a030370301200369050380301006038010240b0381b02e033650302e0535f0203605359030380101203355040380301201353050380300b0803c0100b0b0381b02c0334f0302b053490202b06342020340000b0533c030340200b023390503b0400b0703b0300b0803b020280c034) else (0x50037120411003917041013d204037000110d03816041023cf03037023cc04037010120e03816041023c903039033c50303700012023c204037020160f03816041033be02036033ba03038043b50303701016013b305038020141203815041033af02037043aa02036043a50303800016033a104038020160139f050380200d0703e010240a038150410339b02035043960203405390020340538a030340100e03386040340300e0703c0200b0803c010240c034)))) else (if k < 2117 then (if k < 2115 then (0x500371204111038160410140404037004030d038160410240003037023fd0403700014003fc0e03816041023f903038033f50303700016013f3050380100e1003816041033ef02036033eb03038033e70403801016013e5050380100d1303e15041033e102034043dc02034043d7030340100e023d4040340200d0703c0100d1603c) else (if k < 2116 then (0x500371204111038160410141f040370041e0d038160410241b0303701419050380000d0f03816041024160303802413040380000e01411050380000d1203e150410340d0203403409030340000e02406040340100d0703c0000d1503c) else (0x500371204111038110410042d030370042c14038110410042b030380142904038014271603e11041004260304102423030340000e01421040340000d1c03c))) else (if k < 2118 then (0x7403a11042004330403800432140381004101430030340142e1f03c) else (if k < 2119 then (0x7403811042004341c03c) else (0x77038)))))) else (if k < 2149 then (if k < 2126 then (if k < 2123 then (if k < 2121 then (0x53037) else (if k < 2122 then (0x3701c) else (0x22019))) else (if k < 2124 then (0x13019) else (if k < 2125 then (0x900c) else (0x3009)))) else (if k < 2146 then (if k < 2144 then (0x2) else (if k < 2145 then (0x6e02e01024060371b02e010110048d0403701010060371b02e000110248a0303701011014880403702011060371b02e0348403037000110348003037010110147e0503802010070381b02e04479020360447403037000110347004038020120146e0503803012070381b02e044690203705463020360545d030370101203459040380201202456050380301200455070381b02c04450020340544a0203406443020340000b0543d030340100b04438040340200b024350603c0400b08034) else (0x470400803717041014db04037000110303717041024d803037024d504037010160403716041024d203037034ce0303700012014cc05038010120503816041034c802036034c403037034c00403801016014be05038020160503816041034ba02037044b502036044b00303700016034ac0403801016024a905038030160603815041034a502034044a0020340549a0203405494030340100e03490040340200e0148e0603c0300d08034))) else (if k < 2147 then (0x4704108037170410150c040370050b0403716041025080303701506050380001405038160410250303037025000403800016014fe05038010140503816041034fa02036034f603037034f20403801016014f0050380200e0503816041034ec02034044e702034044e2030340000e034de040340200e004dd0603c0200d08034) else (if k < 2148 then (0x470410803717041005260b03816041015240403801522050380000d05038160410251f030370251c040380000e0151a050380100d0503816041035160203403512030340000e0250f040340100d0050e0603c0100d08034) else (0x420390d0381204104038005320b0381104100531030370152f040380152d050380000d05038110410052c0304102529030340000e01527040340100d0603c0000c08034))))) else (if k < 2155 then (if k < 2152 then (if k < 2150 then (0x4f038120420053804038005370a03811042015350303401533040340000d0f03c) else (if k < 2151 then (0x4f03812042005391303c) else (0x53038))) else (if k < 2153 then (0x37037) else (if k < 2154 then (0x22037) else (0x1301c)))) else (if k < 2176 then (if k < 2156 then (0x901a) else (if k < 2157 then (0x300c) else (0x3))) else (if k < 2178 then (if k < 2177 then (0x4d0410059000037190410158e03036000110158c01037180410158a030370001102587030370101200586030381704101584030410358003037000110257d04038010120157b0303817041015790304104574020360456f03037000110356b0403801012025680303817041015660304104561020370555b020360555503037000110455004038010120354c050381a0440001e0404402034030440154a02034020440254703034010440454203034000440000b0453d040340200b0253a06034) else (0x4c040015b90103717041025b603037015b40203817041025b103037025ae0403800012015ac0303816041035a802036035a403037035a004038000120259d0503813044000330304402037020440159b020360104402598030370004403594040380101602591050384d044)) else (if k < 2179 then (0x4c041005c40203817041015c204038015c0050380d04400036020440203601044005bf0303700044015bd0403800016015bb0503878044) else (0x37041080440002a01044020360004404038005c50503887044))))))) else (if k < 2592 then (if k < 2563 then (if k < 2186 then (if k < 2183 then (if k < 2181 then (0x130360404400029000440703781044) else (if k < 2182 then (0x3029010440302a6d044) else (0x2952044))) else (if k < 2184 then (0x37044) else (if k < 2185 then (0x22044) else (0x13044)))) else (if k < 2560 then (if k < 2187 then (0x9044) else (if k < 2188 then (0x3044) else (0x44))) else (if k < 2561 then (0xb301a006032201a1201d006020401f016000401a210101201f005ff0401f015fd0401f2d0121201f005fc0401f015fa0401f025f70401f320121201f005f60401f015f40401f025f10401f035ed0401f380121101d005ec0401f015ea0401f025e70401f035e30401f055dd030193d0121101d005dc0401f015da0401f025d70401f035d30401f055cd0301b065c6030194500b) else (if k < 2562 then (0xb301a0063a2401a10020006390402101637040192301610020006360402102633030190263004019280140f0200062f040210262c0301a036280301903624040192c00e0f020006230402102620030200361c0302104617030193a0160f0410061604021026130301f0360f030210460a0301b05604030194000d) else (0xb301a006642401910041016620301901660040190065f22019100430165d030190265a030190265704019280140f041016550302002652030190364e030190364a040192c00d0f0410164803020036440201903640030190463b030193b00d))))) else (if k < 2569 then (if k < 2566 then (if k < 2564 then (0xb301a0067c24019100410167a030190167804019006772201910043016750301902672030190266f040192800d0f0410266c02019026690301903665030193600d) else (if k < 2565 then (0xd90191004300682040190068129019100430167f030190167d040193100d) else (0xd90191004300683040192c00d))) else (if k < 2567 then (0xdb019) else (if k < 2568 then (0xa4019) else (0x77019)))) else (if k < 2572 then (if k < 2570 then (0x53019) else (if k < 2571 then (0x37019) else (0x2200d))) else (if k < 2574 then (if k < 2573 then (0x1300c) else (0x900c)) else (if k < 2575 then (0x3002) else (0x1)))))) else (if k < 2604 then (if k < 2598 then (if k < 2595 then (if k < 2593 then (0x86039006ce190391102e006cd0402e016cb0402e01010150381102e006ca0402e016c80402e00012016c60403701010190381002e006c50402e016c30402e036bf0302e01012016bd04037010101d03b0f02e006bc0402e016ba0402e036b60302e046b10303702012016af040370000b2103b0f02e006ae0402e016ac0402e036a80302e046a3030380569d03037030122c03b0f03f0069c0402c0169a0402c036960302b056900201e0568a0303405684040340200b3203b) else (if k < 2594 then (0x86039007091a03910041007080402e0170604037000161703810041007050402e0270203037026ff04037010161903810041006fe0402e026fb03039036f703037036f304037020141c0380f041006f20402e036ee0202e036ea03038046e50303701016016e3050380000d2103b0f041006e20402e036de0202b046d902033046d403034046cf040340200e2e03b) else (0x86039007331a0381004101731030370172f040370072e17038100410172c0303902729030370272604037010161903810043027230202e02720030380371c0303702719020382203e0f041027160202e03712020330370e030340370a040340200e2a03b))) else (if k < 2596 then (0x86039007491a038100410174703037017450403700744170381004101742030380273f030370173d020381e03e100430273a02033027370303402734040340100e2703c) else (if k < 2597 then (0xa203a100410074f0403a0074e1e038100430174c030340174a040340000d2403c) else (0xa203a1004300750030342203c)))) else (if k < 2601 then (if k < 2599 then (0xa4019) else (if k < 2600 then (0x77019) else (0x53019))) else (if k < 2602 then (0x37019) else (if k < 2603 then (0x22019) else (0x1300d))))) else (if k < 2627 then (if k < 2624 then (if k < 2605 then (0x900c) else (if k < 2606 then (0x3004) else (0x2))) else (if k < 2625 then (0x62039007a7110391002e007a60402e017a404037000100d03810041007a30402e027a00302e000120179e04037010100e038100410079d0402e0279a0302e0379603037000120279304037020120f03810041007920402e0278f0302e0378b03038047860303701012017840503802010120380f041007830402e027800302e0477b0203604776030380477104038010120276e050380200b0703e010240a0380f03f0076d0402c0276a0302c04765020340575f02033057590303405753040340200b017510603b0200b0803c010230c034) else (if k < 2626 then (0x62039007e81103810041017e60302e017e404037000160d03810041017e20302e027df03037027dc04037010160e03810041017da0302e027d703038037d303037027d005038010141003810041017ce0302e037ca02036037c603038037c20403800016027bf050380100d1303e0f041017bd0302e037b902034047b402033047af03034047aa040340100e017a80603c0100b1603c) else (0x620390081111038100410180f030370180d040370080c0d038100410180a0303802807030370180505038000140f038100410280202036027ff03038027fc04038027f9050380000d1103e10043027f602034037f202033037ee03034037ea040340100e007e90603c0000d1503c)))) else (if k < 2630 then (if k < 2628 then (0x62039008251103810041018230303700822140381004101820030380181e040380181c000381503e100410281902033028160303402813040340000d008121b03c) else (if k < 2629 then (0x7503a100410082b040380082a1403810041018280303401826040340000d1903c) else (0x75038100430082c000341b03c))) else (if k < 2632 then (if k < 2631 then (0x77038) else (0x53037)) else (if k < 2633 then (0x3701c) else (0x2201a)))))))) else (if k < 3139 then (if k < 3079 then (if k < 2664 then (if k < 2658 then (if k < 2637 then (if k < 2635 then (0x13019) else (if k < 2636 then (0x900d) else (0x300c))) else (if k < 2656 then (0x3) else (if k < 2657 then (0x46039008870803711041008860402e0188404037000100403710041008830402e0288003036000120187e040370101104037100410087d0402e0287a030370387603037000120187405038010100503810041008730402e0386f020360386b030370386704038000120286405038020120503810041008630402e0385f020360485a0203604855030370485004038010120284d05038020120084c060380f03f0084b0402c038470203404842020340583c02033058360303405830040340100b0282d0603c0300b08034) else (0x46039008c60803711041018c403036018c204037000160403710041018c003037028bd03037018bb05038000120503810041018b903041028b603037028b304038028b005038010160503810041018ae03041038aa02036038a603037038a204038000160289f050380201605038100410189d03041038990203404894020330488f030340488a040340100e018880603c0200d08034)))) else (if k < 2661 then (if k < 2659 then (0x46039008ed0803711041018eb03037008ea0b03810041018e803037018e604038018e405038000140503810041028e102036028de03037028db04038028d8050380100e0503810041028d502034038d102033038cd03034038c9040340000d018c70603c0100d08034) else (if k < 2660 then (0x420390d03811043008ff04038008fe0b03810041018fc03037018fa04038018f8050380000d0503810041028f502033028f203034028ef040340000d008ee0603c0000d08034) else (0x50038110430090504038009040b03810041019020303401900040340000d0f03c))) else (if k < 2662 then (0x5003811043009061303c) else (if k < 2663 then (0x53038) else (0x37037))))) else (if k < 3073 then (if k < 2667 then (if k < 2665 then (0x22037) else (if k < 2666 then (0x13036) else (0x901c))) else (if k < 2668 then (0x300d) else (if k < 3072 then (0x4) else (0xb301a009472201a1201f01945030180194304019220121101f019410301a0293e030180293b04019260101101f019390301d029360301a03932030190392e040192a0101101f0192c0301d029290301d039250301f04920030190491b040192e00b1101f019190301d029160301d039120301e0490d0301b05907030194000b)))) else (if k < 3076 then (if k < 3074 then (0xb301a009793001a00978030190197603019019740401900973230190a020009720302001970030190296d030190296a04019280160a02000969030200196703021029640301903960030190395c040192c00e0a0200095b030200195903021039550201903951030190494c03019039480501b3100d) else (if k < 3075 then (0xb301a009973001a00996030190199403019019920401900991230190a04100990030200198e030190298b0301902988040192800e0a0410098703020029840201902981030190397d030190297a0501b2d00d) else (0xe5019009a103019009a0040190099f2a0190a0410099e030190199c030190199a0401901998050192900d))) else (if k < 3077 then (0xe5019009a403019009a304019009a22b019) else (if k < 3078 then (0xdb019) else (0xa4019)))))) else (if k < 3108 then (if k < 3085 then (if k < 3082 then (if k < 3080 then (0x77019) else (if k < 3081 then (0x53019) else (0x37019))) else (if k < 3083 then (0x22019) else (if k < 3084 then (0x1300c) else (0x900c)))) else (if k < 3105 then (if k < 3086 then (0x3002) else (if k < 3104 then (0x1) else (0x86039009e8190391102e019e60302e019e40403700011170381002e019e20302e029df0302e029dc0403701012190381002e019da0302e029d70302e039d303037039cf04037010101d03b0f02e019cd0302e029ca0302e039c603038049c103037039bd050380000b2103b0f02e019bb0302c029b80302c049b30202b049ae03034049a9040340000b039a52c03b))) else (if k < 3106 then (0x8603900a1a2603900a190302e01a170303601a150403700a14170380b04100a130302e01a110303902a0e0303702a0b04037010161a0380a04100a0a0302e02a070202e02a040303803a0003037029fd050380100e1d0380a041009fc0302e029f90202e039f502033039f103034039ed04034039e9000342803b) else (if k < 3107 then (0x8603900a362603900a350302e01a330303701a310403700a30170380b04100a2f0302e01a2d0303802a2a0303701a28050380000e1b0380a04100a270302e02a240203302a210303402a1e0403402a1b010342403b) else (0xae03a00a400303800a3f0403a00a3e1e0380b04300a3d0303501a3b0303401a390403401a37010342103c))))) else (if k < 3114 then (if k < 3111 then (if k < 3109 then (0xae03a00a430303400a420403400a4120034) else (if k < 3110 then (0xa4038) else (0x77019))) else (if k < 3112 then (0x53019) else (if k < 3113 then (0x37019) else (0x22019)))) else (if k < 3117 then (if k < 3115 then (0x13019) else (if k < 3116 then (0x900c) else (0x3004))) else (if k < 3137 then (if k < 3136 then (0x2) else (0x6203900a87110381002e01a850302e01a8304037000110d0381004101a810302e02a7e0303602a7b04037010120e0381004101a790302e02a760303803a720303702a6f0503801012100381004101a6d0302e03a690202e03a650303803a610403803a5d0503802012120380f03f01a5b0302c03a570202c04a520203304a4d0303404a48040340000b03a44050340200b1503c)) else (if k < 3138 then (0x6203900ab71d03900ab60302e01ab40303601ab20403700ab10d0380b04100ab00302e01aae0303802aab0303701aa905038000160f0380b04100aa80302e02aa50203602aa20303802a9f0403802a9c0503801016110380a04100a9b0302e02a980203303a940203303a900303403a8c0403403a88050340100d1403c) else (0x6203900ad01d03900acf0303801acd0303700acc140380b04100acb0304101ac90303801ac70403801ac5050380000e0f0380b04100ac40304102ac10203302abe0303402abb0403402ab8050340000d1303c))))))) else (if k < 3617 then (if k < 3586 then (if k < 3145 then (if k < 3142 then (if k < 3140 then (0x8103a00ada0303800ad90403800ad8140380b04100ad70303501ad50303401ad30403401ad11803c) else (if k < 3141 then (0x8103a00add0303400adc0403400adb16034) else (0x77038))) else (if k < 3143 then (0x53037) else (if k < 3144 then (0x37037) else (0x2201c)))) else (if k < 3148 then (if k < 3146 then (0x1301a) else (if k < 3147 then (0x9019) else (0x300c))) else (if k < 3584 then (0x3) else (if k < 3585 then (0xb301a00b0d3001a00b0c0301901b0a0301801b0804019220120c01d00b070301f01b050301902b020301802aff04019260120c01f00afe0301f01afc0301f02af90301903af50301903af1040192a0120c01f00af00301f01aee0301f02aeb0301f03ae70301904ae20301903ade0501b3100b) else (0xb301a00b2b3001a00b2a0301901b280301901b260401900b25230190a02000b240302101b220301902b1f0301902b1c04019280160a02000b1b0302102b180201902b150301903b110301902b0e0501b2d00d))))) else (if k < 3592 then (if k < 3589 then (if k < 3587 then (0xe501900b350301900b340401900b332a0190a04100b320301901b300301901b2e0401901b2c050192900d) else (if k < 3588 then (0xe501900b380301900b370401900b362b019) else (0xdb019))) else (if k < 3590 then (0xa4019) else (if k < 3591 then (0x77019) else (0x53019)))) else (if k < 3595 then (if k < 3593 then (0x37019) else (if k < 3594 then (0x22019) else (0x1300d))) else (if k < 3597 then (if k < 3596 then (0x9009) else (0x3002)) else (if k < 3616 then (0x1) else (0x8603900b692603900b680302e01b660303601b640403700012170380b02e00b630302e01b610303902b5e0303602b5b04037010121a0380a02e00b5a0302e02b570202e02b540303803b500303702b4d05038010121d0380a02e00b4c0302c02b490202b03b450202c03b410303403b3d0403403b39050340000b2203b)))))) else (if k < 4096 then (if k < 3623 then (if k < 3620 then (if k < 3618 then (0x8603900b872603900b860303901b840303601b820403700b81170380b04101b7f0202e01b7d0303802b7a0303701b7805038000161b0380a04101b760202e02b730202e02b700303402b6d0403402b6a050340000d1f03b) else (if k < 3619 then (0xae03a00b910303800b900403a00b8f1e0380b04300b8e0303501b8c0303401b8a0403401b88040341e03c) else (0xae03a00b940303400b930403400b9220034))) else (if k < 3621 then (0xa4038) else (if k < 3622 then (0x77019) else (0x53019)))) else (if k < 3626 then (if k < 3624 then (0x37019) else (if k < 3625 then (0x22019) else (0x13019))) else (if k < 3627 then (0x900d) else (if k < 3628 then (0x3004) else (0x2))))) else (if k < 4102 then (if k < 4099 then (if k < 4097 then (0xb301a00bb63001a00bb50301901bb30301701bb10401900bb0210190c01f01bae0201701bac0301902ba90301702ba60401901ba4250190b01f01ba20200702b9f0201702b9c0301903b980301702b950501b2d00b) else (if k < 4098 then (0xe501900bc20301900bc10401900bc03101900bbf0201900bbe0301901bbc0301901bba0401901bb80501900bb728019) else (0xe501900bc50301900bc40401900bc32b019))) else (if k < 4100 then (0xdb019) else (if k < 4101 then (0xa4019) else (0x77019)))) else (if k < 4105 then (if k < 4103 then (0x53019) else (if k < 4104 then (0x37019) else (0x22019))) else (if k < 4107 then (if k < 4106 then (0x13019) else (0x9004)) else (if k < 4108 then (0x3002) else (0x1)))))))))
end PentagonGeneral

-- EasyCheck

namespace PentagonGeneral
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure AShape where
  t : ℕ
  u : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AShape.key (v : AShape) := (((((v.t*32+v.u)*32+v.a)*32+v.b)*32+v.c)*32+v.d)*32+v.e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AShape.canon (v : AShape) : Prop := v.t=v.u →
  v.a*32^4+v.b*32^3+v.c*32^2+v.d*32+v.e ≤ v.b*32^4+v.a*32^3+v.e*32^2+v.d*32+v.c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance (v : AShape) : Decidable v.canon := inferInstanceAs (Decidable (_ → _ ≤ _))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AShape.val (v : AShape) : ℕ → ℕ
  | 0 => 1 | 1 => v.a | 2 => v.b | 3 => v.c | 4 => v.d | 5 => v.e | 6 => v.t | 7 => v.u | _ => 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjPrice (v : AShape) (m : ℕ) := ((adjTerms m).map (fun ij => v.val ij.1 * v.val ij.2)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjCap (m : ℕ) := if m=0 then 99 else 25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjCheck (v : AShape) (w : ℕ) : Bool :=
  if w<68 then decide (adjPrice v w ≤ adjCap w)
  else if w=68 then decide (¬v.canon)
  else decide (w-69<2945 ∧ hardKey (w-69)=v.key)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure ATape where
  code : ℕ
  left : ℕ
  sym : ℕ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ATape.next (s : ATape) : ℕ × ATape :=
  let new := s.left=0
  let w := if new then s.code%4096 else s.sym
  let n := if new then (s.code/4096)%256 else s.left-1
  let more := if new then s.code/1048576 else s.code
  (w,⟨more,n,if w>68 then w+1 else w⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def runAdj : List AShape → ATape → Bool
  | [], _ => true
  | v::vs, st => let q := st.next; adjCheck v q.1 && runAdj vs q.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjShapes (t u a : ℕ) : List AShape :=
  let n := 20-t-u-a
  (List.range (n+1)).flatMap fun b =>
    (List.range (n-b+1)).flatMap fun c =>
      (List.range (n-b-c+1)).map fun d => ⟨t,u,a,b,c,d,n-b-c-d⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def adjChecked (t u a : ℕ) := runAdj (adjShapes t u a) ⟨adjTape ((t*16+u)*32+a),0,0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem adj_mem (v : AShape) (h : v.t+v.u+v.a+v.b+v.c+v.d+v.e=20) :
    v ∈ adjShapes v.t v.u v.a := by
  rcases v with ⟨t,u,a,b,c,d,e⟩
  change t+u+a+b+c+d+e=20 at h
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr ?_,List.mem_flatMap.mpr ⟨c,List.mem_range.mpr ?_,List.mem_map.mpr ⟨d,List.mem_range.mpr ?_,?_⟩⟩⟩
  all_goals dsimp
  all_goals first | omega | congr 1 <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem adjRun_sound (vs : List AShape) (v : AShape) (st : ATape) (hv : v ∈ vs) (h : runAdj vs st=true) :
    ∃ w, adjCheck v w=true := by
  induction vs generalizing st with
  | nil => simp at hv
  | cons z zs ih =>
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hv with rfl|hz
    · exact ⟨_,hp⟩
    · exact ih _ hz ht
end PentagonGeneral

-- EasySound

namespace PentagonGeneral
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def adjAxis (c : Cell) : ℕ := if c.val<5 then 0 else if c.val<12 then c.val-4 else 8
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def adjPick (m : ℕ) (e : EIx) : Option (ℕ × ℕ) :=
  let ij := edgePair e
  if ij.1.val<12 ∧ ij.2.val<12 ∧ maskColor (adjMask m) ij.1=maskColor (adjMask m) ij.2 then
    some (adjAxis ij.1,adjAxis ij.2) else none

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem adjWiring : ∀ k : Fin 68, adjTerms k.val=(List.finRange 50).filterMap (adjPick k.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem sum_filter_map {α β : Type} (xs : List α) (f : α→Option β) (g : β→ℕ) :
    ((xs.filterMap f).map g).sum = (xs.map fun x => ((f x).map g).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem adjPrice_eq (v : AShape) (m : Fin 68) :
  adjPrice v m.val = ∑ e : EIx,
    if maskColor (adjMask m) (edgePair e).1=maskColor (adjMask m) (edgePair e).2 then
      edgeCap (fun c => v.val (adjAxis c)) e else 0 := by
  rw [adjPrice,adjWiring, sum_filter_map,← List.ofFn_eq_map,List.sum_ofFn]
  apply sum_congr rfl; intro e _
  dsimp [adjPick,edgeCap]
  have zero (x : Cell) (hx : ¬x.val<12) : v.val (adjAxis x)=0 := by
    simp [adjAxis,hx,show ¬x.val<5 by omega,AShape.val]
  by_cases h1 : (edgePair e).1.val < 12 <;> by_cases h2 : (edgePair e).2.val <12 <;>
    by_cases he : maskColor (adjMask m) (edgePair e).1 = maskColor (adjMask m) (edgePair e).2 <;>
    simp_all <;> split <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private def adjCertDigit (p k : ℕ) : ℕ := p / 32^k % 32

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem adjCertDigit_succ (p x k : ℕ) (hx : x < 32) :
    adjCertDigit (p*32+x) (k+1) = adjCertDigit p k := by
  change ((p*32+x)/32^(k+1))%32 = (p/32^k)%32
  rw [pow_succ',←Nat.div_div_eq_div_mul,show (p*32+x)/32=p by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem adjCertDigit_zero (p x : ℕ) (hx : x < 32) : adjCertDigit (p*32+x) 0 = x := by
  change ((p*32+x)/32^0)%32=x
  rw [pow_zero,Nat.div_one,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod_of_dvd _ (dvd_refl _),Nat.mod_eq_of_lt hx]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem adjCertDigit_single (p : ℕ) (hp : p < 32) : adjCertDigit p 0 = p := by
  simp [adjCertDigit,Nat.mod_eq_of_lt hp]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem adjSize_eq (v : AShape) (h : v.t+v.u+v.a+v.b+v.c+v.d+v.e=20) :
    packedSize v.key = (fun c => v.val (adjAxis c)) := by
  rcases v with ⟨t,u,a,b,c,d,e⟩
  change t+u+a+b+c+d+e=20 at h
  have ht : t<32 := by omega
  have hu : u<32 := by omega
  have ha : a<32 := by omega
  have hb : b<32 := by omega
  have hc : c<32 := by omega
  have hd : d<32 := by omega
  have he : e<32 := by omega
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 4 = a
    rw [adjCertDigit_succ _ _ 3 he, adjCertDigit_succ _ _ 2 hd, adjCertDigit_succ _ _ 1 hc, adjCertDigit_succ _ _ 0 hb, adjCertDigit_zero _ _ ha]
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 3 = b
    rw [adjCertDigit_succ _ _ 2 he, adjCertDigit_succ _ _ 1 hd, adjCertDigit_succ _ _ 0 hc, adjCertDigit_zero _ _ hb]
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 2 = c
    rw [adjCertDigit_succ _ _ 1 he, adjCertDigit_succ _ _ 0 hd, adjCertDigit_zero _ _ hc]
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 1 = d
    rw [adjCertDigit_succ _ _ 0 he, adjCertDigit_zero _ _ hd]
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 0 = e
    rw [adjCertDigit_zero _ _ he]
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 6 = t
    rw [adjCertDigit_succ _ _ 5 he, adjCertDigit_succ _ _ 4 hd, adjCertDigit_succ _ _ 3 hc, adjCertDigit_succ _ _ 2 hb, adjCertDigit_succ _ _ 1 ha, adjCertDigit_succ _ _ 0 hu, adjCertDigit_single _ ht]
  · change adjCertDigit ((((((t*32+u)*32+a)*32+b)*32+c)*32+d)*32+e) 5 = u
    rw [adjCertDigit_succ _ _ 4 he, adjCertDigit_succ _ _ 3 hd, adjCertDigit_succ _ _ 2 hc, adjCertDigit_succ _ _ 1 hb, adjCertDigit_succ _ _ 0 ha, adjCertDigit_zero _ _ hu]
  · rfl
  · rfl
  · rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem adjRawFloor (s : Cell → ℕ) (M : MassData s) (mask : ℕ) :
    (if mask=0 then 100 else 26) ≤ ∑ e : EIx,
    if maskColor mask (edgePair e).1=maskColor mask (edgePair e).2 then edgeCap s e else 0 := by
  let good (e : EIx) := maskColor mask (edgePair e).1=maskColor mask (edgePair e).2
  have le : (∑ e, if good e then M.edges e else 0) ≤ ∑ e, if good e then edgeCap s e else 0 := by
    apply sum_le_sum; intro e _
    by_cases hc : good e <;> simp [hc,M.cap]
  apply le_trans _ le
  by_cases hz : mask=0
  · subst mask
    have hh := M.rows .low trivial
    change (∑ e, (-1 : ℤ)*(M.edges e : ℤ)) + (∑ _ : Vertex, (0:ℤ)) ≤ -100 at hh
    simp only [neg_one_mul,sum_neg_distrib,sum_const_zero,add_zero,neg_le_neg_iff] at hh
    have min : 100 ≤ ∑ e, M.edges e := by exact_mod_cast hh
    simpa [good,maskColor] using min
  · have hh := M.rows (.cut mask) trivial
    change (∑ e, (if good e then (-1:ℤ) else 0)*(M.edges e : ℤ)) + (∑ _ : Vertex, (0:ℤ)) ≤ -26 at hh
    have neg : (∑ e, (if good e then (-1:ℤ) else 0)*(M.edges e : ℤ)) =
        -((∑ e, if good e then M.edges e else 0 : ℕ) : ℤ) := by
      push_cast
      rw [←sum_neg_distrib]
      apply sum_congr rfl; intro e _
      by_cases he : good e <;> simp [he]
    rw [neg] at hh
    simp only [sum_const_zero,add_zero,neg_le_neg_iff] at hh
    simp only [if_neg hz]
    exact_mod_cast hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem adjCheapImpossible (v : AShape) (h : v.t+v.u+v.a+v.b+v.c+v.d+v.e=20) (m : Fin 68)
    (cheap : adjPrice v m ≤ adjCap m) (M : MassData (packedSize v.key)) : False := by
  have floor := adjRawFloor _ M (adjMask m)
  rw [adjSize_eq v h] at floor
  rw [← adjPrice_eq] at floor
  have tab : ∀ i : Fin 68, adjMask i=0 ↔ i.val=0 := by decide +kernel
  by_cases hm : m.val=0
  · simp [adjCap,hm,show adjMask 0=0 by decide +kernel] at floor cheap
    omega
  · have hn := (tab m).not.mpr hm
    simp [adjCap,hm,hn] at floor cheap
    omega
end PentagonGeneral

-- EasyBand0_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand0_0 : ∀ a : Fin 21, adjChecked 0 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand1_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand1_0 : ∀ a : Fin 20, adjChecked 1 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand1_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand1_1 : ∀ a : Fin 19, adjChecked 1 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand2_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand2_0 : ∀ a : Fin 19, adjChecked 2 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand2_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand2_1 : ∀ a : Fin 18, adjChecked 2 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand2_2

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand2_2 : ∀ a : Fin 17, adjChecked 2 2 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand3_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand3_0 : ∀ a : Fin 18, adjChecked 3 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand3_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand3_1 : ∀ a : Fin 17, adjChecked 3 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand3_2

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand3_2 : ∀ a : Fin 16, adjChecked 3 2 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand3_3

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand3_3 : ∀ a : Fin 15, adjChecked 3 3 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand4_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand4_0 : ∀ a : Fin 17, adjChecked 4 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand4_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand4_1 : ∀ a : Fin 16, adjChecked 4 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand4_2

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand4_2 : ∀ a : Fin 15, adjChecked 4 2 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand4_3

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand4_3 : ∀ a : Fin 14, adjChecked 4 3 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand4_4

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand4_4 : ∀ a : Fin 13, adjChecked 4 4 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand5_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand5_0 : ∀ a : Fin 16, adjChecked 5 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand5_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand5_1 : ∀ a : Fin 15, adjChecked 5 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand5_2

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand5_2 : ∀ a : Fin 14, adjChecked 5 2 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand5_3

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand5_3 : ∀ a : Fin 13, adjChecked 5 3 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand6_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand6_0 : ∀ a : Fin 15, adjChecked 6 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand6_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand6_1 : ∀ a : Fin 14, adjChecked 6 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand6_2

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand6_2 : ∀ a : Fin 13, adjChecked 6 2 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand7_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand7_0 : ∀ a : Fin 14, adjChecked 7 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand7_1

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand7_1 : ∀ a : Fin 13, adjChecked 7 1 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyBand8_0

namespace PentagonGeneral
set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem adjBand8_0 : ∀ a : Fin 13, adjChecked 8 0 a.val=true := by decide +kernel
end PentagonGeneral

-- EasyAll

namespace PentagonGeneral
theorem allAdjChecked (t u a : ℕ) (hT : t+u≤8) (ho : u≤t) (hA : t+u+a≤20) : adjChecked t u a=true := by
  have a0 : t < 9 := by omega
  interval_cases t
  · have hu : u ≤ 0 := by omega
    interval_cases u
    · exact adjBand0_0 ⟨a, by omega⟩
  · have hu : u ≤ 1 := by omega
    interval_cases u
    · exact adjBand1_0 ⟨a, by omega⟩
    · exact adjBand1_1 ⟨a, by omega⟩
  · have hu : u ≤ 2 := by omega
    interval_cases u
    · exact adjBand2_0 ⟨a, by omega⟩
    · exact adjBand2_1 ⟨a, by omega⟩
    · exact adjBand2_2 ⟨a, by omega⟩
  · have hu : u ≤ 3 := by omega
    interval_cases u
    · exact adjBand3_0 ⟨a, by omega⟩
    · exact adjBand3_1 ⟨a, by omega⟩
    · exact adjBand3_2 ⟨a, by omega⟩
    · exact adjBand3_3 ⟨a, by omega⟩
  · have hu : u ≤ 4 := by omega
    interval_cases u
    · exact adjBand4_0 ⟨a, by omega⟩
    · exact adjBand4_1 ⟨a, by omega⟩
    · exact adjBand4_2 ⟨a, by omega⟩
    · exact adjBand4_3 ⟨a, by omega⟩
    · exact adjBand4_4 ⟨a, by omega⟩
  · have hu : u ≤ 3 := by omega
    interval_cases u
    · exact adjBand5_0 ⟨a, by omega⟩
    · exact adjBand5_1 ⟨a, by omega⟩
    · exact adjBand5_2 ⟨a, by omega⟩
    · exact adjBand5_3 ⟨a, by omega⟩
  · have hu : u ≤ 2 := by omega
    interval_cases u
    · exact adjBand6_0 ⟨a, by omega⟩
    · exact adjBand6_1 ⟨a, by omega⟩
    · exact adjBand6_2 ⟨a, by omega⟩
  · have hu : u ≤ 1 := by omega
    interval_cases u
    · exact adjBand7_0 ⟨a, by omega⟩
    · exact adjBand7_1 ⟨a, by omega⟩
  · have hu : u ≤ 0 := by omega
    interval_cases u
    · exact adjBand8_0 ⟨a, by omega⟩
end PentagonGeneral

-- Fast

namespace PentagonGeneral
open Finset

def cix (n : ℕ) : Cell := ⟨n%15,Nat.mod_lt _ (by decide)⟩
def eix (n : ℕ) : EIx := ⟨n%50,Nat.mod_lt _ (by decide)⟩
@[simp] theorem cix_val (c : Cell) : cix c.val = c := by ext; simp [cix,Nat.mod_eq_of_lt c.isLt]
@[simp] theorem eix_val (c : EIx) : eix c.val = c := by ext; simp [eix,Nat.mod_eq_of_lt c.isLt]

def fastPair (e : EIx) : Cell × Cell :=
  (cix ((0x43210443322110043210dccbbbaaaaeeedddcccbbbaaa98765 >>> (4*e.val)) % 16),
   cix ((0xedcba857968579604321eededcedcb76965859798687559876 >>> (4*e.val)) % 16))

theorem fastPair_eq : fastPair = edgePair := by funext e; exact (by decide +kernel : ∀ j, fastPair j = edgePair j) e

def quickFixed (a b : Cell) := (0x400040004000400040048014001400140094129452845284528652 : Nat).testBit (15*a.val+b.val)
def quickVar (a b : Cell) := (0xfb02eb06ea0ee81e682c902e80aa81a281b200000000000000000000 : Nat).testBit (15*a.val+b.val)

theorem quickFixed_eq : quickFixed = fixedEdge := by funext a b; exact (by decide +kernel : ∀ i j, quickFixed i j=fixedEdge i j) a b
theorem quickVar_eq : quickVar = variableEdge := by funext a b; exact (by decide +kernel : ∀ i j, quickVar i j=variableEdge i j) a b

def fsum {A : Type} [AddCommMonoid A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | k+1 => fsum f k + f k

private theorem fsum_spec {A : Type} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    fsum f k = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp [fsum]
  | succ k ih => rw [Fin.sum_univ_castSucc]; simpa [fsum,ih]

def sumE (f : EIx → ℤ) := fsum (fun k => f (eix k)) 50
def sumC {A : Type} [AddCommMonoid A] (f : Cell → A) := fsum (fun k => f (cix k)) 15
@[simp] theorem sumE_spec (f : EIx → ℤ) : sumE f=∑ e, f e := by simp [sumE,fsum_spec]
@[simp] theorem sumC_spec {A : Type} [AddCommMonoid A] (f : Cell → A) : sumC f=∑ c, f c := by simp [sumC,fsum_spec]

def qSource (rev : Bool) (e : EIx) : Cell := if rev then (fastPair e).2 else (fastPair e).1
def qTarget (rev : Bool) (e : EIx) : Cell := if rev then (fastPair e).1 else (fastPair e).2

def qec (r : ProofRow) (s : Cell → ℕ) (e : EIx) : ℤ := match r with
  | .low => -1
  | .high => 1
  | .cut p | .flex p _ => if maskColor p (fastPair e).1 = maskColor p (fastPair e).2 then -1 else 0
  | .bip k _ => if maskColor k (fastPair e).1 ∧ maskColor k (fastPair e).2 then 0 else -1
  | .triExtra => (if e=20 then (s 8 : ℤ) else 0) +
      (if e=7 then (s 11 : ℤ) else 0) + (if e=9 then (s 10 : ℤ) else 0)
  | .tri i => (if e=tri0 i then (s (excCell i) : ℤ) else 0) +
      (if e=tri1 i then (s (coreCell (i+3)) : ℤ) else 0) +
      (if e=tri2 i then (s (coreCell (i+2)) : ℤ) else 0)
  | .rooted a => -(s a : ℤ)
  | .hall _ _ _ _ => 0
  | .link j _ neg => if e=j then sided neg (-1) else 0

@[simp] theorem qec_eq (r : ProofRow) (s : Cell → ℕ) (e : EIx) : qec r s e=r.ec s e := by
  cases r <;> simp [qec,ProofRow.ec,fastPair_eq]

def qvc (r : ProofRow) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : ℤ := match r with
  | .rooted a => (sumC n * n a : ℕ)
  | .flex p k => if maskColor k c then
      ((2*(sumC (fun d => if maskColor p c = maskColor p d then n d else 0)) - sumC n : ℕ) : ℤ) else 0
  | .hall a b d t => (if c=a ∧ t ≤ n d then (n b : ℤ) else 0) -
      (if c=b ∧ n d ≤ s d - t then (n a : ℤ) else 0)
  | .link e rev neg => if c=qSource rev e then sided neg (n (qTarget rev e) : ℤ) else 0
  | _ => 0

@[simp] theorem qvc_eq (r : ProofRow) (s : Cell → ℕ) (c : Cell) (n : Neighborhood) : qvc r s c n=r.vc s c n := by
  cases r <;> simp [qvc,ProofRow.vc,qSource,qTarget,fastPair_eq,sourceCell,targetCell]
  case link e rev neg => cases rev <;> simp

def qEdge (s : Cell → ℕ) (L : Certificate) (e : EIx) :=
  let z := wsum L fun r => qec r s e
  if 30 ≤ e.val ∨ z < 0 then z*((s (fastPair e).1*s (fastPair e).2 : ℕ) : ℤ) else 0
@[simp] theorem qEdge_eq (s L e) : qEdge s L e=edgeLower s L e := by simp [qEdge,edgeLower,eWeight,edgeCap,fastPair_eq]

def qLocal (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  (List.finRange 15).all fun c => decide (s c = 0) ||
    (possibilities s ((List.finRange 15).filter fun d => quickVar c d && decide (0 < s d))
      (fun d => if quickFixed c d then s d else 0)).all fun n =>
        decide (lo c ≤ wsum L (fun r => qvc r s c n))
@[simp] theorem qLocal_eq (s L lo) : qLocal s L lo=checkLocal s L lo := by
  simp [qLocal,checkLocal,variableAxes,quickVar_eq,quickFixed_eq,vWeight]
  rfl

def qCoarse (s : Cell → ℕ) (L : Certificate) := decide (budget L s < sumE (qEdge s L))
def qStrong (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) :=
  decide (budget L s < sumE (qEdge s L) + sumC (fun c => (s c : ℤ)*lo c)) && qLocal s L lo
@[simp] theorem qCoarse_eq (s L) : qCoarse s L=testCoarse s L := by simp [qCoarse,testCoarse,qEdge_eq]
@[simp] theorem qStrong_eq (s L lo) : qStrong s L lo=testStrong s L lo := by simp [qStrong,testStrong,qEdge_eq]

end PentagonGeneral

-- HardData

namespace PentagonGeneral
private def hardRowB0 : ℕ → ProofRow
  | 0 => .cut 363
  | 1 => .cut 1354
  | 2 => .cut 1622
  | 3 => .tri 0
  | 4 => .triExtra
  | 5 => .cut 1630
  | 6 => .cut 1684
  | 7 => .cut 1866
  | 8 => .tri 1
  | 9 => .cut 1750
  | 10 => .cut 1748
  | 11 => .cut 875
  | 12 => .cut 1118
  | 13 => .cut 1386
  | 14 => .cut 1686
  | 15 => .cut 1566
  | _ => .low
private def hardRowB1 : ℕ → ProofRow
  | 0 => .cut 299
  | 1 => .cut 1290
  | 2 => .cut 1802
  | 3 => .cut 1890
  | 4 => .cut 331
  | 5 => .cut 417
  | 6 => .cut 1662
  | 7 => .cut 693
  | 8 => .cut 1355
  | 9 => .cut 1654
  | 10 => .cut 1716
  | 11 => .cut 1898
  | 12 => .cut 1858
  | 13 => .cut 1150
  | 14 => .cut 1780
  | 15 => .cut 481
  | _ => .low
private def hardRowB2 : ℕ → ProofRow
  | 0 => .cut 1323
  | 1 => .cut 1558
  | 2 => .cut 1322
  | 3 => .cut 1782
  | 4 => .cut 1986
  | 5 => .cut 1590
  | 6 => .cut 1718
  | 7 => .cut 1834
  | 8 => .low
  | 9 => .cut 267
  | 10 => .cut 843
  | 11 => .cut 1387
  | 12 => .cut 1794
  | 13 => .cut 1291
  | 14 => .cut 491
  | 15 => .cut 459
  | _ => .low
private def hardRowB3 : ℕ → ProofRow
  | 0 => .cut 1482
  | 1 => .cut 1826
  | 2 => .cut 181
  | 3 => .cut 1172
  | 4 => .rooted 1
  | 5 => .rooted 11
  | 6 => .hall 10 7 8 5
  | 7 => .hall 10 7 8 6
  | 8 => .hall 8 10 7 1
  | 9 => .hall 8 10 7 2
  | 10 => .flex 265 2176
  | 11 => .flex 1684 2176
  | 12 => .flex 150 1536
  | 13 => .link 2 false true
  | 14 => .link 6 true true
  | 15 => .link 2 true true
  | _ => .low
private def hardRowB4 : ℕ → ProofRow
  | 0 => .link 3 false true
  | 1 => .link 7 true true
  | 2 => .link 9 true true
  | 3 => .link 3 true true
  | 4 => .link 10 true true
  | 5 => .link 6 false true
  | 6 => .link 7 false true
  | 7 => .link 20 false true
  | 8 => .link 9 false true
  | 9 => .bip 2526 2196
  | 10 => .hall 10 8 7 1
  | 11 => .hall 10 8 7 2
  | 12 => .hall 11 9 8 1
  | 13 => .hall 11 9 8 2
  | 14 => .flex 395 2176
  | 15 => .flex 1942 256
  | _ => .low
private def hardRowB5 : ℕ → ProofRow
  | 0 => .link 6 true false
  | 1 => .link 10 false true
  | 2 => .hall 8 7 10 1
  | 3 => .hall 8 9 11 2
  | 4 => .hall 9 8 11 1
  | 5 => .hall 9 8 11 3
  | 6 => .hall 10 7 8 4
  | 7 => .hall 10 8 11 1
  | 8 => .hall 10 8 11 2
  | 9 => .hall 9 11 8 1
  | 10 => .hall 9 11 8 2
  | 11 => .hall 9 11 8 3
  | 12 => .hall 11 10 8 4
  | 13 => .hall 11 10 8 5
  | 14 => .flex 267 2176
  | 15 => .flex 393 2176
  | _ => .low
private def hardRowB6 : ℕ → ProofRow
  | 0 => .flex 1940 256
  | 1 => .flex 266 1536
  | 2 => .flex 1546 256
  | 3 => .link 7 false false
  | 4 => .link 20 true true
  | 5 => .hall 7 8 10 3
  | 6 => .hall 8 7 10 2
  | 7 => .hall 8 7 10 3
  | 8 => .hall 10 11 8 3
  | 9 => .hall 11 10 8 3
  | 10 => .hall 11 10 8 6
  | 11 => .flex 1291 1536
  | 12 => .flex 1931 640
  | 13 => .rooted 10
  | 14 => .hall 8 9 11 1
  | 15 => .hall 8 10 11 2
  | _ => .low
private def hardRowB7 : ℕ → ProofRow
  | 0 => .hall 8 11 10 2
  | 1 => .hall 8 11 10 3
  | 2 => .flex 1803 1536
  | 3 => .flex 1686 2176
  | 4 => .link 6 false false
  | 5 => .rooted 8
  | 6 => .hall 10 7 8 3
  | 7 => .hall 7 10 8 1
  | 8 => .hall 7 10 8 2
  | 9 => .hall 8 11 9 3
  | 10 => .hall 8 11 9 4
  | 11 => .hall 8 11 9 5
  | 12 => .hall 8 11 10 1
  | 13 => .hall 11 9 8 5
  | 14 => .flex 1558 256
  | 15 => .flex 1556 2176
  | _ => .low
private def hardRowB8 : ℕ → ProofRow
  | 0 => .flex 1290 640
  | 1 => .link 10 false false
  | 2 => .hall 7 8 10 1
  | 3 => .hall 7 8 10 2
  | 4 => .hall 8 9 11 3
  | 5 => .hall 8 10 11 1
  | 6 => .hall 8 10 11 3
  | 7 => .hall 10 11 8 4
  | 8 => .flex 1802 256
  | 9 => .flex 1814 256
  | 10 => .link 10 true false
  | 11 => .link 20 false false
  | 12 => .hall 9 8 11 2
  | 13 => .hall 7 10 8 4
  | 14 => .hall 11 8 9 1
  | 15 => .hall 11 9 8 7
  | _ => .low
private def hardRowB9 : ℕ → ProofRow
  | 0 => .hall 10 11 8 1
  | 1 => .flex 1750 2176
  | 2 => .flex 1620 2176
  | 3 => .flex 329 2176
  | 4 => .flex 266 1600
  | 5 => .flex 842 1600
  | 6 => .flex 1354 640
  | 7 => .link 1 false true
  | 8 => .link 8 true true
  | 9 => .link 8 false false
  | 10 => .hall 8 10 7 3
  | 11 => .hall 11 8 9 3
  | 12 => .hall 11 9 8 3
  | 13 => .hall 11 9 8 4
  | 14 => .flex 1622 320
  | 15 => .flex 331 2176
  | _ => .low
private def hardRowB10 : ℕ → ProofRow
  | 0 => .flex 1354 1600
  | 1 => .flex 1355 1600
  | 2 => .hall 10 8 7 3
  | 3 => .hall 11 8 10 1
  | 4 => .hall 11 8 10 2
  | 5 => .hall 8 11 9 1
  | 6 => .flex 1878 320
  | 7 => .flex 1866 640
  | 8 => .flex 330 1600
  | 9 => .link 9 true false
  | 10 => .rooted 0
  | 11 => .hall 8 11 9 2
  | 12 => .flex 267 1600
  | 13 => .flex 1802 1600
  | 14 => .link 1 true true
  | 15 => .hall 10 7 8 2
  | _ => .low
private def hardRowB11 : ℕ → ProofRow
  | 0 => .hall 7 10 8 3
  | 1 => .hall 11 8 10 3
  | 2 => .hall 11 10 8 1
  | 3 => .hall 11 10 8 2
  | 4 => .flex 1750 640
  | 5 => .flex 1291 1600
  | 6 => .link 2 true false
  | 7 => .link 8 false true
  | 8 => .hall 7 10 8 6
  | 9 => .hall 8 10 7 4
  | 10 => .flex 299 1600
  | 11 => .flex 1684 2208
  | 12 => .flex 491 2208
  | 13 => .flex 1546 320
  | 14 => .flex 1610 288
  | 15 => .flex 1878 288
  | _ => .low
private def hardRowB12 : ℕ → ProofRow
  | 0 => .bip 990 660
  | 1 => .rooted 2
  | 2 => .flex 129 256
  | 3 => .flex 257 128
  | 4 => .flex 265 128
  | 5 => .flex 149 256
  | 6 => .rooted 7
  | 7 => .hall 7 8 10 4
  | 8 => .hall 10 7 8 8
  | 9 => .flex 133 256
  | 10 => .flex 395 128
  | 11 => .rooted 3
  | 12 => .flex 267 128
  | 13 => .hall 8 10 7 6
  | 14 => .flex 1802 640
  | 15 => .flex 1290 256
  | _ => .low
private def hardRowB13 : ℕ → ProofRow
  | 0 => .bip 1853 1556
  | 1 => .flex 267 1536
  | 2 => .flex 1290 1536
  | 3 => .flex 1034 256
  | 4 => .flex 1054 256
  | 5 => .flex 1306 256
  | 6 => .flex 257 2176
  | 7 => .flex 1310 256
  | 8 => .flex 1182 2176
  | 9 => .hall 10 8 7 8
  | 10 => .flex 1046 2176
  | 11 => .bip 957 660
  | 12 => .hall 10 8 7 4
  | 13 => .flex 1686 640
  | 14 => .flex 779 1536
  | 15 => .flex 1291 256
  | _ => .low
private def hardRowB14 : ℕ → ProofRow
  | 0 => .hall 8 11 10 4
  | 1 => .hall 10 11 8 5
  | 2 => .rooted 9
  | 3 => .hall 7 10 8 8
  | 4 => .flex 533 2176
  | 5 => .hall 10 7 8 1
  | 6 => .hall 8 10 7 5
  | 7 => .flex 778 1536
  | 8 => .flex 1558 640
  | 9 => .hall 10 7 8 7
  | 10 => .hall 10 11 8 2
  | 11 => .link 7 true false
  | 12 => .flex 1050 256
  | 13 => .hall 8 10 7 7
  | 14 => .flex 661 2176
  | 15 => .hall 10 8 7 7
  | _ => .low
private def hardRowB15 : ℕ → ProofRow
  | 0 => .hall 11 9 8 6
  | 1 => .flex 459 2176
  | 2 => .link 3 true false
  | 3 => .link 9 false false
  | 4 => .hall 7 10 8 5
  | 5 => .hall 7 10 8 7
  | 6 => .hall 11 8 9 2
  | 7 => .flex 843 1600
  | 8 => .hall 8 7 10 4
  | 9 => .flex 1866 1600
  | 10 => .flex 1034 320
  | 11 => .flex 1622 640
  | 12 => .flex 1482 640
  | 13 => .flex 1558 2208
  | 14 => .flex 1716 2208
  | 15 => .flex 1418 640
  | _ => .low
private def hardRowB16 : ℕ → ProofRow
  | 0 => .flex 1066 288
  | 1 => .link 4 true true
  | 2 => .link 5 true true
  | 3 => .link 4 false true
  | 4 => .link 5 false true
  | 5 => .flex 1322 1536
  | 6 => .flex 298 1536
  | 7 => .flex 297 2208
  | 8 => .flex 1686 2208
  | 9 => .flex 299 2208
  | 10 => .link 5 false false
  | 11 => .flex 1726 2208
  | 12 => .hall 10 8 7 5
  | 13 => .flex 1546 288
  | 14 => .flex 1588 2208
  | 15 => .flex 427 2208
  | _ => .low
private def hardRowB17 : ℕ → ProofRow
  | 0 => .flex 148 1536
  | 1 => .flex 1802 1536
  | 2 => .flex 1322 288
  | 3 => .flex 265 2208
  | 4 => .flex 1174 640
  | 5 => .hall 10 11 8 6
  | 6 => .flex 1598 2208
  | 7 => .flex 1566 640
  | 8 => .link 4 false false
  | 9 => .flex 1322 1600
  | 10 => .flex 1622 2208
  | 11 => .flex 1620 2208
  | 12 => .link 0 false true
  | 13 => .link 0 true false
  | 14 => .flex 1450 2208
  | 15 => .flex 1554 256
  | _ => .low
private def hardRowB18 : ℕ → ProofRow
  | 0 => .hall 10 7 8 9
  | 1 => .hall 9 11 8 7
  | 2 => .hall 9 11 8 8
  | 3 => .hall 9 11 8 9
  | 4 => .flex 662 1536
  | 5 => .flex 1046 640
  | 6 => .hall 10 8 11 3
  | 7 => .hall 11 8 9 4
  | 8 => .hall 11 9 8 9
  | 9 => .hall 11 10 8 7
  | 10 => .hall 11 10 8 8
  | 11 => .hall 11 10 8 9
  | 12 => .flex 1930 640
  | 13 => .hall 10 11 8 7
  | 14 => .flex 1558 2176
  | 15 => .flex 1562 256
  | _ => .low
private def hardRowB19 : ℕ → ProofRow
  | 0 => .flex 778 1600
  | 1 => .flex 1618 320
  | 2 => .flex 1610 320
  | 3 => .hall 9 11 8 5
  | 4 => .flex 457 2176
  | 5 => .link 2 false false
  | 6 => .flex 1110 640
  | 7 => .flex 331 1600
  | 8 => .flex 1882 320
  | 9 => .hall 9 11 8 4
  | 10 => .flex 1622 2176
  | 11 => .flex 1866 320
  | 12 => .flex 1098 320
  | 13 => .flex 1886 320
  | 14 => .flex 1558 320
  | 15 => .flex 1626 320
  | _ => .low
private def hardRowB20 : ℕ → ProofRow
  | 0 => .hall 11 8 10 4
  | 1 => .hall 9 11 8 6
  | 2 => .rooted 4
  | 3 => .flex 1814 288
  | 4 => .flex 810 1536
  | 5 => .flex 1802 288
  | 6 => .flex 1556 2208
  | 7 => .flex 1562 288
  | 8 => .link 20 true false
  | 9 => .flex 1718 2208
  | 10 => .flex 1558 288
  | 11 => .flex 811 1536
  | 12 => .flex 1818 288
  | 13 => .flex 1290 288
  | 14 => .flex 425 2208
  | 15 => .flex 1323 1536
  | _ => .low
private def hardRowB21 : ℕ → ProofRow
  | 0 => .flex 1578 288
  | 1 => .link 3 false false
  | 2 => .link 0 true true
  | 3 => .flex 1874 288
  | 4 => .flex 459 2208
  | 5 => .flex 363 2208
  | 6 => .flex 1750 2208
  | 7 => .flex 1626 288
  | 8 => .flex 875 1600
  | 9 => .flex 1898 1600
  | 10 => .flex 489 2208
  | 11 => .flex 1810 288
  | 12 => .flex 1538 256
  | 13 => .hall 8 9 11 4
  | 14 => .flex 1794 256
  | 15 => .flex 1810 256
  | _ => .low
private def hardRowB22 : ℕ → ProofRow
  | 0 => .hall 10 11 8 8
  | 1 => .hall 8 10 11 4
  | 2 => .hall 9 8 11 4
  | 3 => .hall 10 8 11 4
  | 4 => .flex 1602 320
  | 5 => .flex 1874 320
  | 6 => .link 1 true false
  | 7 => .flex 1794 320
  | 8 => .flex 1238 640
  | 9 => .flex 1562 320
  | 10 => .flex 1822 320
  | 11 => .flex 1748 2176
  | 12 => .flex 1867 1600
  | 13 => .flex 874 1600
  | 14 => .flex 810 1600
  | 15 => .flex 1290 1600
  | _ => .low
private def hardRowB23 : ℕ → ProofRow
  | 0 => .flex 1618 288
  | 1 => .link 0 false false
  | 2 => .flex 389 256
  | 3 => .flex 393 128
  | 4 => .flex 266 1024
  | 5 => .flex 405 256
  | 6 => .flex 265 640
  | 7 => .flex 385 640
  | 8 => .flex 661 1536
  | 9 => .flex 395 640
  | 10 => .flex 660 1536
  | 11 => .flex 267 1024
  | 12 => .hall 8 7 10 5
  | 13 => .flex 917 256
  | 14 => .flex 897 640
  | 15 => .hall 7 8 10 5
  | _ => .low
private def hardRowB24 : ℕ → ProofRow
  | 0 => .flex 267 256
  | 1 => .flex 148 1024
  | 2 => .flex 385 128
  | 3 => .flex 385 256
  | 4 => .flex 149 1024
  | 5 => .hall 10 8 7 6
  | 6 => .flex 393 640
  | 7 => .flex 75 320
  | 8 => .flex 843 640
  | 9 => .flex 148 1600
  | 10 => .flex 133 320
  | 11 => .flex 405 320
  | 12 => .flex 149 1088
  | 13 => .flex 331 1088
  | 14 => .flex 389 320
  | 15 => .flex 661 320
  | _ => .low
private def hardRowB25 : ℕ → ProofRow
  | 0 => .flex 267 640
  | 1 => .flex 457 640
  | 2 => .flex 148 1088
  | 3 => .flex 459 128
  | 4 => .flex 469 320
  | 5 => .flex 149 320
  | 6 => .flex 129 320
  | 7 => .flex 330 1088
  | 8 => .flex 213 320
  | 9 => .flex 149 128
  | 10 => .flex 193 320
  | 11 => .flex 297 160
  | 12 => .flex 289 160
  | 13 => .flex 693 1536
  | 14 => .flex 692 1536
  | 15 => .flex 417 160
  | _ => .low
private def hardRowB26 : ℕ → ProofRow
  | 0 => .flex 427 160
  | 1 => .flex 299 160
  | 2 => .flex 949 288
  | 3 => .flex 165 288
  | 4 => .flex 809 640
  | 5 => .flex 425 160
  | 6 => .flex 421 288
  | 7 => .flex 417 288
  | 8 => .flex 437 288
  | 9 => .flex 181 288
  | 10 => .flex 459 160
  | 11 => .flex 299 320
  | 12 => .flex 212 1088
  | 13 => .flex 362 1088
  | 14 => .flex 267 160
  | 15 => .flex 181 1024
  | _ => .low
private def hardRowB27 : ℕ → ProofRow
  | 0 => .flex 149 288
  | 1 => .flex 161 288
  | 2 => .flex 1694 2176
  | 3 => .flex 1290 1024
  | 4 => .flex 1291 1024
  | 5 => .flex 1174 2176
  | 6 => .hall 11 8 10 5
  | 7 => .hall 8 11 10 5
  | 8 => .flex 1818 256
  | 9 => .flex 1566 256
  | 10 => .flex 1172 1536
  | 11 => .flex 385 2176
  | 12 => .flex 1172 2176
  | 13 => .flex 1822 256
  | 14 => .flex 1054 2176
  | 15 => .flex 1630 640
  | _ => .low
private def hardRowB28 : ℕ → ProofRow
  | 0 => .flex 779 1600
  | 1 => .flex 1355 1088
  | 2 => .flex 1238 2176
  | 3 => .flex 1370 320
  | 4 => .flex 1354 1088
  | 5 => .flex 1590 2208
  | 6 => .flex 1834 1536
  | 7 => .flex 289 2208
  | 8 => .flex 1323 1024
  | 9 => .flex 1034 288
  | 10 => .flex 1556 640
  | 11 => .flex 1306 288
  | 12 => .flex 1050 288
  | 13 => .flex 1854 288
  | 14 => .flex 299 1024
  | 15 => .flex 1882 288
  | _ => .low
private def hardRowB29 : ℕ → ProofRow
  | 0 => .flex 1110 2208
  | 1 => .flex 1114 288
  | 2 => .flex 1387 1088
  | 3 => .flex 1146 288
  | 4 => .flex 1338 288
  | 5 => .link 4 true false
  | 6 => .flex 1322 1024
  | 7 => .flex 1046 2208
  | 8 => .flex 1044 2176
  | 9 => .flex 1694 640
  | 10 => .flex 1114 320
  | 11 => .flex 1354 320
  | 12 => .flex 1110 2176
  | 13 => .flex 1374 320
  | 14 => .flex 299 1536
  | 15 => .flex 1658 288
  | _ => .low
private def hardRowB30 : ℕ → ProofRow
  | 0 => .flex 1652 2208
  | 1 => .flex 1782 2208
  | 2 => .flex 1630 288
  | 3 => .flex 362 1600
  | 4 => .flex 298 1600
  | 5 => .flex 1386 1088
  | 6 => .flex 1238 2208
  | 7 => .flex 1142 2208
  | 8 => .flex 1886 288
  | 9 => .flex 1050 320
  | 10 => .flex 1174 2208
  | 11 => .flex 393 2208
  | 12 => .flex 11 256
  | 13 => .flex 1802 320
  | 14 => .flex 1236 2176
  | 15 => .flex 1818 320
  | _ => .low
private def hardRowB31 : ℕ → ProofRow
  | 0 => .flex 1291 1088
  | 1 => .flex 1630 320
  | 2 => .flex 1118 320
  | 3 => .flex 1172 2208
  | 4 => .flex 1822 288
  | 5 => .flex 329 2208
  | 6 => .flex 331 2208
  | 7 => .flex 1899 1600
  | 8 => .flex 1323 1600
  | 9 => .flex 363 1088
  | 10 => .flex 1118 288
  | 11 => .flex 1866 288
  | 12 => .flex 363 1600
  | 13 => .flex 1370 288
  | 14 => .flex 457 2208
  | 15 => .flex 267 2208
  | _ => .low
private def hardRowB32 : ℕ → ProofRow
  | 0 => .flex 257 640
  | 1 => .hall 8 7 10 6
  | 2 => .flex 905 640
  | 3 => .flex 661 256
  | 4 => .flex 645 256
  | 5 => .hall 8 10 7 8
  | 6 => .flex 331 128
  | 7 => .hall 7 8 10 6
  | 8 => .flex 197 320
  | 9 => .flex 385 320
  | 10 => .flex 645 320
  | 11 => .flex 213 1088
  | 12 => .flex 181 1536
  | 13 => .flex 565 160
  | 14 => .flex 393 160
  | 15 => .flex 363 160
  | _ => .low
private def hardRowB33 : ℕ → ProofRow
  | 0 => .flex 75 288
  | 1 => .hall 11 8 10 6
  | 2 => .hall 8 11 10 6
  | 3 => .flex 1108 2176
  | 4 => .flex 1566 320
  | 5 => .flex 1246 2176
  | 6 => .flex 1566 288
  | 7 => .flex 298 1024
  | 8 => .flex 1835 1536
  | 9 => .flex 1594 288
  | 10 => .flex 1310 288
  | 11 => .flex 1054 288
  | 12 => .flex 1790 2208
  | 13 => .flex 1387 1600
  | 14 => .flex 1834 1600
  | 15 => .flex 1803 1600
  | _ => .low
private def hardRowB34 : ℕ → ProofRow
  | 0 => .flex 267 1088
  | 1 => .flex 298 1088
  | 2 => .flex 1108 2208
  | 3 => .flex 1098 288
  | 4 => .flex 1354 288
  | 5 => .flex 1054 640
  | 6 => .flex 1758 2176
  | 7 => .flex 395 2208
  | 8 => .flex 1044 2208
  | 9 => .flex 1268 2208
  | 10 => .hall 7 8 10 7
  | 11 => .hall 8 7 10 7
  | 12 => .flex 907 640
  | 13 => .flex 769 640
  | 14 => .flex 457 128
  | 15 => .flex 693 288
  | _ => .low
private def hardRowB35 : ℕ → ProofRow
  | 0 => .flex 180 1024
  | 1 => .flex 481 320
  | 2 => .bip 3311 1098
  | 3 => .hall 8 11 10 7
  | 4 => .flex 1758 640
  | 5 => .flex 1118 2176
  | 6 => .flex 417 2208
  | 7 => .flex 1086 288
  | 8 => .hall 7 8 10 8
  | 9 => .flex 901 256
  | 10 => .hall 8 7 10 8
  | 11 => .flex 329 128
  | 12 => .flex 395 160
  | _ => .low
def hardRow (i : ℕ) : ProofRow := (if i < 288 then (if i < 144 then (if i < 64 then (if i < 32 then (if i < 16 then hardRowB0 (i%16) else hardRowB1 (i%16)) else (if i < 48 then hardRowB2 (i%16) else hardRowB3 (i%16))) else (if i < 96 then (if i < 80 then hardRowB4 (i%16) else hardRowB5 (i%16)) else (if i < 112 then hardRowB6 (i%16) else (if i < 128 then hardRowB7 (i%16) else hardRowB8 (i%16))))) else (if i < 208 then (if i < 176 then (if i < 160 then hardRowB9 (i%16) else hardRowB10 (i%16)) else (if i < 192 then hardRowB11 (i%16) else hardRowB12 (i%16))) else (if i < 240 then (if i < 224 then hardRowB13 (i%16) else hardRowB14 (i%16)) else (if i < 256 then hardRowB15 (i%16) else (if i < 272 then hardRowB16 (i%16) else hardRowB17 (i%16)))))) else (if i < 432 then (if i < 352 then (if i < 320 then (if i < 304 then hardRowB18 (i%16) else hardRowB19 (i%16)) else (if i < 336 then hardRowB20 (i%16) else hardRowB21 (i%16))) else (if i < 384 then (if i < 368 then hardRowB22 (i%16) else hardRowB23 (i%16)) else (if i < 400 then hardRowB24 (i%16) else (if i < 416 then hardRowB25 (i%16) else hardRowB26 (i%16))))) else (if i < 496 then (if i < 464 then (if i < 448 then hardRowB27 (i%16) else hardRowB28 (i%16)) else (if i < 480 then hardRowB29 (i%16) else hardRowB30 (i%16))) else (if i < 528 then (if i < 512 then hardRowB31 (i%16) else hardRowB32 (i%16)) else (if i < 544 then hardRowB33 (i%16) else (if i < 560 then hardRowB34 (i%16) else hardRowB35 (i%16)))))))
private def hardBlobB0 : ℕ → ℕ
  | 0 => 0x2c04000b00c00e0020038004010c00
  | 1 => 0x6804001a00c01a40500b8004027800
  | 2 => 0x4010002008000500c0040070007018006c050012004003800
  | 3 => 0x3010001008000300c001c070002024004c020005004005400
  | 4 => 0x12b0100a4408027300c1ec8070521028272c02059900412a800
  | 5 => 0x404000100c001c050007004001000
  | 6 => 0x6804001a00c01a405009e00402e000
  | 7 => 0x2c04000b00c010c05003800400e000
  | 8 => 0x4010001808000600c00440700090240078020007004005400
  | 9 => 0x3404000d00c010805005c004010800
  | 10 => 0xc04000300c005002000d004006000
  | 11 => 0x404000100c001407000503000200b
  | 12 => 0x9010002808000b00c007407001102400e002000800400f400
  | 13 => 0x1020000403000201c001006000400800100d
  | 14 => 0x404000100c0020070004030001c0b
  | 15 => 0x404000100c0024070005014001400
  | _ => 0
private def hardBlobB1 : ℕ → ℕ
  | 0 => 0x404000100c0010020005004002400
  | 1 => 0xc04000300c006005000d004005000
  | 2 => 0x1010000808000200c00100700040180018020006004001c00
  | 3 => 0x2010001008000400c00300700070380050020007004002400
  | 4 => 0x3404000d00c013c010042030013c0b
  | 5 => 0xc040003020000c03001901c0004060010014003000
  | 6 => 0xc04000300c00280f0018004006000
  | 7 => 0x1be01008b008022300c1a0c0702c302422340202fe00430cc00
  | 8 => 0x17010008408001b00c0190070011024021402003200401d400
  | 9 => 0x3404000d00c010807004f014013c00
  | 10 => 0x1404000500c008007002001400680b
  | 11 => 0xc04000300c003405001b044004410
  | 12 => 0x404000100c0014050005004002410
  | 13 => 0x404000100c001c070004030002000
  | 14 => 0xc04000300c004401000d030006c0b
  | 15 => 0x404000100c0018020004034002400
  | _ => 0
private def hardBlobB2 : ℕ → ℕ
  | 0 => 0x4010002008000500c0020070003018008c050010004005400
  | 1 => 0x2c04000b00c00b0050043004010c00
  | 2 => 0x5010004008000b00c008407001801800b40f002d044005000
  | 3 => 0x24040009020002803004f01c001406002901400b800
  | 4 => 0x302000100300060480044060016008003001
  | 5 => 0x2c04000b020005807004e024013800
  | 6 => 0x4040001020000c130008024002000
  | 7 => 0x404000100c0014050005004002014
  | 8 => 0xb00c010c05004300400e000
  | 9 => 0x3010002408000500c00241200070180078050018004003400
  | 10 => 0x2010001808000300c003012000a028003805000c044001815
  | 11 => 0xc04000300c0060050014004003400
  | 12 => 0x4010001808000600c00640700090240064020009004004000
  | 13 => 0x404000100c0014160009034001414
  | 14 => 0xc04000300c0034010011030006c0b
  | 15 => 0x4010001808000600c003407000a028007402000d004005000
  | _ => 0
private def hardBlobB3 : ℕ → ℕ
  | 0 => 0xb00c010c06003805c010c15
  | 1 => 0x2c04000b00c010c02002c004010c00
  | 2 => 0x404000100c000c050007004001400
  | 3 => 0xfe01009b808028300c1d281b061306828301905be0600fe814
  | 4 => 0x4010001408000700c00501c000b024006c020004004005800
  | 5 => 0x404000100c0014010005074002400
  | 6 => 0x24010012408003400c03700700410180414050095034024014
  | 7 => 0x2010001808000300c00181b00050780048160011004001c14
  | 8 => 0x8010003008000b00c00641200110380108020018004009810
  | 9 => 0x100c00200a0004004001c1f
  | 10 => 0x404000100c001c050004004001c14
  | 11 => 0x1a00c02100100d307c021000
  | 12 => 0x2c04000b00c008421004e080010c10
  | 13 => 0x7010003808000b00c006c12001b018008402002a08800a000
  | 14 => 0x13010006808002100c01381c005708c019002002c06001c000
  | 15 => 0x404000100c0010160006004002000
  | _ => 0
private def hardBlobB4 : ℕ → ℕ
  | 0 => 0x404000100c0010160008034001814
  | 1 => 0x7010003808000c00c007007001701800bc020022004009000
  | 2 => 0x3010000c08000400c00241300090240044020003004004014
  | 3 => 0x7010003c08000b00c00b807000f01800b0050020004007400
  | 4 => 0x4040001020001024000708c002000
  | 5 => 0x7010002c08000e00c00ac13001b08c00e002000e004007400
  | 6 => 0xb00c010c170038054010c00
  | 7 => 0x2c04000b00c00e005004300400e000
  | 8 => 0x7010005008000900c005012000802800dc0f0034044007400
  | 9 => 0x404000100c002407000603c001010
  | 10 => 0x100c0010060007014001411
  | 11 => 0x101000101a0002060002400
  | 12 => 0x408000100c0008070003018000c020003060000800
  | 13 => 0x6010003c08000b00c007807001c01800880f0030044007000
  | 14 => 0x2c04000b00c0084190038004016400
  | 15 => 0x1404000500c0040190025034009414
  | _ => 0
private def hardBlobB5 : ℕ → ℕ
  | 0 => 0x2c04000b020008407004e024010c00
  | 1 => 0x167010098008029700c1c7c0705ef0241f140204db0341c1000
  | 2 => 0x404000100c0010050007004001c10
  | 3 => 0x7010003c08000b00c007807001101800ac050027004009400
  | 4 => 0x4040001020000c1b0007038002414
  | 5 => 0x7010002c08000d00c008013001e02400d4190011034009400
  | 6 => 0xf010009008001d00c01b01b003601801cc19005203400f400
  | 7 => 0x9010003408000c00c009c07000f02400bc02001600400b000
  | 8 => 0x2020002003000604800a40e0021084002801
  | 9 => 0x9010003408000b00c009c07000802400ac05001500400e000
  | 10 => 0x408000100c00101b00020380010020002034000414
  | 11 => 0x10010009808001b00c0098120039018021c020070004013800
  | 12 => 0x3404000d00c0108050042004017000
  | 13 => 0x199010074408023400c15d01c043e0982c1425018b0882cbc14
  | 14 => 0x6020003c03001304c00f006004a084006801
  | 15 => 0x1010000c08000200c000c28000609c001006000800800180d
  | _ => 0
private def hardBlobB6 : ℕ → ℕ
  | 0 => 0x3702000180300a504800600a001e03c037001
  | 1 => 0x8010003808000b00c00ac07000d02400dc020019004007c00
  | 2 => 0x64040019020006c03008001c0034090087008025000
  | 3 => 0x404000100c0018160009034001029
  | 4 => 0x4010001408000500c0028070008068007c020008044007010
  | 5 => 0x7010003008000b00c005c1b0015068010c190018088008c10
  | 6 => 0x7010003808000b00c0070120011018010802001d004006c10
  | 7 => 0x404000100c00201b000707400102a
  | 8 => 0x4010001c08000500c001c120006028008c020011044004c10
  | 9 => 0x404000100c001c05000804400100b
  | 10 => 0x404000100c0010070007014001c00
  | 11 => 0x1a00c034c050084004021014
  | 12 => 0x1404000500c004016002a088008029
  | 13 => 0x4040001020000c1c0009038001810
  | 14 => 0xe010006c08002300c01482c006609801a01900410ac011c00
  | 15 => 0x1010001408000500c0018280009048003806000900800382d
  | _ => 0
private def hardBlobB7 : ℕ → ℕ
  | 0 => 0x10010008808001d00c01981b0040018015805005a004014000
  | 1 => 0xc04000300c002816001b004005014
  | 2 => 0x404000100c000c020006034001814
  | 3 => 0x2c04000b02000841c005902400e000
  | 4 => 0x4010001408000600c004007000c0240048020008004007800
  | 5 => 0x100c00201e0004014001c0d
  | 6 => 0x100c00100f0008034001c14
  | 7 => 0x404000100c0010160006004002429
  | 8 => 0x404000100c0010050008044001800
  | 9 => 0x404000100c00100f0009034001800
  | 10 => 0x404000100c0010190005034001814
  | 11 => 0xc04000300c0034050016004005814
  | 12 => 0x10100004030004028001811000407c001010
  | 13 => 0x3010001808000600c002c130011078006021000e0ac005010
  | 14 => 0x2010001008000400c002027000b018004021000b060002400
  | 15 => 0x3010001c08000600c003407000f0680060190011034004000
  | _ => 0
private def hardBlobB8 : ℕ → ℕ
  | 0 => 0x1404000500c005416002a004006800
  | 1 => 0x7010003008000c00c005c12001c02800c021001b00400ac10
  | 2 => 0x2701000e808003700c01cc12006e0380370020080044044c00
  | 3 => 0x1360100a3808025900c14701205ad01825900206b50b4184010
  | 4 => 0x1010000808000200c00140700050280020020007080000c00
  | 5 => 0x4010001808000600c003007000b024005c02000d004006000
  | 6 => 0xd010009408001b00c01bc27003702801b40f005e08800d814
  | 7 => 0x15010007008001e00c015007003202401dc020028034020014
  | 8 => 0x14010009808001800c01c412001502801800f005a004018c10
  | 9 => 0xc0400030200028070014024006c00
  | 10 => 0x9010003008000a00c009012000802400a002001500400fc10
  | 11 => 0x89301033d80809df00c9b881207c70389dec051a52044cdc800
  | 12 => 0x1020002403000404c00b4090024084001420
  | 13 => 0x2020002403000907000900e0024064002420
  | 14 => 0x404000102000101c000908c00182e
  | 15 => 0x40400010200010130008008001c2f
  | _ => 0
private def hardBlobB9 : ℕ → ℕ
  | 0 => 0xb01000b023002c0c0019000
  | 1 => 0x14010006008002200c01841c00430240220190013004019814
  | 2 => 0x9020000803002406c00241a0009058009001
  | 3 => 0x9020000403002401c001406000401400b40d
  | 4 => 0x83804020e00c20e4190c56034399000
  | 5 => 0xc040003020003424001a008004c00
  | 6 => 0xc0400030200034240016024005800
  | 7 => 0x4010001808000700c005c1c000b024006c020007004004000
  | 8 => 0x5010001408000600c00580700060240060020004004007400
  | 9 => 0x9010003008000c00c00bc07000d02400bc02000d00400b800
  | 10 => 0x3010001008000300c003c0700020240038020004004004800
  | 11 => 0x1a00c02100a00d3044021015
  | 12 => 0x3404000d00c0108250042044017014
  | 13 => 0x1404000500c0068160020004008014
  | 14 => 0x9010005008000d00c005012001402801080f003704400b810
  | 15 => 0xc010009008001c00c0120120040078023802005f03400c829
  | _ => 0
private def hardBlobB10 : ℕ → ℕ
  | 0 => 0xf01000ac08001800c015807002607801e40f007103400ec00
  | 1 => 0x6010003c08000b00c007c07001406800e0160025034006000
  | 2 => 0x12d0100bf008022c00c17e00703fb0182b680f073c00412d000
  | 3 => 0x3010002008000500c00441200070180068050014044003410
  | 4 => 0x15010007c08001b00c00fc120022038021c02003d004020000
  | 5 => 0x9010003008000a00c006407000702400c802001700400fc00
  | 6 => 0x4020003c03000b0c4012c0e004b094004c0d
  | 7 => 0x9010002808000a00c00741b000c08c00d0020008034011c14
  | 8 => 0x2701000d808003d00c028c1b006c08c04c019004c034030c00
  | 9 => 0xc0400030200028070016024006800
  | 10 => 0x8010002c08000c00c008407001603800f402000f004009c10
  | 11 => 0x1010000808000200c001c1200030280024210005044000c00
  | 12 => 0x1bc01008d808022300c1a841202690382abc0202d904429a410
  | 13 => 0x3404000d00c013c160042034013c14
  | 14 => 0x3404000d00c013c05004f034010814
  | 15 => 0x1b30100b380801ef00c0b380701670182e640f06a104428c810
  | _ => 0
private def hardBlobB11 : ℕ → ℕ
  | 0 => 0x1020000803000309c002006000c008001422
  | 1 => 0x8010003008000b00c00640700110180108190018034009800
  | 2 => 0x7010003808000b00c00701b0011018010802001d004006c14
  | 3 => 0x23010013808003300c027007003e06804c81600aa004023800
  | 4 => 0x1301000ac08001800c0154070011068023405005e004013414
  | 5 => 0x3010000c08000300c001c1200040240050210005044004c00
  | 6 => 0x3010000c08000300c001c0700020380048020005044005c10
  | 7 => 0x26010015408002f00c02ac12002201804680500bc044026800
  | 8 => 0x8010003408000b00c006807000c028010402001700400a800
  | 9 => 0x4010001c08000500c003c070006018008002000e004004000
  | 10 => 0x100c00141a0007064001001
  | 11 => 0x300c00600c0018000003432
  | 12 => 0x404000100c001c250004004001c00
  | 13 => 0x3404000d00c0170160042034010814
  | 14 => 0x16010007808001800c007812000f018029821003e004025c00
  | 15 => 0x404000100c001012000703c002000
  | _ => 0
private def hardBlobB12 : ℕ → ℕ
  | 0 => 0x1a00c02103300d3030021017
  | 1 => 0x444800c511c013c46004e114031444005210c02f042002810400984000330fc00443e00080f400f03c00560ec01343a00110e4004438000d0dc00103600110d4002034
  | 2 => 0x1051000212000fc47001611800b845003b110003c430011108006c41002210000a83f0027140009c3d001b13c009c4e00040ec00083a000113400104c000512c00144a00050d4001c49
  | 3 => 0x40640009144007047000518c00484500231100010430016108001041000710000483f00010f800243d0007188003861000818000545f000c0ec00185e000117400045c000416c00105a0003164000458000215c000c560002154000454000314c00085200010d4001003
  | 4 => 0x20640008144005048000511c0074460005114002844000310c002c42000310400084000020fc00243e00030f400086c001b1ac00086100080e8006c3b00031a800385c00031a4002868000119c0004660001194000435
  | 5 => 0x4c190003c510017120003047006e11800e47400141100288430056108013041001710000483f009f0f800743d0029184007473008b1c800843b000e1c400087000061bc00285700051b800146500080d400206d
  | 6 => 0x1190004c8100691200050470014114017044000410c004842001010400044000090fc003450002c0f400d480001018400847f00260ec00b87e000317400085c00011a000545b0015168004c7d00041c400107000051f000087b00021e800047900011e000047700011d8000454000414c000c670003198000c5200011d4002803
  | 7 => 0x1464000f12000148b001011800088a001510c003042000b104001c400004140006c3d0005224000888000518800587f00151c8003c5c000521c00087100021c000088600012140004580002210000c5300031b8000c52000320c000882
  | 8 => 0x6464000214400e448000326400f4470037114013444001010c00c8420008104003c40000c0fc00603d003d260009497000b2580048950019250002493001924800585f004624400246a0011174004c5c000924000345a000923c00347d0002238001039000412c00208d0001230000c6e00040d4002003
  | 9 => 0x20640009144000c480003264002c470006118002445001c110000843001e108001c41000210000443f000e26000109700062840030a000061cc003c9f001727800045c00021a400047d000227400089c00011e800049b000326800103900050e0000458000315c000c55000115000145300010d4000c03
  | 10 => 0x341900090510012120002499002611c016445003011000904300112a4012841002410000103f000c26000109700192a0005ca7000424c00bca6003827c005487000916c00085900081f400107c00012940018a4000e28c00409a000d0e40058a2000215c002455000c23000108400010d4000408
  | 11 => 0x244640041144000c48004011c004846001811400a444006110c010042007110400884000170fc030c3e00220f40088ae0085260019497004a2b40014ac000a0ec02509f00061c4000c7000041e40004ab000626c001486000314c00186e0004148001435000b1b40024aa
  | 12 => 0x6464000e1440028b7000122c003c46000611400344400022a40024410005100000cb6000d0f800343d00062b8002498000925c0024b5000725400289600062d000285f000627c0010a600021a40010b300022c8000c5b0002164000c9d00012c40008a300021280014b000031e000083600052bc00085300011b8000452000420c000808
  | 13 => 0x5619000b05100161200004b7003d11c001846006d11400c844001910c0028420037104001c4000170fc00983e00090f40024ae0067260017c9700482500078a1002b27c0080b300132c8005487000816400187d0007274000471000c2e400149a00050e400143800012e00008550003210000c5300031b4005caa
  | 14 => 0x519000305100081200034b7000c11c002046001c114001444000f108000841000a10000283f0001140000c3d00032b8004c98001325c0028bf00052f80014bd00032f00034bb000f2e800045c00031a4000c7100011f000107900062ac0010a5000329000149a00041bc0014a2000612c001057000114c00046e
  | 15 => 0x1b841001b0fc01b03e00110f40020c500063100020c3000830800206d000a30400c8c0
  | _ => 0
private def hardBlobB13 : ℕ → ℕ
  | 0 => 0xc846005b11410784100dd0fc0f5c3e01140f40184ca002b3240150c2006130c00047800023200018c700581b400047500053180908c0
  | 1 => 0x1b04100110fc01b83e001b0f40020cc00063240020c2000830c00206d000a32c00c8c0
  | 2 => 0x28c640039144010048006f11801d844007510c00984200a310400984000200fc028c3e00450f401906b001433c00f46100353380014cd00131b800386d00031d40064aa
  | 3 => 0xb719000f051004412000d0470034114036844005b10c00f042009710400f040003c0fc02dc3e00440f40058d30015348016c6100341c80094d10003294001ccd00141b8003c6d00021d40074d0
  | 4 => 0x56464003e120001c47000e118003845005510804c041005a0fc05483e00380f400303a00223580034d5001a350006c6d00011d40004c6000130402e449
  | 5 => 0xa9190012c510042120000c8b0062118000c74006310c00a44200de10400a44000290fc02a43e00420f4008072003634402d0cf0005184004c6d00041d40018aa
  | 6 => 0x136190018c48000911c005046001111400d442014b10400ec3f014c0f800f83d000c0e80078d8000c354007cd7001b1b4000475000131802e849
  | 7 => 0x3986400531200024470017118002045003010805184100360fc039c3e004c0f4005cda00083580140cf0012354004cd7000136400646d00011d401f049
  | 8 => 0x8848008c11c00a8460048114023044001810c0230420007104005440001c0fc00b43e00110f4004c3a007d0ec01205e0007268001ca2000712c00247700090dc001436000515800383500110d00010db
  | 9 => 0x16447000911800f44500471100060430054108002841000e100006c3f004d0f800243d000f1840038df002137800c0dd002517800787e0005268000c390004370003858000e15c001c8d00072c000405300171b8001cc7001019400088300022080004c6
  | 10 => 0x1019000445100631200010470031118004c44003310c007842003c104005040000f0fc01103e00060f400cc72002534801b43b00011a8002c5d000438400b0870007380000c7100031bc002853000a1b8000c52000119400146d
  | 11 => 0x747064030320436a44801dd1180650450a3611023444305a81083e784105f010012f83f1b880f83a4c3d08eb3900a806b08d137803ec61004f2ac013ca500c32e40c3ce3007615802807601052bc09845302611b801d852016a1b40020e2000e31811d8d0
  | 12 => 0x3646400a814400cc48007f22c02204600671d0000c44002310801d841002910000b43f00c00f800d83d000934c02146b00403480038a500022e400087600052bc0034e5000e1b40004c6000d0200080d0
  | 13 => 0x1451001011c004045001b1100098410016100005889000b34800146b00103440014e600052e400149a00050e40014380005160001457000314c00146e
  | 14 => 0x54640004144001448003311c006846001c11400588a002810c00d842000410400384000240fc00b03e00370f4001c3a003c3a000606b000f1880024d3003b39c0008680003168000459000a3980020b90002268001458000515c00288d00112c0003878000b0dc002853000a1b800146600021b4002c08
  | 15 => 0x30190006c5100021200014470005118001045001c110001043000e108009c41000b10000343f00320f800183d0009358000c3a000434c00706b001a18400088700021a00004a500022380008e600022e40004e900010dc0008360001158000476000423000105300041b4000808
  | _ => 0
private def hardBlobB14 : ℕ → ℕ
  | 0 => 0x471c641af51441a504805ad11c16f845003e11001c44303a51083de44106571000fac3f11b50f819383d01a51ac2990d1070c3480b586100971a0027cea02e5240004c59006b23c0c58a5002c2e400489a00030e401844a00e72bc0b50e501961b400247500093180dc4d0
  | 1 => 0x72190004c48001c10801a041001c0fc01c83e00130f4003c3a00053540024d4000a1b400f449
  | 2 => 0xd190002851000322c007446000511400144400171080008eb0016100005c3f00150f8000c3b00050e800045f000d374002872001234c0034d2000138400048700031a000049d00013800004cd000139800048d00050d800185600051d800045300011b800046700011b4001408
  | 3 => 0x14086404211440c1c48024e11c09a846024e114061844038410c176042017510418c44006550fc14083e028a0f40a6cd104ff34c0358e7002e16c007c7d007d29401f48e005533400905400371b802386d002e1d40250aa
  | 4 => 0x280640082144013c48003222c02504600321d0009c8a009210c030c42002710403484000d20fc02803e00400f401487200a934c001461000f23800486d00041d40020aa
  | 5 => 0x56064004b12000204700111180044450047108051841004e0fc053c3e00450f400943a00123b00070d7001d1b4000475000131802e849
  | 6 => 0x48464007a204045848003d11c01fc46003d114010444006410c00c04200c910400c04000300fc01bc3e00640f400646100b23b80004cf00032ac0014a500043b4001853000a1b800306d000a1d400b828
  | 7 => 0x93190010451006c12000c447009311800c445002711001b0430041108028c41004110001043f00930f801b03d002134c00dcd100aa34800406d000a1d4004028
  | 8 => 0x10219000f848000a11c006846000911400c042014510400d03f01030f800ec3d001f0e80138cf000d354005cd700013bc00646d00011d401fc49
  | 9 => 0x1a06400471440068f300402dc0024470039118002445002e1100004f2001d108008841000810000503f00060f801743d00362b8002498000225c0130a000293c400e45f000c1a000305a00043c00014e00001268003c4a000115c00287800071dc002c56000a1d8001caf0007230001853000719800043500031b4001008
  | 10 => 0x7d19000905100211200090b7000811c01104600561100184430023108019c410024100006c3f00850f800a03d00242b8008098002025c0104f700242840110a0000d3c00004ab00013d80010b900133d40018b800053d000088d00012c000445300111b80010c700091b40080aa
  | 11 => 0x345100141200010470011118001c4400081080008eb000810000283f00040f800483d000c26000309700153ec0020fa00042500004f9000f28000148700051a0001c7d00072740008e600022e4000c8d00072c000107800040d80004e500023e0000883
  | 12 => 0x1b19000ac510002120005cb7001411c00ec460013114007c4400123c8002042002a10400104000100fc00d83e002b0f400b8ae000e24c00105e00183ec00543a001a3f0010ca0000921c005068000c3a800107d000a3980020b90003268002837000f0d800305600061d80004af000415000106e000719c00148200021b4002c08
  | 13 => 0xc219003a45100281200118b7001c118002444001310c00b04200b9104011840002c0fc03083e00280f40118ae000e260003897007b28401b4a800053e4007ca500121b40038aa
  | 14 => 0x4064000114400d448002411c001446003411400cd04003f11000c90300103c8007042000710400484000070fc006c3e00440f4004d0200114040005000033184002cff00103f800f8fd00091a800386900062c80018e100053a800385a00112740008e000072e400044b00121e0002477000d158003476000914c00206e0005198000882
  | 15 => 0xad190013051001411c001845000242802cc44000340c000c43003c108021441003110000903f00c30f800403d00554080061010070424002108001a41c000d06002041400c8d20003290005c5300171b800145200020d400306d
  | _ => 0
private def hardBlobB15 : ℕ → ℕ
  | 0 => 0x20464007314400f448001011c003c45000241000d842008810400d84000190fc02fc3e001d0f4025502004440400390b002f420001d0600511ac015061000e384001c710018294001cb900012340004b000011e00004c8000115800386d
  | 1 => 0x30190005051001511c001c630023114005d040039110008d0300013c800d0420015104001c4000300fc00183e00230f40011020004404001910001d43c003509000443800546100083fc00a90d000721c002068000b168002c7d000b2700044e0000b1c0001c7c0009290000ce60006268001c39000443000284b000714c002c6e00063e00018670009148004065
  | 2 => 0x7864001a14400a448000811c00d046000a11400408a000240c014c43000f10800c441000a10000283f005a0f800143d0055408018901001945000591300243f8002d12004a44400608700051a00004ea000224000205b00053800014a40009398000c4b000823400203700100d8002856000914c000c6500041b4002c08
  | 3 => 0x3719000bc51002a120010446000b1140024420036104004840000f0fc00b03e00240f400f502002540400251700184580059070004418003c6b0008414003061004f34800485c00082c8002115001338400248e00063980010b9000c2340028e9000c0dc003c3600031d800106d
  | 4 => 0x30640004144004c48000311c008446000911400308a000b46000784300041080030410003100000c3f00180f800303d000f408002501000241c00190e001237400110600021ac0004e700224440010b30003384000c9c00013800004cd00051e000143600041d800085300011b800046d00011d4001408
  | 5 => 0x13646406241440e3848009f11c1b4446009f114027d040048228126c4301ea1081c0441022810007a83f04d90f80e383d04d940806790100ff1c8013111070f348033ca5005312802286d00531d4058028
  | 6 => 0x1064000120400844800152dc0044470040118003845001111000b0430004108002841000410000143f00070f800a03d00152b8004898001225c000d1d001d408005501001f47000151b002446800451300072d4002d1900343e400306a00074540030e1001121c0044ea001616c00385a0002128002077000d0d8003c56000f1d8001caf000214c00046e00011b4001008
  | 7 => 0x40640038144008c48001411c00b446000d114003c8a003110c004c42001510400344000090fc00b83e00200f4002d02000240400750f002f42000151e00374440058e100031a00044ea001827400609c0004380000c7100041280028b000090dc00443600091d800245300031b8000866000214800086d
  | 8 => 0x1219006e448016e11c048046012a11405fc4400e610c081c42003e10401e040007c0fc00ec3e017a0f4025c7f00210e807287300121740010a3000c238007039001c12c00748d001d2c000187700180d800a43500121d401e028
  | 9 => 0x3190000c5100033cc00b0470003118009045002c1100008430026108003c41001010000303f000e0f8002489000147c002c610001188005c3b001a0e8001439000321800046f000512c000c8d0002150000c5300031b8000c35
  | 10 => 0x10510004120008c47000c118006845001f1100038430029108001841000510000503f000f0f8002472000518400206200150e800683b00031fc000468000238000087100011c000087900040e4001038000216000086e0004148000c35
  | 11 => 0x1519000245100e311c016c46003b11402fc44002410c01ac42001610400784000240fc007c3e00040f400c12400180e800503b006f1780029230009488001d2100080e400204b000648000183700061b800303500011b4006449
  | 12 => 0x12190003c510054120008847002f118009445007111001ec43001610800a041000710000143f00130f801843d00101ac00546100113380030dd000717c00ed25000b1fc0078890003174000c5c0006168000c7d000126800083900060e00020860003214001058000a2c00024af000a154005c8c00072100054660001148001475
  | 13 => 0xb19000a85100051200084470023118002045003d110008c43001a108007441001810000283f00130f800903d00171840014de00251ac000862001017c007125001b224002c5d000221c00146800021f400089d00061e4001cab000649c00148e00020e4002038000b1bc00244a000649800385700082340020b0000c23000185400091b8000c67000f1980010c7
  | 14 => 0xc640027144007048002411c00b8450005228005843001810800e441002810000443f001c0f80074890007188002d11001637800446b00110e800287f00220ec00145d00081700028e000011c4003479000b294002cf600070e4002c38001121800346f000521400204a000614c00206e000b198001cc7
  | 15 => 0x3f0640055144072848002d11c0084460032110008443006910807584100ac10001c43f02330f802e43d007017c05e43b012a348004c72000117000187100353d800d48e0002268002086000112c00085800010dc00505200050d400ac6d
  | _ => 0
private def hardBlobB16 : ℕ → ℕ
  | 0 => 0x2d464007114400c048000211c008c460004114000c44001e10c01a8420034104019c40006f0fc02cc3e00300f40108d300191c80168d1000634800052b000c4a8000929000221c00085b00021680011280009294000c9a0001160000857000c38c0010760002394000835000c1b40004c600050200090d0
  | 1 => 0x1119000505100083cc00544700041180040450012110002442000410400204000032d800583e00050f400306100031c80018d100140e80004620005224000c8700033a8000c5b0003168000c7d00012e4000926000315c00148d00021dc00145600051d8000884000414c000c6e0001148001465
  | 2 => 0x5064000714400a848002311c003846002e11400b0440008108003c41000810000103f00470f800283d00084b000306b003118400d4730007178002489000618800285d000f1a4002cb300014540018680006240001c7d000f274000ce000032900004b900052680008860001498000458000d234001477000f0d8003456000423000088400051b8001c66000231c000c08
  | 3 => 0x1f94640a3b12000208b0669118033045043311004884306e910805f041069a1001ba83f09a80f810543d03670ec04891403e24b807ccee051134c0f986b03df1840b505c03361a4020d2d010616c013ce000832ac020ca501562e4006c9a00cb234032cb001981e0055ce9000a19c01186600831b400b008
  | 4 => 0xd319001c8510014120002c8b000b118002c74003e108029441004210001083f00ca0f800803d001a35800245f001734c01b86b00631840024a500101b4002008
  | 5 => 0x22190001848000710800844100070fc00783e000a0f400145f00013b0000cd700031b4004849
  | 6 => 0x164640047144038448002e11c039c46004111401044400d410c00b83e00e70f400645f00721f801e08800171d40048c0
  | 7 => 0x586400141440018f3000b11c000c460008114005044000810c001842000c1040004b600190f800043d000217800403a00071ac0040610008220000cb2000321c000468000516c00149d000438000047100011f00004b100013980010b000031e0000c7700012bc000855000423000085400013e0000866000231c000c83
  | 8 => 0x178640089144004848000222c006846000d1d00020430050108003c410043100013c3f004b0f800c43d001d138006c3a00151ac009cd3001039c009c620001454002c8700031a0000c5b00162ac0020a4000c28c0048f600023980004b900032880014b000051e0000c77000831c003065000720c00146d
  | 9 => 0x1aa19006fc5100c312007404700ad18c07404501ce10c02904201cf10402f44000bd0fc06a83e00aa0f40364de004534c04d061004b39c005c5c002e16401e07d00072740090a5000a12800bc6d000a1d4007caa
  | 10 => 0x13f190011848000711c004046000b114015842013210401703f013a0f801003d00240e80088d3001f35c00706d00011d402a449
  | 11 => 0xa190001051000a1200034470005118003445000222800384300031080034410004100000c3f000a0f800283d00051c800386100044bc00108800011b4000475
  | 12 => 0x24064006c14401a848000322c030c4600031d0008c44006a10c01004200a010401004000400fc02403e006a0f40074d300331ac028cd2000c29400406d000a1d4004c28
  | 13 => 0x15c640018120001447000e118001845001010801a84100110fc015c3e00170f400283a001a33c0008d5000a35c00206d00011d400ac49
  | 14 => 0x1219000485100122dc001047000c118000c45000f110000443000c108000841000110000303f00110f80048ae000426000109700044c40038a000024c0000492000c0e8001c5f000624400185c00031a40008ea0003240000c5b00033c000187d00030e4000c8600021bc000c4b000149800208d00012bc000454000314c00086e
  | 15 => 0x3119000c451001c3cc0150b7008311c0054460072114020c44000d10c01e842000e104005840005a0fc011c3e005f2b800d898002725c005132001c2a000107300221fc00d09f00410e800088700023c0000c7d00012c4000ca4000628c0004f60001238002c390001218002c4b00031600014f4000a234000c8c00091b8002852000a0d4000cc6
  | _ => 0
private def hardBlobB17 : ℕ → ℕ
  | 0 => 0x3319009c44802302dc118047018a1180dd045049211007184303a8108061841014a1000b143f04090f801653502452b808ec9801d525c01f13401ae244041c9f027b0ec00185c00472cc022921002b4cc002c5b00211f402289c00e31300024ab00060e000988d00322c000c878007e1dc016455000d198009cc700590d400686d003f318047c49
  | 1 => 0x2190001048001311c001c630014114008c44000e10c0054420007104004c3f00020f8001c3d00154dc003936000c27800045c00011a40004590005268000c3900050e00014860001498001c5800032340008b00004154000c84000714c000c67
  | 2 => 0x5c64000c1440050b7001411c0004630010114002844001410c00583e00010f40058ae00142540008f100140e800186900032cc000d1500033a8001090000616c001c5a0004164000cf400062340014b000010dc001436
  | 3 => 0x1e19000a85100082dc003047000f114003c42000a104002440000a0fc00503e000b0f40010ae00032a00010a0000425400053800094c800205f00020ec00589f00011a400048700043800010710006294000cb1000623800089a00030e40008a20002498000858000115c00048d000231c001065000120c00046d
  | 4 => 0x10864002c144000c48001b2dc00788b0036118008074000f110000c43001210800a4410010100004c3f00440f8000c3d001b2b8002498000925c00343a004928400048700011a00010a500010d400106d0001318000408
  | 5 => 0x1190028451006e1200014b700b111c0134460090114004444000d10c02684200253ac00d440006f0fc00043e007e0f40008ae00ac4dc01fd3a00824c800f0a60017170009c6900024e400085b000127400044c002729400c8f6002c238001cb90011268000438001d1bc0010a20018498009057001d1e0004c7700411d80048af000115000045300061b8004467000e19800385200011d4001803
  | 6 => 0x3446400c41440250b7009011c002463009a114027444000a10c016842001310400ec3f005b0f802303d00272b80334a8008f17c008c9100334c800193b004f174008c69000d2c80074e1001e1a001109d0015380003471000a2ac0028a500072e4001c9a00062880028f4002223400f4b000110dc008c36000a154004c53000c148002c65001520c00046d
  | 7 => 0x14bc6406c414406fc4801de2dc01bc4701d611801c845021211003504300f310812ec4101de10005183f052c0f805b03d01de2b803289800d425c0f80a102ec2a000208700283a8018090000123c0538f000a61f40274a500072e4000c9a00010e4000436000215801f0e500781b400047500023180314aa
  | 8 => 0x7190003c510010120003cb7000211400284400033c8002442001a104006040000d0fc00443e00042b8000cf1000f0ec00193c000b280002d3b000138400087d000227400049c00093800014a5000429000148e00012e400049a00010e400045500022300020660004148000883000220800046d
  | 9 => 0xc064003214400144800252dc01f047002418c015845002a110002c42003f104008c4000090fc01183e001c0f400bcae0014260005097000d4d000104e000a4f400783a00044f00160a800144c0001115000b384005c87000f1a000385b00042940004a3000212c00084a000d1e0002077000f1580008670004194000c8200041b4001408
  | 10 => 0x1119000985100621200044b7001011c01ac460010114014444001b10c00a042000c10400184000120fc00443e00780f40044ae003726000b097001e2d400e0a000034fc00293e005b4e800188700041f400309d000527000109a00030e40010380005218000c6f0002498005c8d0008158002c76000215000145300041b80004f800020d4001875
  | 11 => 0xd1902aec4806292dc0cac4701d111810584503371100418430a6710800cceb00981002e383f053e0f80dd83d005d2b80cac9802da25c23853f01993c41edc3b02ec4e8036cb30089504003539003f1340670e002072ac06214001c12c4068ca401d63d801009a00160e000106f002b12c00a857004f0dc013c36000d1b801406701ce1980774c7004b0d400fcc6
  | 12 => 0xd7064035c14404904802d12dc046047023f11802c445011811009b0430488108015041002810014583f01a30f80ad83d00552b8068c9801ff25c08805f00384e00d653200074ec00ec90003b16801c4ab003150000a8b100382900200a300773d80058af00803e0020067006931c01b865002c1d405d8c1
  | 13 => 0x4519001105100163cc010047001a11400a504003811000a903000210c007842001210400644000070fc01a83e000240800090100033780015440025184002d43005041c002c5d00081700018e1000f21c001c9000014e400445b00073c0002c7d00020e400083800021600010570013234004cb00005210001c5300051b8001066000314800146500020d4000942
  | 14 => 0x3991900e605103381204ac04705df11833504504ae4104ac84404ae40c10d8430f9b10807f04103a510012b83f07190f80cb43d032d4080cb5010af842039b90900021a0060d2100023c000047d006827400047901290e404b04b01931dc06303700cc0d8031456018f0d400046d00011d40c8c34
  | 15 => 0x11190005c51003411c0030460023114003104002e110003103000c10c008c420008104002040000c0fc00345000230f40021020008404005d07001b43c003cbb000213400184c00030e4000c3800012340008b00004320000ce900040d4002034
  | _ => 0
private def hardBlobB18 : ℕ → ℕ
  | 0 => 0x9864000720409504800a711c05644600b611402bd0400d411002bd0301a510c019c42004c10401103f012e0f805803d0084420024cbb00d743400694500be50c00185b001e168001ce000071c4001c7000071f0002438000c1bc00a885004219c005852001c19400143500231d40014c6
  | 1 => 0x5144004c48001111c001046000f114003104001010c000442000110400043f00150f800043d000c39c0010ce0014420000d07000243c0010b3000145400108700053a800109000034e400205b00043c000147d000138000049a00041e00008770006158001476
  | 2 => 0xd480016120002047000f1140015040003110005442000310000403f00120f800210d000651c000946001b2ec000ce70002184000c69000338000147100051c0000c7c000429400108e000226800083900010e00004a20002498000858000115c000437000121000085300011b80004670003198001052
  | 3 => 0xd190003081003d120008047001018c0080450018410003444000240c000843001610800c441001410000483f00470f8001c3d0027408005101002e2ec002949000342000210500141840014a500010d400146d0001318000408
  | 4 => 0x8bc64022814421384801fd11c1e304601871140c150402031100c1503078c10c093442024d0fc0a903e084e0f4049d0201274040d8545012743415254a00c11d4049d42
  | 5 => 0xe1440038470005118003845000e228003903000e10c004842000910400384000030fc003c3d000f3f400394b0003528003945000217400105c00021a400147900052ac0014a50004218000c6f0003214000836000415800107600032bc0008670003198000852
  | 6 => 0x36190018451001011c0040460008114011042001510400284000430fc00c83e000e0f40019020006404009509000e2ec00694e001b53400114c003043400148700051a00014ea000f38000307100041c0000c7c0010294004c8e00042e000103700040d80028670011198002852000720800086d
  | 7 => 0x31190009c510006120003447000c114003504000d10800a041001010000183f00360f800283d00184080021010018424000cdd000941c002105001034800346100031a4000d15000321c0014a500021dc00083700030d800106d
  | 8 => 0xf190003c5100081200010470018118001045000b410001844000840c005443000f0f800203d000b408002d01000b44c000d4f000e514000875
  | 9 => 0x44864010b144063448000c11c0a6846012841002e444009440c08184302351080358eb00e954409443f011d0f805c43d027340809810100a753c03354701d7540002c7c000f2c0009c52001719400446d000f388009475
  | 10 => 0x101c64044f1440c084800e311c1b984600e311410b504040111010b50302c210c055c420563104065c4001710fc101c3e02e70f409890200cb404024506023653c16e8d2003a1f400b09d002c2700198a5003a39801986d003a1d40598aa
  | 11 => 0x18190001851003312000c4b7001f1180080450005410004c44000540c009043002d108002c41000610000b83f000714000c83d00392b8003498000425c000d520014408005101003b4700038be00263e4009546001444c00a11a00061a800105d000f1a40014b300081f4003c9d00031c400087c00022c40024a300080e400088600011bc00204b00014980030b0000a1d8000caf0008154001c84000814c001c660006148000835
  | 12 => 0x6190003051002b1200040b7000411c007c46000f1140019040002228001103002210c000c42000410400044000010fc00083e00250f40010ae00193e40020bb001c4680005530002174000487000116400149d00072700004e000011c400047000011f000105600041d8000caf000114c0004f80001194000875
  | 13 => 0xa4640029144000c48000811c002c46001111400090a00251100081030041108005c41000510000d83f002f0f80054ae000b408001501001f280000895001d2f8003956001246800a55500035500010bb000338400188700013a800093900092740038e0000a1c400247000082ac001ca5000550000149a00040e4000ca2000249800085800022c000083700020d8000c7600012bc001455000a150002453000d19c003066000714800046d
  | 14 => 0x4d19001fc5100013cc0010b7003211c004046004911400510a004f10800404000450fc00603e00260f40098ae00522600148970023408004101000c4700078be002055c0078bc00522e8003c7000132940024a4000428c0028380008214000ca2000d12c00284a000a160001c5700032bc001052000a19400106d
  | 15 => 0x2c64001e144001848003b11c00044600381140015040002228004503001110c00f042000410400dc3f000e0f800283d003926000e497000140800155900052b000315800342e8000cbe003f55c000c5a000316400087100031c00018ab0006294000d40000228c0028b9000a268002c86000d2140020dc0006288003458000d3d0001876000d2bc00046e0010148002465
  | _ => 0
private def hardBlobB19 : ℕ → ℕ
  | 0 => 0x14190007451000c2dc001047001011800148a000340c0050430007108003841000a10000103f00160f800143d00142b80025020003404000d1c0005568002d0700032d00014a8001a3e400185c00021a4000d1500063840004ea000427400209c0001380000ca500012e400048d00062c000107700050d800046d
  | 1 => 0x3f06400fc144006448002811c01ac46003c1140075040028110007503005b10c00104200bd10403344000ba0f801283d00d942400b94e010c56c000c6800013a8002c5b000b2740050e0002e1f000b479002629400a4b1002729000a0f60011288005526000616000185700032c000383600121580080660033148001875
  | 2 => 0x511900114510089120023847003c18c0210450076410009c44000340c01ec43008f108012441000510002383f005b0f802243d004a408011101009c518017d07004154000bd47007439c00185d00081a4001868002316c008c9c002a1c400407000152ac0030a5001350000aca30003268000c4b0006498001c58000415c0014b000130d8004455001223000788400183e0009467003919800b8c700011b4000475
  | 3 => 0x64640018144002848000311c00344600051140011040004110001503000e10c005841001510000083f000a0f800583d0002408000501000e43c002507001851400154700055300010e000041c4000d4000052c40010f6000523800186600041480010830003208000475
  | 4 => 0x71900018510012120016447001b118014044002410c014042002710400a040000939c006489000b57000203500011d400b4d0
  | 5 => 0x71900018510012120017447001c118015044002510c01a4420010104004440000a39c00607e000a57000243500011d400b8d0
  | 6 => 0x2c470002118002c44000210c002c420002104000840000218400055c00010d40018d0
  | 7 => 0xd0640034144002448002e11c008846002b11400b844002210c00d042001c104007040000b0fc00343e00240f4003889000e0ec00c83a00050e000143500031d4002428
  | 8 => 0x1219001ec4801e711c02ac4601c911407e444008810c0408420139104057040018f0fc00385000c50f400855f005318400a95e00bb1fc01105e00d713c027c3a0006174002c5c000516c000c5a000228c00108e0037128004458001c234006455000423000215d00290d4001475
  | 9 => 0x10190003851000c11c001046001b114003844000410c004c42001110400444000040fc003c3e00020f4000c89000247c00395e001117800383b00070e800085c00012c8000d3300014e4000c4c0004380000c7100041c000107c00041e40010ab0003294000c38000121400086e000231c000435
  | 10 => 0xc4810195120162c4701b511812a84505bc1100684430333108086841022f10009d03f016a0f804543d00bb13c03544e02cf0ec06843a003c2c802516000d048c002522002027400fc9c001728c0038f6000f23800c03800d032001a0e900680dc01a03500101b40008e20014318047049
  | 11 => 0x24e190093851098b1200f084705ec11811c0450a3e110312043056710802ac4100cc1001af83f02f60f81e443d005a13c19f12500fd1cc05a51f002e22400846e004c0d402a075005c318037028
  | 12 => 0xa3190026c5100053cc024c4700ec114026c44001510c00904200ca10402d440001f0fc01283e00271c80150d10059184002c6200750e8023c8900061a800585d002a170004c6900132cc0010f000141f400349d00121e8000540000649c003c9b000c3d8009439002c0e0007886000e1bc001c85002215c00288d001415800888c001f14c006c6e000519c001852000d194001435
  | 13 => 0x11c64006e144002448009411c0268450054110006843004710802bc4100ad10000c83f007e0f8007d35005e2240158de003d1ac01c83a003d0ec004c6a0012174004887000f48400314100124cc00313900041640024e0000b294002cf6000f23800543900150e000c161003021800346f00063d40018b800183a400603700130d800115d000721000f45300271b8008866001a1480020830008208001435
  | 14 => 0xc1900058510006120003447001711400048a000810c002042000d104002440000b0fc00043e00040f4001c620007224001c73000718400204e000a37800186b0002170000887000238000047c00042ac000ca500032c4000ca400040e4000c380002584000c8600031bc0005630002588000c530003198000852
  | 15 => 0x2ec6400df1440ca048011111c08784600f111403b844021e10c0274a901eb10407ac4000292d803703e02b40f402cc62000b47c08f08900041bc003885000414c00386e000b0d400f875001331801b428
  | _ => 0
private def hardBlobB20 : ℕ → ℕ
  | 0 => 0xac64002f144016c48003611c0130460023114009444006010c0004a9001a104004c4000102d801643e00670f40030ff000a3440060e7000f37400703a002818800e08900082cc001cea000e16800309c0004584000c6f000321400105800102c0002c7800012bc000484000714c000c6e000431c001065000720c001c75
  | 1 => 0x6c19002e451000c12000ac47009011800e845007011000e842008a10402244000360fc01883e00140f400152c00421ac009072004f348016c5e003c0e8011862006022400285d001d38400a887002b1a0001c7d000b274002c9c000f1c4004c7900102ac00194000062c40044a3001026c00749a00160e40058380015584005486000558c000c78000f158003c76002614c006c6e000f198003cc7
  | 2 => 0x51900014510013120000c470015118000c450005110004c4300050f8004c3d00010e800091100021ac00087f000a18800288900011e0000875
  | 3 => 0x119000045100d61200004b7007511c01d846007b11401d444007610c027842000d10400344000a90fc027c3e00230f4027cae007526001ec97000d594008564003424802a0910001588002c35000b1d40030c6
  | 4 => 0x6c64002e120005cb7002811c00b446003d114016844002010c00c0420019104003c4000370fc00b43d001b260002497001b3dc00c8a00005248002473001417c00149100374e800546a000c174001469000c21c00049000054e400385b00081680028590001380003438000b3d0002c5600040d40004e2
  | 5 => 0x21480011204013048008e2dc0198470024118025045008c1100040430067108009441001c10001303f000a0f8009c3d001159800c498003d25c006932001d280001092000924c01a43b002917c000c5c000538000107000062ac0018a400063d8006438000449800085300091b800106600080d4000c6d
  | 6 => 0x3121900bec5100e11200c48b700bc11c07fc460103114034c4401fb10c02d442007510401e84000c00fc02243e03160f401dcae018d26006209700d159c09045f00094c4005ca600061c400192700122c0003962000514c00046700090d400e475000a31800e0c1
  | 7 => 0x6190002448000411c0028460004114004c44000f108001c3f00050f800443d000a2840024a800024c800113100124e800105d000117000086900022cc00045b00013c0000c7d00020e40004380003584000886000258c0005260001160000cf400062340010b000040d80010550002230000d5d00041b8000466
  | 8 => 0x3986400df144004cf300d52dc00e04700a711800444500d5110005843003a108013441004810000503f01190f8001c3d00ca2b8004c98000725c0108f700d828000307300c10e800906a00221a40054b20022454006c87003a1a000149000294e400a45b00033800048a500112380059610001218008cf4003623400303700300d800056200020d400146d
  | 9 => 0x87190015051002d1200088b700a511c007463009e114019844001810c013842006e10400e440004e0fc02e03e00030f40130ae002f26000bc97002a244036d37000521c000868000529400086600060d4002c6d00023880018c6
  | 10 => 0x1064000614400604800092dc0044470009118004045000f11000244300020fc00143e00150f40024ae000b2a0000937000f278000875
  | 11 => 0xa7190028451007f1200060b7003511c016846002a11400ec44006b10c039042001610400104000a90fc03f03e00700f4016cae001b26000309700a927c012891003d594039932000216c00089d002b1c4009070002229400a940002a28c00a0f60029238003085000449800085800093e000ac67003131c00dc6500020d4002075
  | 12 => 0x2919000b05100043cc008cb7001b11c008c460016114007444002610c002842001c104007c4000080fc00443e001b0f40018ae000126000049700015a40040a600055a000885f00214dc00b8f9000617400186900062cc0018b200121a0002c5b000616800049c00072ac001ca500035000008b1000229000049a00065840005630001498001458000c2c0000c3700080d8002c760009588000c5300043e0001c670004198001c52
  | 13 => 0x845100271200040b7002111c00cc46000a11400d844000b10800a441002610000303f00340f800243d002d2b8003492001c24400203a0010254011ca000084ec00153800094b4002515000f384004c8700051a000409d00043800010710008294000d400004234000ce900090dc00383600021d800085300021b80018670008198000c52000220800086d
  | 14 => 0xa719001f05102891200410b700b811c0b284600bd114038c4402ca10c016c42005b104016c40005b0fc02883e02890f40410ae005b260016c97018527807193b00411d4016cc1
  | 15 => 0x2c46400e314405fc4800c02dc02944701d5118027045014c11004dc43009c2a4058041012510003a0b600ba0f807303d00c02b8041898010625c0548a000793dc04196a00034fc000d32000327400249c00061c4004470002e1f00008ab00083d8001161000421800106f0003214001c56001d230003d5d004414c00186d0003388009875
  | _ => 0
private def hardBlobB21 : ℕ → ℕ
  | 0 => 0x406400181440024b7000711c0048460015110002842001110400344000050fc00383e000f0f40004ae000524c00096b000b17c00113200162800020f900032a00008b2000438400188700041a000153900023800010a500021dc00103600041580004c70002194000c83000220800046d
  | 1 => 0x2f51900bcc5100421200b5cb7019211c059c4601a9114065444015610c067442007010402044001710fc0b983e00660f40b98ae00ef26003a09700085ac03049f01ef0e800085d00021680014a3001115800247600091b800688200220d4006c750021318022c34
  | 2 => 0x2f61443420480add2dc54304708e211852144512161101f484310b610821b041097d10044c83f088d0f812183d02882b822e89808c225c20183b03bd27c289d3a02134b402f515002d27002844d01e21300018a4006b28c00048e00070e00020f4001c234004c7800881dc00c0360002574013cf8018f0d401c06d007738800a075019131816f449
  | 3 => 0xb190004c5100331200040b7002911c00d446002211400a844002510c0028a9005c104018c4000122d800483e003a0f40050ae002d26000a49700272d40078950054298004931000116800087c000d0e4003561000d1bc002485000d12c0038580006574003c84001114c00286e00010d4001075
  | 4 => 0x7019002705100542dc02d046004e114031c4400183c8016c42009210402804000410fc00f03e00742b8002498000325c027ca100122540134a0004c4e000696800324e801383a0027174002869000a2cc00386800171f400109d00031c00044a5000329000448e001e0e400a5610029218004c6f001a21400744b001e15800a47600092bc000484003a14c00746e00103e0000466000214800043500011b4000475
  | 5 => 0x1419000f85100421200084b7000d11c01dc460007114007c44004b10c005042004010400c040001b0f801583d00212b800c56c003b28000a4a6002927800353f00031c000287c00062ac0020a50007268001c38000958400248600091bc002485000712c000c78000414c001c75
  | 6 => 0x10486404071440014f301cf2dc02a44700e711802c04500b411003fc4301b2108095c41023f10002dc3f040b0f803d83d01b72b8020898009a25c00a96a01a80e804b93f00083a8003c9000144e4006c7d001427402a4e000b01c401987c00872c402888e000158400085800070dc00183600021d8000c8c0005574000853009f1980250c700dc20c02608200050d400387500083180a5049
  | 7 => 0x4b19001105100133cc00e0b7001811c00984600291140009040023110009503001010c008c42000a10400704000210fc00a43d00012b8006098000c25c00196e00093dc00256d001d28001094e0009558002d53000d17400345c000c1a4001ce100062400018f0000d1f400309d000558400244a000258c00105800073d000388d000f15800095d000621000245300041b80004f8000119c000835
  | 8 => 0x3190001451000e120009cb7001411c001c4600231140015040019110003103000110c0064420008104002040001a0fc0004ae000f260004497000a5480028be00075bc0010f900192ec001907000c538000ce1000121c000539000116c000ce000011f00008a500032c4000ca40003238001c3800011bc0009630001160000484000114c000435
  | 9 => 0xc2464031214409c848060a2dc079047030611809a4450194410076844018140c0da443042c10804d0eb019754410703f04480f802f83d04022b802989800eb25c01455201c3408070d0101c35c4070cfe031b41c0c2170004e1a4001d39001e16c004471000e1c000ac79002a2ac00aca5000d500002ca30006584001886007e1bc030085002c0d8004856000f1d800545300601b80064660015148002c35004d1d4004cc6
  | 10 => 0x4640004144004048001211c000c630012114004d040004228003c430003108000c41000410000143f00010f800383d0013468004c950004174000c5c00041a40008b2000438400109000024e4000c7d000827400088d00031e00008770008158000962000221000085300013e00008670002198000852
  | 11 => 0x1011801bc45008e10403403f00500f800383d00205d4004d74001730c00557300155c80024c200060e40004a2000312c0020f800091480038c7001119400046d000631801c0c1
  | 12 => 0x13118003441000410000103f00180f800483d001c5e000246100125dc002d7600033340004e600012e40004f500022e00014f400072c000107800031dc001456000120c00046d
  | 13 => 0x64630055114017441002510001003f00140f802143d002e5c800f06100165e801ad790006268000c3900010e0000ca200043d000107600072bc002052001331c00086500071b40008c6
  | 14 => 0x211800ac45001910400503f00220f8000c3d00075d400a97b000530c0020c20004310000cc900095d0000cb900020e0000d0c0005370000866000319400048300021b40004c6
  | 15 => 0x9845001010c00f041001d1000010b600260f800783d0013308003d78001b184005cd100053340010e600012e40004af00031b4000875
  | _ => 0
private def hardBlobB22 : ℕ → ℕ
  | 0 => 0x2411800a4430010104007c4000190fc01383e00320f400a57e00235d8006d7d002d5e000906100123980008b900050e00008f500072e0001cf4000d2340048b0000c1e000207700055f0001465000c20c00046d
  | 1 => 0xc11800a845002810401183f00300f800683d00445c8002d82002a604011d8000083280028c400013980020b9001526800343900083bc00104b0008198001d7f0009194001483000620800086d
  | 2 => 0x718c010445004610c009841000a10000383f00250f800943d001460c00c4e700163440008cd000239800050c00031b4000c75
  | 3 => 0xc63001011400584100060fc00683e00150f40014c2000532800318200096040018c4001f5d0000d7500033340004dc00033d000148d00042c000107800021dc00097c000219c0004c7000220c00046d
  | 4 => 0x2611400884100020fc00803e00150f4001cca00225d000218400053080020c30004324000cc400095ec000c8d00052c0000c7800021dc0008f80001198000c6500021b4000475
  | 5 => 0x17046002111401904100020fc00803e00580f40080ca00135ec005cc20084324005573000930c0004b000061e0000caf000e3e0004467000819800248200011b4001875
  | 6 => 0xac46002d11400e043005610401804000670fc00983e000d0f40008ae002962c00918a0021624005d88003661c003986000439800389a000c61400550c000a2880014770007198001c520009194001483000520800046d
  | 7 => 0x1011800ac45002510400943f00380f8001935001d2b8005497001430c00c58d00166300008b800010d800085600031b4000cc6
  | 8 => 0x518c014045002210400084000012d800743e00510f40058ae00186440045900024618005d8f00572a000398e00053bc0010f4000a234005478000c0dc00385600051480014c70009194001c83000720800046d
  | 9 => 0x1211401784100340fc01283e00270f400f8ae001725c006196002165400499400136380030c4001d64c00dd8d000b6480008e600052e400149a000b0e40064b8000a3d000108d00041dc0024670008148001cc7000320c00146d
  | 10 => 0xcc45008510400183f00600f801543d00252b8007497002e5cc00f18d003a664007598002965c0018cd000439800044b0004128000c8d00062c0000c7800011dc000865001320c00208200071b4000875
  | 11 => 0xb846002710400783f00330f8001135001d2b8004097001330c00a992001163000199700012e400045600041d80014af00031b40008c6
  | 12 => 0xe114009041000b0fc00343e00040f40010ae001225c00618d000e64800499a000b6380004ed00023340014e600052e4001c9a00040e4000c3800043d000048d000119800046d
  | 13 => 0x21c460061410022441001910000643f01900f800fd020019404009978002167801846100b067403359c004966c00a4cd001d3980048b900252e0009cf40032234009c7800171dc00a436000b194006083001520800146d
  | 14 => 0x16db118c9a445146c41067184127df0fca4083e25ee0f470d10224f56842cbda011fe67c17599b0adc1dc0ee8e901750dc05d43601753e001f0c7026e19405d46d03e431847f834
  | 15 => 0x24118008045001d41000e043000b10401b04000400fc00643e005c0f4002d0200044040095a0001a6940041a4001e68c0060e7004c688000c3900033bc0008f40006234001877000f0d800245600085f0002466001019400208300021b4000475
  | _ => 0
private def hardBlobB23 : ℕ → ℕ
  | 0 => 0x16118007c450076410010c4100290fc01843e00170f4008d02002669800999b00405d001018100063980010b9000426800083900023bc00304b00042c000087800021dc00105600061d80030af00045f0001052000431c004c65000420c00146d
  | 1 => 0x3bcf1185b6c45146c4107e6c41237f0fc67183e2a4e0f470d10224f56a42cbda811fe69c1759a301752e42b70d903ba3bc05d585007c3e00d9d7f007c19405d46d03e41d447f942
  | 2 => 0x34460027114007504001c10401d43f001c0f8008c3d001a2b8016897002440800a9a600256a00079a500186b000cdab00196a80008e60009268003c3900060e00018a200033a4000c3700093e0004067000819800217f00021b40004c6
  | 3 => 0x20460009114005104001510400483f00020f800103d000b6b4005192001169c0019a5000868c0004ed00023340010e600052e400109a00030e4000838000115800087600032bc00057c00013e0000867000319800117f
  | 4 => 0x8d11800f045008d410015c41007c0fc01bc3e00430f401e902003b67c0089ae006060400119b00012e40034e900050dc001d7c000d3e00004c7000419400106d000a31800c434
  | 5 => 0x9c11800b445002d410029841000c0fc015c3e007c0f401e902003b6c40089b000606bc0011a6000d3bc00158500012340004f8000419c001d7f000d31c00106d000a1d400c542
  | 6 => 0x1806400a1144008848002b11c0054460049114006444000210c01b042005810400f04000430fc00245000950f4012d79004f1fc0008d1002f348000ce000252ac008ca500052c4000439000119800083500081b40014c6
  | 7 => 0x1b719011c451054012000c44701c4118088045007411001c84301e91080abc4101e910008803f04d20f80599b2028a34801c91400374b80cc47300064a401606a0124174048ca5005d290005c9a000c128006037001731c00bc65003a1b400c4c6
  | 8 => 0xe1900014480010118002842000a10400283f00130f800053500053600005b5000d6d000157b00056cc00043500011b40004c6
  | 9 => 0x1d3190097c510155120082847012711803ec45028c108046c4100c410009e03f01200f80cac3d017e390009db801683a007085f005e18801f8e1001f21c01b068008a3a801dc9000296dc027479009d2ac0274a500066d800188d001e2c000c47800821dc03ccf8004719c00b066001e148007cc6
  | 10 => 0x52864011d144008048002911c02544600a91100314430044108031441002910001783f00d80f802dc3d002149402685f008a1ac01fce7007634800b85d0008454003ce1001d21c0014e0001729400a4a300162380060b9000626800804a000215c000cf4001a234004878000a1dc0060360026150003467000f20c00406d0002318002c08
  | 11 => 0x3c640005144001048000b11c0040460009114005444001510c005c42000a10400144000150fc00443e00050f4000c62000c6e4001d2f00151c80028d1000a1840004e600030e400083800042140010a2000512c0004e300023d000147600041b8000866000214800046d
  | 12 => 0x31464000612000988b00c71180088740068108021c41006b0fc02c83e00120f40084d6009e6d0003c5f00426cc002035000c1b40020c6
  | 13 => 0x1e190003c5100271200034470027118003445000c110005043000c2a400c841001f1000034b600200f800983d00016e800a0d2001234400048800176e000084b00012c000086e000119800117f00021b4000c75
  | 14 => 0x919000145100023cc010047000f118003c45002110c0090420020104002d5100110fc00783e00470f400704e002a3a000183a00104bc006461000c39c0054ce001733c0005b700022e4002485000261400184b00053d0001c8d000a2c000387800081dc00146e00085f00034f80007198000d7f000d194003408
  | 15 => 0x1d190008051000d1180004740005108005c410007100000c3f00150f800343d00086ec000c4e00020ec00143a00023540011b800091ac003cd2000718400185c00021a40004ea000338000087100042940010cd00013980004a200023d000088d00011dc00083700020d80008f8000219800057f000319400048200011b4000808
  | _ => 0
private def hardBlobB24 : ℕ → ℕ
  | 0 => 0x128640027120001c8b002e118005474002310801904100170fc01c43e001b0f40038d300203540061bc004e6d000817400061c40044cd000d39800109a00050e4000c38000815c0058f500092e0000c560003394001867000e31c001c6d
  | 1 => 0x15a190023851015a12002a44702a611802a4450131110056843006d108072841006d10001b43f015a0f805683d009d1ac00f061020c33c0044ed00271b8007c6d001f1d40230aa
  | 2 => 0xb864002814400a048004e11c00e8450008110007043002110800d041001a10000683f00650f8002c3d00246c800503a000b1ac004872000d34c014061001217000408700032940020ed0007334000ce600012e4000885000b2340030b000071e000183700051b800297c000319400148300031b4000475
  | 3 => 0x5106400e2120009c47017a118007442019210400043f016b0f803f83d00a835c03c5b400143b00028d300895d00249b3000c17400245c00091c4004870002a1f000288500183d000408d000c394007466003414800286500141b4004875
  | 4 => 0xd46400411200064470041118006445000e110009c4300022a400e041001a1000008b600350f801043d000e6f4000d2f0014390002061002533c000c6d00051d4002c49
  | 5 => 0x9019000e0480052118000874002510802d441001a0fc024c3e00430f400583a001035c0030d300103540105b400566cc00a97400021a40018e000021c4000485000115800057c0008194001c83000b1b4001075
  | 6 => 0x1fb190083048006111c046046009d114010c4200c210401943f01be0f807a83d00756f801985e001c0e800a0b3001038400806800093a800dce0001c2c40060a300320d800385600081d80008af000e3e0003467000d19800c48200011b4002075000631805d034
  | 7 => 0x2c19000485100071200064b7000c22c013c46000f1d001b844000410c0128420038104003440002e0fc00e43e00200f4008cae0041260011897003e2d400cca000126fc0054b4000c17c006d3f000328c002cb9000426800103900030e000308500010dc001436000515800347600022bc004c6e00023e0001c6700045fc0014c700031b40004750001318000c08
  | 8 => 0xe19000145100041200014b7000f11c003046000f114004044001010c0030420012104004040000b0fc00383e00050f40014ae001026000409700034c800313d00084fc0041c0000e2840024a8000239800109a0004214000d0c000337000104b00023d400045600021d80008af00051b8000866000214800046d
  | 9 => 0x2a464003e12000d0b7000622c01704600031d0012842008810401283f00d80f800303d00612b8008898002625c01359700317080235c1000621c0010360002158001035000c1b40010c6
  | 10 => 0x464000b120000c4700101180008450018110001042000e10400184000040f800383d0005598000c73000324c00109200084e800085f00064e00060a0000717000148700026dc0004e000012c40004cd00013980004b900012140004f400031dc001036000415800047600041b800097c00033e000057f000231c000c65
  | 11 => 0x1464000e1200038b7000811c0020630008114000c42001110400083f00110f8000c3d00022b80031bc000470c00219700021c4000466000119400046d
  | 12 => 0x8064002e12000384700521180014450064108000ceb00570fc00dc3e002c0f400d8ae00084d0002c5f00217080031c300554f000a1c400054540020e1001721c00106800046dc0018e00001214001837000c0d80050560002198000c65000720c00108200041b4000475
  | 13 => 0xb21900178b7002711c007446001e114011442007d10400f83f00bc0f800143d005f2b8004c98001425c0009c2002f0e8019d8d005771000206800023a80038e6000126800144b0007234000c3600071d8000835000b1b40008c6
  | 14 => 0x321200048b7007b11c0074630036114004042003a10400183f00740f8002c3d00422b800c1c2000b70c01a59700021a4003ce1002a1a00004e0000137000085700023d000548d00162c0001c7800061dc00117f000431c000465000220c00106d
  | 15 => 0x40640006144004448001e11c0034460024114002d040018110000903000210c008c42001c104003c4000240fc002c3e001a0f40035020004404009d46001841c000905001134800048700022ac0008a500010d800045600020d400086d0003318001408
  | _ => 0
private def hardBlobB25 : ℕ → ℕ
  | 0 => 0x3552000b051004312000ec47002c118006845002610800c041003610000643f003d0f80031020005404001d0500071ac0060d2003053001410800133f4000c6a00023840058a500082e4001cdc000928800244b001015c00043700010d8000856000819c004466000814800046d
  | 1 => 0x95200024810009120004047000b118000c450007410001d18000710c002442000b10400044000012d800103e001a0f4008102002b4040069c5000644800194c000a348001ce7000239800105700032340020b000020dc00103600022bc00046e00015f00010f800031980008520005194001008
  | 2 => 0x94640049144005048005211c0034460044114010104001910c002c420013104002c40000d0fc00d03e00110f4005d02000940400b5c700143f40031c600091ac00d061000c39c0024b3000c384007087000a1a0000cea00072940004a4000412c00184a00023d40018b800081dc002837000c0d8003456000b1d800106e000219c00086d
  | 3 => 0xcc190001c48001611c020c46001a11403f104006b108023041006f0fc03203e00040f4014502003341c0275c8003d5d000088700010dc002035000d1b40024c6
  | 4 => 0xf190003c51003312000b047002511800ec45002d410009044001146000c04300581080044eb004310000b83f00230f801183d001a40800450100167280031c50024374009ce7003f72400088700061a00004ea00082740014cd0002398002436000a158001c76001a1b800257c000431c001c65001820c00046d00031d4001808
  | 5 => 0x26190015051001b11c00a44600011d000150a0027108005441001d10000a03f00280f800903d000d408001501001a43c0028fd001e41c0081c9003534800086a001121c00286800073a80018e0000b2940018cd0004398000985000115c000cf4000c1e00024370006158001476000a3e0003867000431c001c8200021b4002c08
  | 6 => 0x2b1900098470025118003504000910800a04100510f800243d000540800fd070006730004dcb00376cc003d740010384001487000b1a00014e000041c400147c00082c400088500043d40018f400112c0001877000b0dc00245600045f00018f8000619800097f000e19400046d
  | 7 => 0x108640043144026048006911c031046006911401a504008610c012c420024104033440004b0fc01083e00980f4039902003d73400bce7006640000ad4d000453000106d00111d4005d42
  | 8 => 0x2e190009448003911c00e0450038410004842003210400483f002e0f800943d001b4080041cc0014738000db400096cc00b57400041b4000c75
  | 9 => 0x34470010118000874001c1100034420010104002040000f0f800343d000d2b800350f000d5580021cf0018280001085000112c00044a00023d0000c8d00051e0000c37000515800146e000319c0008660002148000465000320c000882
  | 10 => 0x191200048b7002c11c00bc460003114009042001a10400503f00100f801043d00042b800250200044700055d1002474000654e00097040019ad000965c00edc400021740040e1001721c000c7100021c000047c00052140018f400091e00014e900110d800305600035f0001cf80006198001d7f000b19400046d
  | 11 => 0x19f19004884801172dc008847017011808290400c9108069041009e0fc07083e014c0f402f4ae01ac4080c2d1c00d474c0485d200ab65c0371c400052e4000c9a00020e400408500072bc005ce500221b4004875
  | 12 => 0x45480005144006448003c11c00784600071140019040002110000903000410c010842001c10400215100430fc00043e00460f4003902000b75400dd460023538002dd40007434007d4700263480014a500022e4000c9a0003430000cdc000f15c0014b0000d1e00030f8001019c003c6600091480020820001318002c08
  | 13 => 0x2b4640002120009c8b00a011800a0740090410017842008010401843f00ad0f801cd02000b75c00c11300067580135b3007772000088700011a0000c4b00081280008360001158001435000b1b40014c6
  | 14 => 0x3464000d1200038470005118003845001a410003c41000d0f800343d00074080009cc000472c0019c800015ec003d7400011b4000475
  | 15 => 0x19864009b14404ec48023711c056446024b114080844010110c09204200e110403f440022a0fc04e03e00370f4033c4e006c22406d873000b294002c9b00040d800505600071b80008c700390d4005075003731800ecdb
  | _ => 0
private def hardBlobB26 : ℕ → ℕ
  | 0 => 0x5c64005814400c447003f11800fc45002a110001443003b10800b841002e10000e43f00300f8009135003a1ac0038610026178007c8900261cc000887000a1a00014ea00056dc0004e0000b1e40034a5000d3d800443900022140020a2000d15c00148c000214c000467000419800097f00030d40014c6
  | 1 => 0x3719001cc51004711c002c460045114004c44001410c014442001b10400544000410fc00e03e00100f400486b001c188003ce7000534c00707f003517800943a000621c000868000a38000247100102ac003cf6000726800143900060e000246f000621400197f000d31c000c3500011b4000cc6
  | 2 => 0x12c810095120029c47000d18c02b8450069110003c43005a1080168410026100017c3f00300f801983d003518401dc7f002517800dc7300070d400206d0008318003008
  | 3 => 0x48640010118002842000a10400283f00120f80005bb00043580035b400055ec0005b500056cc00043500011b40004c6
  | 4 => 0x14640008144006048000f11c0048460013114003c44000210c003ca9001810400604000122d800203e001a0f40034d1000c34800052f000937400085f00182240008680003168000c7d00012e400049a0002288000858000215c0008f400021e000147600062bc00085300021b800046700011d4000808
  | 5 => 0x146400171440004f3001711c000c46000d114002c44001310800284000130fc003c3e00014d40024d1000734c00146100051fc00383a00061f8000c89000138400106800043a8000ca500033d800048e00022e400049a00020e4000cdc0002160000c57000223400087800031580004af000323000085300011b80014670002198000452
  | 6 => 0x46144002848004611c041046001d1d0038843007010801ec41009c10001703f00620f800783d00723a0024db800e21c800f461000a2ac0028f6001c2e4004c38000c288009c4b003316000d85700033d0001836000915800805300201b80078f8002a19c00ac66001c1480008c6
  | 7 => 0x1646400a3144008c48001e11c009845002610801a841003d10000583f00610f800883d00171fc006dbd00101cc008cd1002d1ac00c861000138400048700046dc00187100091c00070a5000b2e400143900020e000146f000612c000c5800061480028c700061b40004c6
  | 8 => 0xc86400171200038470004118003c450027108004c41002c0fc00f83e00060f40011bc00073b00050d300096d400a57b00025000008b10002160000857000219c00086600041b40004c6
  | 9 => 0x2190001051000c120001c47000a118000844000910c002442000610400184000090fc00243e00100f40014d3000939c00286b00056e00050e800021a4000887000416800107d00023980004b900011bc00045800032340014b000031e0000877000115000046e00035f00018f8000319c00046600025fc000808
  | 10 => 0xf064003a144000c48002911c0044460017114003844001710c006042000610400484000220fc01383e00024d400107f00340e80054d300121c800ac61001717000286900022cc004cea00052400019b700062e4000c9a0009128000cf400072340028b000071e0001837000623000217c00123e0000466000214800286500011b4000808
  | 11 => 0xb064013b14402644800e911c013063009c11402004200cc10401684000900fc02a03e00590f4023c7f004435800bc73002e18800b5b800261ac029461000c38400688700161a00055b70029380004871003f2940064e600102e400289a00080e00028850008370002857000a2340028b000131e000187600085f0006cf8001e19c005866001014800246d
  | 12 => 0x161119026a44802de11c142c450aad1085a144105d80fc5ac83e0bb00f41755d802ce6d401017b0ad26d033f174002d454081471004d5000048a2013712800fce5022a1b400b4c6
  | 13 => 0xb190005c510040120008c470032118009845001c11000604300300f800603d00283740068cf001618400085a00031d8001875
  | 14 => 0x94640039144018c48004411c016c460047114002c44005010c00ec4200373ac01004000410fc01583e00320f4003dbb00227640084dd003539c0100d3000621c000c68000f1680010f600033340004b9000312c00347800061dc00247600041b800317c0001198000452000319400108300071d4001408
  | 15 => 0x2f19000d05100091200120470009118006c45000a228002843001510800d441000910000543f005c0f800343d001217800a83a000a378004462002218400b8cf0009384003c8700161a00014ea00036dc000ce000053340008e6000128800048d000a1e0002077000a1580004af00075f0001066000819400288300031b4000c08
  | _ => 0
private def hardBlobB27 : ℕ → ℕ
  | 0 => 0x29c640023120007c47001f11400984200c910400983f00550f801d43d000935801484e00090e80050d70003354006974006833c0008e1000138000207100021c00010cd00013d000048d00020d80004f8000519c001466000d1b4000475
  | 1 => 0x13e190024051013e12002144701b1118021445005711004104300dc1080ae441014f10003703f013e0f804f83d001d35407e8cf00906f4015c62000e0e000746d001d1d40288c1
  | 2 => 0xb190002c480015118000442001210400043f000b0f8002c3d000134c0010d700056d00049b300011b4000475
  | 3 => 0x5864002e120004047004a118004045002d10400083f00160f800ac3d00067600008d3000d35c0105b300046d0000c6700021b4001475
  | 4 => 0x40190014c5100fc1200018b7002c11c024446000c11002b0430022108005c41000910000903f006d0f803e43d00072b8004498000e25c01256c00562540124a000011cc041d3a002f1a400c468004d16401407d00016dc00043900020e0000c4a00212e000e4f4002f23400ac7800090dc00bc5600020d400046d00011d40008c6
  | 5 => 0x1519000245100091200018b7001411c006046000c114004844002610c008042001d104002c40001e0fc007c3e000d0f4001cae001026000389700215b00054a800015ac00047300184e800048700031a0000c9a00013d000048d00010d800046600020d400086d0002318000808
  | 6 => 0x1906400a214400044800232dc00f047001611800c44500141100058430063108008041003610001583f007a0f800143d003d2b8005c98001725c005d3200103e400593c00084d0017c9f00122d000503a00041c40050a500025000024a4000326800083800081bc000c4b000516000043600081980010520012194000c3500051b4000cc6
  | 7 => 0x9c64003814400404800282dc008847002f1180044450004110007443000a2a400d4410031100004cb600160f801243d00052b8003098000c25c0078f7002a280003169002117c00c4a6000521c00106800081f400249d00062e400109a00081bc0014dc000528800205800122340030b0000b1e0001ce5000414c00246e00033e0000c5200021d4001408
  | 8 => 0x13464007e144011c48007e2dc026447007a118007444003c10c005c42004a104005c40002d0fc05243e00104d40338ae000626000449700595b00138a000602a000287300690e80168b4001f2cc007c8700391a0006cea003924001087d001a2e400089a000e2e00058f40034234007c78001f1dc007c5600101b8001467000631c000c83000520800106d0002318004408
  | 9 => 0x65190015851000f1200110b7002a11c003046001d114011c8a004710c002c42002d104004440001a0fc01143e002e0f40028ae0004260002c9700071cc0089bb001217c011c95002428400146a0017174003c5c00094540024e10007238001cb900042680030f4000c2340028b000071e0001c77000319c000c6d0001318000808
  | 10 => 0x24464003212000d8b7000911c00a846008910800dc4100820fc02d43e001d0f40140ae0025260009c97000f76800d13c00143e80020da001c7080085c1005a634000ce000091c400083900010e000084b0004160000c57000919c000866000520c000435000b1b40008c6
  | 11 => 0x5190006051002e1200014b7000111c00e446000c11400c844001110c006442000e10400355100160fc00b43e00024d400dcae0045260010c9700435bc00353f000417c00d8b4000217000208700081a0004c5900152740018e600032e400049a00032140008570009234002036000c158004476000823000185400055f00030f8000519800117f0003194000475
  | 12 => 0x186400141440018b7000a11c0030460001228000443000a108001c41000254400083f00110f800243d00072b8004498001625c001493000413800183a000624400456f0001254001d3200024e000108700041a00008ea00012400011b700013800004710002294000ce600022e400049a00012140004f4000123400107800020dc000c5600015fc0004c700031940014830003208000808
  | 13 => 0x7c64003612000dcb7000211c00ec42002010400d83f00200f800f03d003c2b800add800284f00009c1000265c00049000051c40004f500012e000186d
  | 14 => 0x4019001005100a01200100b7005011c033c460050114000c8a008310c01004200063ac01004000400fc01003e00a00f40100ae003025401353f006976c00cd3c00031b4004075
  | 15 => 0xe19001104800122dc00d0470026118002c4500571080004eb00610fc00f83e00330f40034ae00086d400addc000b70c013d3c002865c0028b30006454006887000f1a00009b700023800050b0000b1e000183700055f00018f8000419c00086600041b4000475
  | _ => 0
private def hardBlobB28 : ℕ → ℕ
  | 0 => 0x20510001120002447000118c0018450008228002443000610800044100080fc000c3e0009260002497000970000153f00033ec00048e00012e400043900010e0000885000112c00085700012340004670001198000452
  | 1 => 0x26019000344801432dc003447013a11803b442018410403c43f01bc0f802e83d00962b801a098006425c02c45f0173704030997005171000645d000d1700094b9000c12c002cf4000e234001cb0000c0d4007c6d00041d4002cc6
  | 2 => 0x15464007e12000dcb7009511c006446009011400c0a9008010400b4b600590f801ec3d00372b8013ddd009f65c0011da000138400087100011c000107c00021bc0004dc000116000108d00012c0001067000a1480030c700041b4002475
  | 3 => 0x34510002120007047000b1180058450003410003844000810c005842000a104003840000e0fc00543e00064d400050600013780025110011778001d43001342000114e00043a800049d00021e40008ab000226c00146f000228800084b0003128000cf40003234000836000215800085300041b800086600010d40004c6
  | 4 => 0x3d480020144007448006311c001063005011400a9040022110002503000410c014442002b104007840002e0fc01203e000f408003d0100442ec003d0e002a41c00350d001718400554c000638000187100041c0000c7c000c2ac0030a500091bc0020850001288001c360002158000d7c000d19800317f0008194000c350004318000808
  | 5 => 0x15c64006014401d447000911801e0450030410016444000d40c003443006910800b041003c10001803f005e0f800790200094040064610019724002cbb006142400710700133f40018e1000f380002071000a294000838000312c00045800020dc0008f8001419c0018c700060d400106d0006318000c08
  | 6 => 0x2d1900130510002120003c47002d118001c74000241000a044002a40c000c43001d108004041000310000403f00430f800403d00104080041d50010448009cd2003741c00694a000921c000cea0009240002459000f27400409c00012e4001085000315c003cb0000f1e000103600092bc000ce5000c14c000c6e00065f00018f8000c19c001052000431c000475
  | 7 => 0x4451001712000ac470030114005904002111000650300023c8006442003310400b84000060fc00303e00190f400546100073480098bb001543c006d430011514002547000521c00289d000d380001c7100011c000187c00082ac001ca5000728c0024b900050e0001c85000528800204b000715c001c36000415800105400081b800217c00033e0001867000619800217f
  | 8 => 0xdc190054c51000212002904700ae118006445001a428000843003310801c841002d100011c3f00960f8031c3d005a408048101004642403454e00151ac00a50600ce3480008e7003838400f487003d1a00058ea000624000045b00073800038a5000d2e400109a00292c000c87800153a400a45600141d8001c67000419800246d0004318002008
  | 9 => 0x2ac64000d12000d847000e11800d045000a410024442003c10402543f00ad0f800203d00404080151c9002941c01b9ce000121c003c7100011c00014a4000116000045700043e0004467000331c000c35000b1b4000cc6
  | 10 => 0xda190049451001f1200054470051118009c450018410008844001840c00e843006310801f84100fe10000043f00c80f802343d004941c0235090075724016545005e530002cea000516c00285a001b1f000b8ab0021294003940000f2c400bca4002f28c00183800040d800185600051d800717f002f31c00d865002320c008c8200051d4001808
  | 11 => 0x3864001014400284700051180030450009410002044000540c001c42000810400044000040fc002c3e00040f40010fd000e41c00154700044440024610009534001869000338400106800033a8000c9d00036dc0008e000011c400087000012940004e600012e400083700040d800105600011d8000c6e00025f00008660002148000c65000320c000408
  | 12 => 0x23c64002f120015c4700be118001c450005410009842006210400803f00df0f800d03d00174080115c7008441c00e1c900e36cc0089cb001b45400e4e1003821c006068000b6dc00107100021c000287c002529000183800191dc006c3700390d8003c56000b1d800597c000c5fc0054c7001919400688300031b4000875
  | 13 => 0x61900014510013120001c4700181180024450008410002044000840c005c430009108005441001610000143e001c0f4003946000541c007545000753000154700036dc000ce000051c40008700003294000439000361400097c0005198001465000420c000875
  | 14 => 0x2e190009448000822c01044600081d0007d04000110801084100010fc00b83e00250f4006d02001072c00d9b300036d00051c800041b4000c75
  | 15 => 0x1144001c4800042dc00344700071180020450002428001044000640c002c43000e108000c410003100002c3f00010f800403d0003260000c970003548001102000840400111c00032b000196d000a3e40011df001246800114e000217400086900051a0000c900003168000c9d00010e4000438000221400084a000215c000cf4000523400083600031580004e5000314c00146e00023e00004670001198000452
  | _ => 0
private def hardBlobB29 : ℕ → ℕ
  | 0 => 0x49480024144012848000b2dc007c47003f118001074000741000608a000440c00e0430010108004841001810000583f00100f801103d00062b8010c98004825c00f1520010408001d0100084700030fd000378000fd1a000856400196c00352b4003069001321c003c68000b3a800109000131f40004e0000923800049a000a3d000388d000d1e0000877000e0d80014af000123000043500011b40008c6
  | 1 => 0x745100391200028b7002411c00cc46000c114001d04002b110008d030009108000441000210000043f001d0f801043d000e2b8003c98000f25c003d52000b408002d01000b470003de4000878c00b8a00022788004cfb0006538002de100041a40028e1000b21c003890000e16400609d0009270000485000115c0018f40010234003078000b1dc0048760001230000c5300011d4000808
  | 2 => 0x2464003b14400404800042dc011847001911800d4450006428003c8a000f460003c4300022a400e04100421000004b6001b0f800383d00042b8012c98004b25c002902000440400111c004b2e8003cf900092f800f9cf00023a800089000015000004b1000a2380024b9000d1bc0020dc000928800244b000e160002cf400072340038e5000519c002852000a31c00046d
  | 3 => 0x3190004c4800042dc0040470009118002904000810800344100040fc00683e00100f4002cae0015408003d1c0005744002de700077980005e500067040029c4000f65c0004b20003454000ce1000821c000c68000138000047100011c00004b900013d00018b000021e0000877000315800097f000131c000c65000120c00046d
  | 4 => 0x5c64001414400a44800142dc000447003f1180004450001410006844001a40c005843000f2a400a441001e100003cb600170f800a43d00142b8003c98000f25c003d52000d4080019010006470003cb50025280006de8000177c00047100021c000107c000219800145200011b4001075
  | 5 => 0x21864006b12000e8b7002922c02c84600341d001b104003510801f441002e0fc02403e00710f400e8ae0065260013c970042548010d0200154700109e900527480201c400012e400049a00021bc000c85000a1b4001c75
  | 6 => 0x864001714400f448000711c006446000b1140025040007110002503001710c00a842002c10401104000050fc01143e001b0f400b0bb001c420005dc9001e530007945000427400089c000d6dc0034e000081c00038ab000a6d80018b1000c3d800086f0002370000858000115800047600045f00020f8000c5fc0030c70012194000875
  | 7 => 0xc3190050851002212000f047002f11800f0450010410005044000c40c00784300d4108012441000410003e83f00bf0f8004502000740402c509002d53800a508005753401590d005551c00085b00236dc00d0e0002d1c40059b6000f50000e88e00060e0002485000915c004436000215800757c00223e000d867002714800a8c700010d400086d00021d4000cc6
  | 8 => 0x1e864003312001f446000211402e504006210802144100660fc02d03e000e4d4011102003d7a8001dd6007b720009db300225d0000869000321c000c6800042e400048d00020d8001835000a1b40018c6
  | 9 => 0x1e190007851003d12000444700381180054450015410004444001540c00e04300511080010eb000454401483f00270f800bc3d001a408006901001a7ac009cbb005243400794c00086dc0030e000051f00030a500065000038b100030e400183800065f00038f8001119c00117f000d31c001075
  | 10 => 0xb864002a12000ec460026410004042002d10400403f002e0f800a83d001b408004dcc001372000097b00065d000bdb300041b4000c75
  | 11 => 0x35190009c510083120032847007511803344500d811001d44300a210801e441007910002883f00320f8020c3d006222400995c00140d4001c75001431801d0d0
  | 12 => 0x3986400e6144003048009311c021446009f114024c44008410c027842003c10400f44000ab0fc03683e00024d4006089002617802a83a0001168000855000e0d40030750010318005828
  | 13 => 0x5190004c51002312000484700401180098450025110006443002c108006c410022100005c3f002a0f8005c72002134800683b001a22400345f002b1cc000d2900081a800205d000a1700011b700062ac0018a5000623800288600061bc00244b000e128000c5600081d800248c00051b80038660002148000c35
  | 14 => 0x1d480028144008848004b11c000446003c114007444000610c0160420014104003c4000370fc012c3e000757c0060d10020188010c3b00091fc007c3a00011a8000db7000838000207100041c000047c000f2ac0030a500050e40010380006218002085000c1600010f8000719c002c52001331c00083500011b40008c6
  | 15 => 0x5c640020144001c48002611c001846002b114008044000610c008842000b10400304000240fc005c3e0007184002062000334c00745e000a138003c730001174000c700005294000cb1000129000083900020e0000458000219c000c66000114800083500011b40008c6
  | _ => 0
private def hardBlobB30 : ℕ → ℕ
  | 0 => 0x121900040470010114002842000a10400283f00120f80005bb00105ec0005b400040e80005b500055d000043500011b40004c6
  | 1 => 0x9c464026414427f04803d611c18a446048e1140f9044063710c0544a9073a1041cb04000a72d80b983e08250f404d862002257c04b07306f9224003838004e0d402c475005f318033c28
  | 2 => 0x1019000cc51000d11c00d04600011d000a044000e10800c041002610000083f00240f8001c3d002a1ac0050d2000818800743a00061cc00988900021a8000c6900091a00028ea000116c00047c00071e4001c9b00073d8002038000d21800246f000621400184b000912800208d00021e000205600062bc001855000c23000108400041b80010660001148001c65
  | 3 => 0xac640044144000448001011c009846001d114001844001110c006c42001310400dc4000290fc00403e000f34c005872000c1840041b8001322400503a001a13800343b0007174001c87000838000247100041c0002cab000b2940015b6000828c000485000928800184b000c128001058000815c001c8c00081b800057c00033e00034670008198001c52
  | 4 => 0x14c64012f144014048001311c03cc4600db108014441007b10002603f00f80f800c08900176e0017862004e1cc01143b00061fc00c86100c91ac00106a0025380004c71000b1c00108a500162680054a2001612c008926002816000a057001b198005052002a194003c8300081b40010c6
  | 5 => 0x37190004848000f11c001046000f11400b042001510400b03f00150f800c83d001634c00a84e00063b00029b500035ec00087000032c40005260001160000c66000219400043500041b40004c6
  | 6 => 0x3a19000bc51010612000d44700bb118012445004011002ec4300791080130eb004c544024c3f00480f803283d00211cc025c7e005818800043500171d40010c6
  | 7 => 0xa464002b144012848005411c005846004211400a044006c10c0074a9003910400d84000252d800ec3e00520f400f8e7000f344005c3a0014494001088003222400085c00061a4001cb3000324000305b00041f4003c9d00021f000106f000449800105700082340034b0000b1e0000884000614c00146e000819c000c660002148001475
  | 8 => 0x74190026851002512002b0470081114023c440017108019441000f10000843f009f0f800ac3d00303440130d2001039c015c6100321fc006d2f001922402203a001c2cc001515002121c00a068001a3a8001c9000332740065b700121c400187000061f00024a5001929000248e00052e400089a00063d000688d000f0dc006836001a15800248c000f1b8008867001819800617f001b20c002008
  | 9 => 0x51190041c5100861200114470060118005445006c108007041003810001e43f00810f801e43d003b35801a47f00390e8012c6200311ac0058d3001d4bc005ce70040348005c5d001838400a88700133a800648f00146dc00b8a5001f2c400aca4001b2e400289a00100e400208600071bc0030dc00084980028f400122c0003878000a158004052001c31c007865001920c00086d
  | 10 => 0xad190006848001311c00204600e0108025c4100cd0fc02703e00510f40054ec00241380129ec005234c0035b400055ec00157400021a0001cea0007240002c7100061c00008b900022680008380002218000885000228800085800013e000386d
  | 11 => 0x74640013144012848001111c0144460016114006c44005110c00d03e002e0f400205f002337400ac8800081d4001828
  | 12 => 0xd0640035144012048006e11c004c460068114004044007c10c002442000c104005c3f002b0f801243d001017800585f00063740091b9005d39c001d2f000721c0010ea001516c00309d00056dc00087100031f0000940000529000089a000112c00084a00082c000287800021dc00085300021b80014f8000819c0010660007148001875
  | 13 => 0x2d190013451002c120009047000611800c44500041100010f20012108007c41002910000a83f00340f800285f00170e800743b0018188004cce00271840029b80008170003c6900063840020ea00096dc00107c00022c40028a400122380010e6000228800104b000149800088d00060dc0028360006158000caf00073e0003467000719800086d
  | 14 => 0x1a19000b048001911c005c45000710800ec4100090fc00743e002a0f40004d800050e80061d8000635c0014d500135d00058cf000138400048700021c40004a400012c0000c67000219800048300041b4000475
  | 15 => 0x31900024510013120002047001b1180018450007110005843000b108002ceb000b544002c3f00050f8004c3d00086e40014cf000b18800049c00021d4000c28
  | _ => 0
private def hardBlobB31 : ℕ → ℕ
  | 0 => 0x3d064011e14404d848008711c067c460071114030844018310c078c4200d410400255101e90fc04283e01300f40241b900f933c043c62003716800949c00121340010e000091c4003ca3001223800586d001c1d40204c1
  | 1 => 0x190190069448039b11c00b846039b114029442021c10402943f01900f806943d00195ec0b2174002a128009c6d002a1d4023028
  | 2 => 0x78640026120002c470050118002c450001108009c4100010fc00643e002b0f40015bb000234c0028d7003f6cc0025b400022cc00047800021b4001475
  | 3 => 0x6a19000105100a8120001cb7009811c00d84600dd11403f844001910c027842001c10002d43f00d60f800813500e32b8012498006425c0260a800054c80021ed00264c4006c4e00234d003b89100181a8009c5d003817000ac69002f1680060f00024274005486001012c003c4a000449800505800013d000ec8d00042c00040e50014230002084001c1b800143500021d40028c6
  | 4 => 0x8190001451000c1200048470007118006445001b110002c430011108001441000710000343f00110f80054ae0007260001c9700075b00040a800024d0001936001224400083a00034a400106a0005174000c69000321c0008f000041f40005b7000115c0010f40004158000caf000214c000c6e00035f000046700010d40004c6
  | 5 => 0x5451005912001f8b7004611c0058460033114012844000f10c015c420033104006840004e0fc00983e004e0f401f8ae002a260008c9700164c80081db000d1cc00249f005d1fc00543a00072d00011150001384002ce0000a1c4000c7c000e29400114000071e0000c77000f19c00346600075fc00143500041b40010c6
  | 6 => 0x2519000985100ba12000b0b7001a11c026846001a114006044009910c003c42000510400144000050fc00903e00c50f40090ae0013260000c9700155b00124f900014c40008a6008a4e8000868000f16800145900010e000044b000112800388d00081d800045300011b80004f800010d4003075
  | 7 => 0x119000185100071200054470005118005c450006228004843000d108000441000a10000203f000a0f800083d000b2b8002498000925c00189500103dc000d3b000b244000d3800094f8000c5d0004170000487000116c0008ab00023d8000c9a00020e4000ca20003498000c58000415c000878000215800107600012bc000c5300051b800097f000131c000465
  | 8 => 0x450640183144005848005011c008c46004d114010444000e10c04a442006f10403904001180fc045c3e00270f402749800c325c0180fa00404e0015532003524c00989200dd27c00447f00163840074e000391c4004070003e294003db6001628c00089a000121800084b000149800105800073a4001c3700042100068f8002119c00a052003a31c001435000b1b40014c6
  | 9 => 0x17c1064079a1209808b7028911d0784460289114c5a4423eb6104c5a43f64b80f807983d2bb52b888d498223525c16cdee14e70e8cfc5c103cd0d416cc6d03cd318655849
  | 10 => 0x3319000ac5100f612000ccb7003311c032446003d11400f04400c910c01f04200623ac018951008c0fc03143e004a0f40314ae000d260006097009b24401c13200013e000587500013180020c1
  | 11 => 0x4c64001814402284800182dc010447005b11800d045000f110021c4300200f802283d00282b800b09500244e800cd3b003e2780024b3000a3a8000c90001c16800389c00042340038b000101e0002075
  | 12 => 0x4064004e144004c48000d2dc002c47003e1180010450001228007043000210801684100471000050b600180f800a43d000d2b800c0a1000f3dc0050a000094c800f93d00094e000105c000221c00047100051c000247c000b2940028b900090e4002438000b218002c6f000c21400284b00073d00010b000010d800107600011b8001066000b5fc000875
  | 13 => 0x386400051200014b7001b11c007045001510800344100150fc00343e00050f40014ae001576800758d0003704001d97000576c0008870004268001038000421800106f000428800104a00044980004f4000339400046d
  | 14 => 0xb864005514400b848000b2dc003c470037118004c45000c110009043003310800ac41001b10001243f002b0f800603d0001598005092000324c008c9f00344c8008ddb00274e0000868000b6dc003ce0000c1c400448e00010e000043600075f00028f8001519c00406600011b4001075
  | 15 => 0x3464000d1200018b7001311c00086300131140004a900121040004b6000d0f800343d00052b80019dd001565c00053c00011b4000475
  | _ => 0
private def hardBlobB32 : ℕ → ℕ
  | 0 => 0xa6464029914400b04802992dc06f04701c011806f44501bc11007144301d310801d041006f100075c3f02bf0f80af4ae012126004949700334c400a16b000b4e808843a00051a000205b00030e000106f000c214000856000c1b800557c00153e0000466000114800046500230d4009c750023318026c49
  | 1 => 0x614400044800022dc00104700071180008450005110000c420001104000c4000040fc000c3e00032b8000c98000325c0009ef00014c80018a0000124c00053600030e800093a000221c000868000123800048600011bc00044b000112800052600013d000085600011b8000466
  | 2 => 0x2c64001314400e448000d2dc0020470034118002045000122800cc430002108000441000110000083f000c0f800ec3d00082b8001c98000125c00156c001c3e400a53a00014e00008870001164001c9d00032340010b00002158001075
  | 3 => 0x1f464002f14403384800342dc014c4700ba11800e84500781100248430048108016c41003310001203f01510f800503d00ee2b800a098002825c01d4f700c4280002c4e00c624401185d003b1700028b2001a384006887003816c00b07d000a29400088600021280060f400382340074b0000a1dc0068360001394000d7c00033e000105200030d400186d00051d4000cc6
  | 4 => 0x9d0640016120054cb7011a118001c4500e010806d04100e40fc09b43e00110f40554ae00fc26003e89700b80e8031d8d00a27c004d9c4001817400308700021f000309a000d218001836000d15800287600080d400846d00051d40020c6
  | 5 => 0x17190005c51002c120004cb7002411c0064460024114006844001310c002442000e10400144000060fc005c3e002f0f4004cae000f260004097000f2d4008ca8001e7c400053800011c400107c0001294000940000219800117f00011b4001075
  | 6 => 0x6186401261200294b7009311c03bc46007511409e44201f01040a303f01a40f8044c3d00992b804a498014425c02c9f200c576c03453c000476800186800113a8008890000d1f000114000042c4000838001e1b4003c7500033180470c1
  | 7 => 0xa464002a144010847000211800fc45001c410011c44002440c007042001410400404000130fc00d43e000b41800186b0022184002943001742000394e002b41c002c69000638400406800073a8001c90000d16c001c59000c1f400183900060e00005260001160000c57000f2c0003c76000a2bc0018550003230001484000514c0004670001198000835
  | 8 => 0x3c51003412000804700201180098450008110004118002310c007c42000610000a43f00240f8002d060009378007d11000d51c00a908001a3f400290700094a400405d0008384002c87000b3a8001c5a000d1f400109d00036dc0004e000022ac0008a5000621800106f000812c001c4a000249800345600071d800145300081b80014670002198000852
  | 9 => 0x31480001204008c48002111c001c4600251140025040018110002503000310c0090420006104003440001f0fc00085000190f40025020004404000d06000518400210d0003724003908002151800045d00013840010e000041c40008700005294000c4b0003128000458000319c000452000331c00083500011b40004c6
  | 10 => 0x10c64001414409884800b111c06244600de11402f10400df11002f10301c210c03ec42003954404183f01960f803543d007840801e1010078438060508001353001c10d0083514000c5b00102740041b7001038000407100091f000254000090e000288500061d800417c002019c002866000914800243500261d40024c6
  | 11 => 0x3a1900048510002120011844001f40c0080420022104000c40003c0fc007c3e0003444007cd2002251c00690f001f42400285b000a1680020f0000a2700021b7000c1c400287c000a5000038a40004210002453000a1b800257c000a3e00028670011198004052
  | 12 => 0xe7190043051003112001a047002f118022045002a410010844001240c00384300d51080014eb001d10005883f006b0f801710f00c942401914700784340059150005384000c87002138000847100161f0010940002128c00ac8e0003268000c3900022180014a20001498005ce900080dc000c36001c3e0007067003e19800c05200060d40020c6
  | 13 => 0x1819000d048001410800f04100090fc01203e000f0f400610200307cc00914d000238000187100031c000146d
  | 14 => 0x1319000445100471200044470047118004045001d410004c44001d40c011c430007108001c410007100001c3f00140f8011c3d0007408001d01002b43400ad4300071d4001d42
  | 15 => 0x164640055144005848006311c0034460057114016504001a110001503006910c0030420017104001c4000012d801943e00230f4004d09003e41c000d0600031c80130e700067d0001d47000821c0020ea001716c00385a00021340019b7000638000107000042ac00044b000112800048d00082c0002478000114c00046e0005198003865000120c001475
  | _ => 0
private def hardBlobB33 : ℕ → ℕ
  | 0 => 0xf4640051144000c48001211c0090460005114000504001f110007d03001210c002042003a10400ac4000080fc00b43e00200f40029020004404009909001d538000c7200014180084d2001b5140011f4000f53000105d000138400208700051a0002d39000b2740025b7000938000047000041f00020a500082c400044b0001128000d26000316000085700080d8001456000114c00157c00093e000346700061480034c700011b4000475
  | 1 => 0x4e190004c48006411c001863004e1140175040015108008041001a0fc018c3e000e0f4008902001771c00ad07000372c00450000575d000145d00072cc000cb20012384004487000d38000047100013d00048b000033a4001c37000315800057c000c3e000186600015fc001c6500021b4000875
  | 2 => 0xc4640028144008448001211c0168460016114008504001b110008503005a10c00e44200393ac00e55100390fc002c3e00430f4008d4e0039434002075
  | 3 => 0x46190019c5100211200038470045118005c450017410003c44001240c00c8430053108004ceb002310001a83f003c0f800283d0029424005107002372400714c003b43400105c00011a40041b700011c00030a5000c2c40030a400011580040f8001119c0038660007208001475
  | 4 => 0xb064002c12000ec47000d11800ec45005b410004442002f10400443f002c0f800b03d001c4080045cc001072000ed7400041b4001075
  | 5 => 0x419000188100531200098b7003611c000846005c11400d104003b11000c903000310c00d842000f10400304000400fc00783e000a0f401b8ae00172600040970008548001902000240400091c000d2f800a4a8002c51801015600051a800145d000217000506900052cc00287d0012274001db7000538000087100012ac0004a5000b0e4000486000221400244b00012e000188d0005158000484000714c00106e000119c000c6600030d40004750001318000408
  | 6 => 0xe064004d144000448002d2dc012c47000c118010045003e410004c44000540c00a043001e108005041001b10000783f00190f800ac3d002726000a897000a5480069020011404001d71000c7d4001d1b003453800295600092d4002519003525400246a000f17400052d000b4540034e1001121c001090000c4e400307d00036dc0004e0000629400043900010e00010b800093d00038b0000c15800083500011b40008c6
  | 7 => 0x251900088510019120000cb7000811c0070460007114000d04000b110000503001e10c007042000710400144000250fc00d83d00292b8001102000440400a51c00047d80098bc001f3e400895700102f80008e1000b21c000c6800081f400209d0008270001c4d00076dc00187c00065000024b1000a290000485000212c00084a00063d000188d00050d800105600011d8002884000a14c00186e00025f0000cf8000519c00306600115fc000475
  | 8 => 0xc064005a144009cb7001411c008446000b1140125040013228004d03002710c00b4420017104003c40002f0fc005c3e00200f40014ae00202600080970013548003102000540400151c00207e0004df7001d25400351a0022538006d5700091740008b3000221c00106800034e400285b000138000054000032c400388e00060e4001c38000a1bc002885000a12800285700063d000148d00040d80010560001394002cf80001198000852000819400046d
  | 9 => 0x1d190003c48000b2dc01b847000211801b045001d410014842000e10401443f001f0f800403d000b2b8000898000525c0005520013408001d1c00377e80069d1005a7e4008197000f268003c3800101bc003c4b001049800405700021b4000475
  | 10 => 0x3a19001845100013cc011cb7002011c018846002e410001c8a002e40c013c430015108008c4100351000018b6001e0f801583d00082b800f14e00197dc0029fc00457ec0049cf000221c00246800133a80015b70002380001c7100071c00030a500016d800046f000149800045700022340028b00005158002467000319800217f000a20c001075
  | 11 => 0x9064000a1200020b7000911c00384600061140019040021108003041001f0fc00843e00110f40038ae001c260007097001c54800590200064700011ff00067f8004955001c3e80031fd000265c0004e1000121c00046800016dc0008e000051c400047000023e0001c67000431c00048200021b4000475
  | 12 => 0x1464018412005d047009a11806a845008c41005e444005540c018c43015d108022c4100c110005303f01640f8026502008740403a8bb0054424009cfd00ab420002c6900242cc0008870009484006941002a6dc0038e000071c400047000132940084e9000f0dc00143600011580094f8001b19c006c3500041b4000875001c31801f034
  | 13 => 0x9190001851005f12000384700321180050450017410004444001740c00f443005a1080028eb001554400c43f005c0f800bc3d002a2ec00c108004943400414c00011700025b7000938000207100081c000207c00083d800208e00092140004a2000216000057c000a5fc0028c70018194001475
  | 14 => 0x2851003b120008c4700041180084450017410006844001740c001043001e1080094410026100007c3f001c0f8007c3d002d40800a5010027438001509001b4200009c90016184008545000e51c000c5d0003170000ce1000921c000d39000d16c0029b7000a1c4000c7000061f00028a5000b29000088600042140004a2000212c000c4a00031600020360003158001084000e19c003066000814800248300011b4000475
  | 15 => 0x1f190001448000522c00584600081d0007d04001810800384100180fc00883e00050f400590200097fc0031cc0007724006dc800075d00008ea0001240000c7100035000004a40003268000c3900030e0000d260003160000c57000319c000cc7000120c00086d
  | _ => 0
private def hardBlobB34 : ℕ → ℕ
  | 0 => 0x8190000c510043120003047003a118004c450014410004844001440c00e44300651080030eb000b54401683f00420f800383d001b4200094bb005343400654c00013a8002db7000d380003071000b1c0002ca500046d80004dc000b5f00030f8001219c001452000d31c001075
  | 1 => 0x2e19000a848004211c001c630042114010904001010800b44100100fc00b83e002a0f4006d020013730004dce00025ec00d17400041b4000c75
  | 2 => 0x9046005e114004c43000410400bc4000410fc01243e00250f400357900195f40088d100281840005750009324007d86003c8000014b900092880030f400092340020b0000a3e0000866000831c00508300011d40014c6
  | 3 => 0x4118006445001a104006040000a0fc002c3e00060f4005cc90009184000d7a000b5e4005d8000020e00008dc000528800084b000319c001c660004148000c65000320c0004c6
  | 4 => 0x10c4600ac11401684100a50fc026c3e00374d4001d81002d610023ccc005030c00157300051b4003cc6
  | 5 => 0x3f11800e045004810c0038eb004810002343f00490f8006c3d001d80000e190001880801217d000d5d400418300043240004cd00010e4000c380001158000476000e80400517c000f3e0002c660003148002cc700041d4000cc6
  | 6 => 0x1e84600db114002443006a10401004000250fc01043e008c0f401057900555e8024861004680c00d572003c30800b586007e8000070e600180e4005c380019370008ca20004128003cb800262c00030370026158009876000e198002cc7000d19400788300011d40008c6
  | 7 => 0x12c118002c74011210400f43f00680f8014c3d00275d0010cc5007030803f981005b3280164c900090e0005d0c001c3700044a2000f12c00e0f5000d2e0000856000e5f000f066001d1480094c7001919400388200011b40020c6
  | 8 => 0xa2c460135114046c43020a10407884000662d803b43e01f30f4040a0300225f405c0c200223bc002d85000b19800885200091b400c475000931802dcc0
  | 9 => 0x40118007c45003410c014c410005100005c3f00660f400217700375e4005986000d8100030c5004e80c002972000d3080004b900060e400203800034300008b000021e0002201000d5f00040f8000d19c002c660002148001475
  | 10 => 0x27118004445004e10400703e00100f400c981000b310006cc9000130c0074c200105d4002cc500203300014ed00053340014e6000a2e400349a00070e40018f500062e00010e900090dc0008360002158003076000414800257f000b31c002865000220c000882
  | 11 => 0x39c46005d11401d443001d104006c40003f0f803583d00231840048c2005860c01e60300045f400245200011b4005c75
  | 12 => 0x2c4600fe11401444100230fc02383e011f0f4009d81004332801c18200fe5d0016d750059310008205000d3340008e6001812c003cf40011234005c7800090dc007056000e198003852001931c009465003c20c00748200011b4002075
  | 13 => 0x3c1180044450025104002cb6000e0f800cc3d000a328001174000660400b0c50014308000d7200021580008f8000319c00048300011b4001075
  | 14 => 0x583e11a5664451b8610d6f804147bb10295a43fae6e0f80ed5356a262ba2aa0973cd05e40691918fe9800024c38003b3d009688d073a1e076ec7707a40d80f5cf800275fc0230c709fc20c5a008202721b40758750e593194374c0
  | 15 => 0x5d118039c45003f10403583f000714000903d001b2b801d497002364801a9820067818005993000119400208200011b4005cc6
  | _ => 0
private def hardBlobB35 : ℕ → ℕ
  | 0 => 0x6118006845000a10c002841001010000043f00090f800283d00062b8000497000f2a0003d3700065d800198a000a5f800299600062e40005850002430000cdc000412c00084a00022e00010f4000623400087800011dc000c56000280400057c0001198000a07
  | 1 => 0x8446004011400704100540fc000c3e005c0f401a4ae004925c002196003762c005a08005a64c005cc4000d30c000839000237000048d00061e000207700030d8002d7c000881c00357f001031c00346500022080014c6
  | 2 => 0x2a0904658d11162aa043bf0110627ec4022fc2d96d343ea1930f51eecae1b8625c06920a3cd06546d5a09749365800ece6025a2e449a439128b3bc1e910c00930d8009d7c008c3e00f5c6709fc1985a005202721b439647501d63194374c0
  | 3 => 0x36046005911402684100560fc00d83e005b0f40100ae000925c01058b0055630024992004681800d573003c30c00b58e007e658003ccd00263980098b9002626800303900171dc0060360019158008c76001c2bc0010e5001e5fc0034c7000b19400388300021d40004c6
  | 4 => 0x1418c016045002210400583f00620f800643d00482b800698d004e65c00898b00463100038b000061e000147700052bc00597c000181c00317f000531c002065000b208000c75
  | 5 => 0x1351180a004500ed10407cc3f01ae0f80920ae011b25c022193009d81805c0c3000b1e00088e9000b20c00888200091b4002475003131802dcc0
  | 6 => 0xdc46004011400a44100500fc01a83d00582b8013497001d66800e18b0018628012193000d3280040c3000431000049a00012880004b800031dc000436000b3e0005066000e81c003cc7000b20c000c8200031d40010c6
  | 7 => 0x6c11800d845002810400803e00790f40038ae005b25c01120b00276340018ca00155cc00518e0022658007209000239800049a000237000208d00112c0001078001781c00257f000731c000c6500071d40008c6
  | 8 => 0x39118001c45004f410019041004d10000083f003a0f800283d004a68c01217a003568400289a00150e4002438000412c0020e900080dc002a0700135fc0020c700021940008c6
  | 9 => 0x31c4601f211403010400a0104069c3f008914009a03d00a740803bd9f000166c06e1a000022340024b000161e000d877000680400bd7c00041b40004750026318021c34
  | 10 => 0x17c11803fc4500cd41002ad03019b10c01584103b21000f683f003114010343d039e6940415b1037b688001c9a00410e4018038000c2e00004f400071e000605600191d801b601006d5f002f4f8009719c0138660011148008875
  | 11 => 0x101180004450007410001c4100140fc00203e000b0f40025a000076040045af000d6980021a50009670000ccd000139800083900010e00008dc00022880008f400030d80008560003804000d7c00043e0001067000281c00097f
  | 12 => 0x838460092114024904012510c07bc41021710000943f020b0f80b303d00f740802c90101236c404520d003c8300151a20004334005c3800096140004f8000619c005466002f14800246d002b1d401f942
  | 13 => 0x11118000c74001741000244100130fc00543e00014080025a800075d000458100096c400319b00018380021a600032680008dc00022880014f40002234000cb000010dc00043600028040010f8000419c000866000581c000883
  | 14 => 0x8504600c711403010401fb1040028b600a00f805c83d00a740803bdb1000169806e1a900360e00058ef000961400090c002f19800185200041b40098750001318021d42
  | 15 => 0x33c4601d1114033d04020b1040c403f01200f802c03d00a02b8049497020b408018971012367c045210003c6b001520f00042e0005c7700090dc00be0100155f00004c7000619400246d002b31801f834
  | _ => 0
private def hardBlobB36 : ℕ → ℕ
  | 0 => 0x4444601c3114033504035a10407443f03890f8040d3500372b8066c9700ab5480e79a301056700dee0f0001398001d0c00183700064a2000c12801807700410d8001c56005f5f0025cf8006d14801b57f00bd31c0088c6
  | 1 => 0x18d11802904500ad41004544100410fc01603e01bd0f4013cae004f25c013d52009369c01bda501a76a4015838002b61400250c00092c000757c000731c005c8200231d4013cc1
  | 2 => 0x40118027c45003b41000bc4100790fc02743e000a4d400d102004c6700201a100061e0003c7700020d800197c00033e000248200011b4000475000c31800a434
  | 3 => 0x7c46000f11400c1040042104005c3f003b0f8006c3d000640800d9a300206040029740035684009da800033340018b900082680038390002614000c4b00013d000183600011580004760007394001d7c000c198000e07001931c0028650002208000875
  | 4 => 0x2c446004011400ed04008b1040004b6002f0f801c03d00344080131b100806a400089a000f3bc001985000219800405200011b4003075000131800a542
  | 5 => 0x6c64000e1440140470030118017845000322800f043005c10800b441001210001483f00060f801043d003644400f0d100653a0001c5f000228c000c85000a2c0001c36000f1d80030af00050d400086d0006318004008
  | 6 => 0x2451000312000644700121180058450002228003843001a108002441000410000603f00130f800113500121ac0034e7000f7640010dd000417c00207e00031a00004ea00012ac0004f600022e400149a000215c0004b8000123400043600021d800117c000131c000c6500032080004350002318000c08
  | 7 => 0x3514400d8470033118002c42002d10400c84000120fc00d83e00073b0002c62003634400886b00326e00030d200072940004b90006268002839000537000305700183d40030b800073d000060100015f00004f8000919c003866000e148001c08
  | 8 => 0x1212000b8470007118008445001e108003841001e0fc00683e00070f40065bc000d138002c3a00085d00024d30007354001c57000619c001066000281c00106500011b40008c6
  | 9 => 0x4c1900130510018120004447007511800404500361100088430050108002441000510000b83f00140f801cc3d003a34800746b00396ec0009b8001118800cce800052e4000c390008214000ca2000f2c000247800062bc00406e000c3e000046700061d40008c6
  | 10 => 0xf84700141180094450059110017842000a104005c4000380fc00bc3e00160f400604e001f184005c6b000a188004cd3002e7640045b900063980020b900040e4001038000d2140010a200063d000388d00091e0000477000a1580008e5000f1b800220100053e0000c66000431c0028830001318000c08
  | 11 => 0x38640006144001448000722c01004600101d000c044003010c0108420034104005040003f0fc005c3e00080f400d5b9000b1880039b800141ac00c072001c34800048e0009398002cb9000a26800203900080e000388500062e00018f400030d8001456000b39400386e000119c001c66000d14800046d
  | 12 => 0x1b864001b11c01f44600ea10802d84100d50fc01443e004d0f40178d4004634c015c4e001f6f00100d500af6d0002d74001d6cc0028e0001f1c4002c7000031f00030e6000e2e400689a00190e4005438002a2140078f500112e0003cc8000f3a40078e500098040060f8002d198004852001b31c00208300041b40008c6
  | 13 => 0x1464000514401d048003511c01b046000f11400a844005010c0024420048104002c40000e2d801783e00340f400b873001444000643b005733c002dbd0006220004db8000715c00087600068040060f8000b19c00105200065fc004c8300081d4000408
  | 14 => 0x4190001851000a11c0034460010110000c430012108001041000910000483f00080f800203d000d17c00203b000113800146b0009348000cec000734c000c6200036f40005b800021a400046800023a80005b700013340008e600012e400043900032140004dc00012e00008f4000223400087700030d8000c560003150000a0100035f00010f8000319c0008660001148000c08
  | 15 => 0x16190000848001b11c0090460024114002c42003310400343f000d0f800743a002a6d00058d700145d00034ec001733c00052900031a400188700041a00008ea00011f00008b1000a2900014e600060e4000c38000a2140018dc00062880008b800011e000087700050d8001056000e1d8004ce5000d3e0002467000b81c00117f000420c000482
  | _ => 0
private def hardBlobB37 : ℕ → ℕ
  | 0 => 0x34464012f1440b4048012f11c0bd046012f114076843005b1080044eb004d10001b83f01270f80c483d01576e4000d2f00564b001c461004334c0400cf00071c00046110003500000c67000719800445200031b4013075
  | 1 => 0xb464000912001844700491140094420022104006c3f00060f801483d001c17c008c4e00073500048d500405d0005cd3000638400188700041a0001212000c6dc0014e000041c40008ed000233400083900020e0000c8500091e0000c370005158000c7600103e00030670006198001c830007208000c75
  | 2 => 0x5119001bc48003211c023846003311402dc42003110402dc3f004f0f801bc3d003335000f4cf007134c001839000d0e000186d000b1d4009cc1
  | 3 => 0x3219000605100131200054b7000511c01a4460002114009844000d10c018842004610400644000510fc00c43e00430f40040ae0022260008c97004328400e4a000476fc00105f00153ec00045c00011f40024b9000526800108500012e00020f40005158001c76000480400097c000519400143500031b40004750005318003408
  | 4 => 0x6190005c5100132dc008c470001118005845001211000284200013ac00283f00120f8004cae00152600054970015250000cb400100e800105f00064fc00148700091a0000cea000129400054000022e4000c3900022140008dc000312c0008b800033d000188d00010dc000c360001394000c6e
  | 5 => 0x714800591200130b7004d11c0074460044114016c42000e10401a43f001914001403d004c2b8009498002b25c004a1300064d000c5da005876000145c00101c000287c00095000004dc000415c00247700053a4000c3700013e00028670017198003452000420c0010350005318004c49
  | 6 => 0x3190001051000b1200010b7000811c004446000422800504300042a4009441001a1000004b6000b0f800243d00042b8001895000c284001d6c000370c000d32001c4e0000ce600042e4000c9a00030e4001485000243000108d00022c000086e000119c0010660005148000475
  | 7 => 0x1064000314400204800032dc011447000511800e8450016110012c430007108019841005110000083f00100f800303d00032b8000498000325c0058f900144dc00c0f7003d4f400213200124e0002ce6000d2e400309a00090e0003c85000a3700018b800053d0000478000315800147600101b8001866000a148000475
  | 8 => 0x2c19000144800062dc00bc470024118007445003710800cc4100320fc001c3e00400f400f4ae0005260002c9700144f00089dd001676800089300363c4004597002370400087000075000010e600082e400243900084300024a2000e15c0018b8000a3d0000d7c000919c000852000f5fc00146500021b40004c6
  | 9 => 0x1db19008b45103d21200738b701c311c10f84602191140dd04401e310c183442009e3ac143440060d0fc06143e03d20f40738ae047526013009703504f00bc21400024e00014ea005f1f40011b7000338000747100381c002a07c000c26800903900590e004dc6e00013e0002867002319801545200091b4017075000b3180568c1
  | 10 => 0x8619000b04800432dc03f0470056118033045005810802844100b60f802103d00432b803189f00424f001e99700b470c0004e1000621c0045b7002938000d871001861400310c000b3700028a2000912c00505700041e00010e50013804004d7c001c3e0005467000681c00bd7f004731c002c75
  | 11 => 0xa6064042a120080cb701b311c13cc460223114019c4206c710408a03e04910f4080cae024826007989700337c80ae1dd001376812e1db00e51c40004b9000f26800c83900790e0010c6700171b4019c7500053180674c1
  | 12 => 0x122c1908ee44803a22dc80484719b5118835c4525f8108622441293d0fcb5a83e04710f47c4cae1cef2607608971c03854125ddc08867680280b2004321c11a21202c838009221104c350016d0a400350e00058a200831dc180201022e1480c917f03e631c0a386502fb20c09603501881d409d8c609ae30446b449
  | 13 => 0x9464007012000c0b7004811c04f446004d108022441006d0f802f43d00302b80131f200b57740389c4003d65c0109da000a8440011b600025000078e600242e4003c38001e3700094a2003715c006cf400102340048b0003781c00a97f000431c002075
  | 14 => 0x2c86401d312002e0b700cd11c070c4600db114003042020b10402903e01df0f402e0ae00c7260031c9700fe76c01813c015077400307c0005268009438001043000b17f000519400103500041b400947500043180248c1
  | 15 => 0x6851001512000f8470011118007445002741000548a000b460006c43002c108003c41000410000b03f00200f800983d001141400246b002139c006a16001641c00c8e8000c21c00306800013a8002c9000101f400149a00030e4000c380006214001c4a000a3d000408d000c2c0000c36000239400186e00063e00010520002318002008
  | _ => 0
private def hardBlobB38 : ℕ → ℕ
  | 0 => 0x3064001d144005c470002118006445000c41000248a000c460004843000d108000441000154400243f000e0f400154700083f400294e000841c000d4400031ac0038e7000717000106800033a80010a500032e400089a00010e00004a2000215c0004e900020dc0014360005158000c7600032bc000454000319c000466
  | 1 => 0x6c6400043cc01ac47003d11400a904006710800a441005b0fc01443e000f4080129ce001372000161700026d0004d74003673000454e001a7a80008b9000326800183900050e000548500043e0005467000781c00317f00011b4000cc6
  | 2 => 0x41900018510012120005447002f118003845003f410006c43002410800a841003310000383f00320f800483d0005408005dc90002400001a18002753c0030e700071840095d9000242c0095f400022740018e600062e400189a00060e0003085000637000448d00072c000143600051580030e500051b800160100085f000220700045fc0010c700011d4002008
  | 3 => 0x6464000b144002848009d11c03a846004f114008d040072110008d03007210c011442006e10403944000670f8013c3d005040801a501001a41800a0720090778012e18003c514003a16008a7d000da19001453000049000012940004a400174300098dc0027288007c4b001f12800b85700022e00108f4001223400245600261b8000cf8000f19c00aa07001a5fc00086d
  | 4 => 0xc019001b048002e11c0ad846004d1d00cf104022d10804d44101d70fc04e83e00c20f404f90200026d002511202f872008f5cc00915d0003087003a1a00118ea0065240028c71000c2c4000ca4002e398013cb90055268015039005343001585700a02e0003c56003f1d800d4e500113e0010052006631c003c6d
  | 5 => 0xb190003051001512000244700221180010450010410002d03001710c006042000110400984000160fc001c3e00210f400210200084040021c5000943c001a1800017780025f4001b72400294c00031a00009b7000138000049a000243000085700012c000047800035f00014f8000419c0008660002208000875
  | 6 => 0x1e120011047001b118006c45001b410004442004710400283f00470f8001c3d001f41c001d0f00257cc003a1a001572c005174003653400046800016dc0008e000030e400288500026140014b800043d0000c8d00072c0000c37000e0d800220100085f00038f8000e19c002866000581c000875
  | 7 => 0xf7190058848009711c07384600ba11402c5040105108066c4100e20fc03503e01850f403750200d986c07714d00381c400089a00110e400b438000c1b4008c750002318022942
  | 8 => 0xc47001a118004d0400061100038430019108004041000810000443f00050f800243d00012b8002098000b25c0021520002408001501000247000461d000e3e4001d6a00166fc000a1c00052e4000c9a00030e4000838000515c0008b800053d00008b000021e000087600011b80012010001318000808
  | 9 => 0x10190004448003d2dc011c4700311180078450001428006842001110400a83f00380f800b8ae000c260006c970009548000d02001247000f1c7001d7400035ad000370400c5c40008384003c8700191a00030ea00072400008b9000126800105700092e0002cf4000f234001037000a0d80018e5000980400157c0001194000cc6
  | 10 => 0x45100021200004b7000c11c0038460005114002104000e110002443001d108000841000154400683f00070f800103d00012b8003c98000f25c00121f00048780021f8000c7f00045e2000d55c0010e600042e400103900030e00014a2000515c0008f400032340004b000041b80008670003148000d7f
  | 11 => 0x2148000c120001499000c11c002c46000511400050a000b108004441000a0fc00343d00012b8001098000425c0011520009888000dd7000c740000507000388400062000127100029fd000117400046900011a00004e0000150000105700023d0000c8d00010dc00083600051580008e50002804000d7c00053e0000c670003198000c52
  | 12 => 0x6c6400321200024b7003011c0110460019114006504004710400043f00630f400fcae000c88800c8bc003f890003a2300337f40015b7000538000214000012680018380004430001457000780400217c000e3e0003466001b31c001475
  | 13 => 0xb3190029c48019011c02704601ab1140239040145108020841013c0fc051c3e008f408049509001f75c02c1ea003f4b4007915001138400188700011a000a61200366dc0024b1002e3a4004437000a0d800145600105f00038f8000219c005c3500031b4000875001d31801c434
  | 14 => 0x84c6402011440dd448019d11c0e484601f811406150400e7110032903027910c0e444202ef10408a44003a50fc06dc3e03610f408a90201f2404012dc902295340c321600a853001d07d00106dc0094e000241c400d87000721f0003cb9009f0e000a0dc002728800185700160d800e45400073e0004467002519801845200071b4013475000c318072142
  | 15 => 0x2c864013f12005744700de118054045012641001c842016a10402643f00c00f804603d00ba40803ea1a00c15d00045cc00517240010e10001380002471000e1c000747c000e21400990c000b3700028a2000c12c002c4a00055f00020f80019198013052000d31c000c6d001c1d4025d42
  | _ => 0
private def hardBlobB39 : ℕ → ℕ
  | 0 => 0x10064009112000e44700a1118011445003b41001b042002910402203f00340f801d03d003e40801461a0083724001039000a0e000385200021b4003075000131800b142
  | 1 => 0x3190002051000312001a047001611801a0450062110004043005d108005c41001d10001743f00020f8000c3d000b344001861000647c001c8800090d40004e2000931800d0d0
  | 2 => 0xa0190028051007811c018846008011401e044006210c02a042003210400c44000b00fc02603e00084d400347e002622000cc5e00780e800b92e00010e000303500081d40034c6
  | 3 => 0x1520004851003e1200018470027118006c450015110008c43002c108008c41002410000b03f00230f800183d000f34c00486b001c44400787f001622400e07300064a400186a000b17400305c00018480011b700033800020a50008238001c9a000a0e400203800022140014570007158001c7600032bc00148c000619c0014660005148000c35
  | 4 => 0x80640059144001848003911c000446002f11400c042001f10400804000350fc00a83e004217800587f001a188006db80013184000c5c000221c000db700081c400107000051f00044a5000d2c4001038000a1bc000c4b000412800205800055f00020f8000a19c005466000a81c0004c6
  | 5 => 0x10464000311c01e046000411400b042003810400a43f00270f8006c3d00151380179b4000e17c002db500133540078cf000a1c0001c7c000c500002cb1000112c001858000415c0038f8000681c00397f000e31c00143500011b4001cc6
  | 6 => 0xf190005051002912000804700131180088450012110003443001b2a400844100231000078b600120f800b83d00121840024d100014bc0010dd00060e8000888002222400109d00010e4000438000112c00044a000216000085700032c00010af000114c00046e00031d4000808
  | 7 => 0xa190010051001412000f847000d118008c45001d110006042000710400443f00410f8005cd100161840050cf000b35800085f001e374003c3a000e1f800286a000821c00206800123a800185a00012ac002ca500032e40004dc0004288000c4b0005160001457000b234001cb000070d8001caf000439400106e00085f0003cf80004198001052000731c000c82
  | 8 => 0x2319001b8510004120012c47003c114006042002810400a04000320fc00703e00070e800585f004a344005c8800156e40025b80007174000c9000023800011b600025000018a400142380020b900030e400103800011bc003085000712c002c570003158001601000b3e00024670007198002052000720c0008c6
  | 9 => 0xd464000912000ac47000811800a0450035108018041003a0fc00883e001a0f4004cd3001a35c004cd5001f7b000584e00205ec0041b300031a800048700013a800089000081c400087c00086d8000cb10003290001c9a00070e4002485000637000184a000815c000cf5000a2e00024e500073e0003466000581c0020c7000320c00086d
  | 10 => 0x15190006851003a1200044470035118006c45000f1100094430019108001ceb000954400703f003c0f8006c3d00030e80098dd0008178000dca000b3fc001ccf00016e0003862000527000043900020e000043500051d40004c6
  | 11 => 0xac640037144019c48004711c00ec46004d114019844004710c002c42000f10400303f00320f8019c3d003c18400446b002c8940044cf000c37400403a001f6e40010b300011a000409d00031bc000c850006234001c56000b1d800105300061b800397c000319c00245200015fc000c6500081d4001808
  | 12 => 0x10510031120002c470020118004c8a001310c00cc410013100001cb600290f800783d001e1cc00587f00131ac004d11000b1840048cf00011880041bd000c6e0001c6a000e17000246900013840010ea00076dc0014e000032940020e600042e400146f0005214000d0c0003370000ca200022e00014f40007234001cb000041dc001c3600048040020670008198002865000620c001408
  | 13 => 0xc864000c120042c4700ba11400ec42002610401683f00700f40031b5009017c02b974002635c00ecd300044540064e1004121c00546800053a800d0900009848004db70010380004c7100131c0002e110007268001c4b0007128007cf5000b2e00060f400153a400543700230d8008856000a804002d7c002c3e0003c670015198003852
  | 14 => 0x3064001b144011448002611c0114460026114006c44002310c003c3e00450f4004c6100236e4008ccf00081d4001028
  | 15 => 0xca19004d45102af1200ae447015b1180ae44500e211005dc43002c10800c041000e10000a43f00ca0f80ac83d01566e407f461000633c000c5a0003380000c7100081c000447c00032940004cd00010e0000c67000819800445200031b4012875
  | _ => 0
private def hardBlobB40 : ℕ → ℕ
  | 0 => 0x31464004712000e0470138118017042003a104018c3f00fd0f800fc3d00550e80188d6001d3500129b4003f34c0385b30014384004c8700291a0005612002a6dc0030e000101c400144b0018234001cb000081e00020370019158005601001c3e00064670019198006607002a20c003075
  | 1 => 0x519000105100111200014470019118001445000c1100030430001104001c3e000e0f40040d200021ac00047f000445000045f00033a0000875
  | 2 => 0x10f19005dc4800aa11c08c84600af114010c42029f104010c3f010a0f805dc3d00a735c09c8cf00150e000546d00251d40204c1
  | 3 => 0x1051000b120000cb7000d11c0038460005114001444000f10c0034420008104001840000d0fc00443e00040f4003cae000826000249700034e0003cf90004248000d34000717c00449100011a400206800023a800049000061680010f0000226800043900011bc00045800023d000148d00042c00008e500021b8000a0100025f000046700021940004350001318000408
  | 4 => 0x3714400544800012dc018c47000811801344500171100010430054108003841000310001a03f000514000843d004b2b8004c98001d25c007532001c2a0001ddb00383c400147f001c89800813a00014a400105c00041a00010e00009238000c39000d1bc0014a20004128002c580002234000cb0000b5f00034f8000919c00206600041480008350004318001008
  | 5 => 0xc464000f2dc011047001811800e845005410800944100400fc01483e00034d4002d660023260009c97002176c0085da005927c005dbc00012cc0011600002454001ce0000a1c4003c7000081f000086f0002160001c7700033a4003067000a14800557f000819400103500011b40010c6
  | 6 => 0x5190002051000f1200014b7000a11c001846000911400088a000d10c00103e00110f40008ae0004260000897000128400189500024c000085f000a3ec00048700011f4000c9d00012340004b000011e0000475
  | 7 => 0x2864004e144006048000b2dc0068470031118005445001f10c003442005a104010c40000a0fc003c3e001a0f4002cae0013260004c9700192a0004e1f002a28401113d000c4fc00393200031f0002ca500016d8000540000f2e400309a000c0e400346f000d2140030dc00022340008b000012bc0004e500061b800205200055fc000875
  | 8 => 0x21900b904800402dc0b4447008611809e445004010803984100de0fc0c243e00694d40aacae002826001e49702ae70809799700f670400e1290086170017cb3007138403b068006b3a800b0b900262680054f5002a2e00164b000471dc012c3700831580140760023804000c670026194008083000b1b40034c6
  | 9 => 0x1c190013851005112000a4b7002611c01b046002311401044300172a401544100541000070b6001f0f801583d00292b800b0a000105b000653700094c801713d00094fc00287000071f00020a5000a39800203900010e0002485000828800204b000915c003c5200055fc002075
  | 10 => 0xc04800182dc00c8470017118008c450044108003c41003b0fc01203d00272b8003e13000624c006dd8000e3c4005df2001265c0069c300284f000045c00022cc00148700028480015b7000b380002471000339800143800061bc00188500043700010a2000312c0008b800013d0000c78000215800197c000a3e0003c670002148003d7f0006208000875
  | 11 => 0x30519012244802102dc072c4705e411808d04505cc108077c4105630fc0a703e04f20f40840ae01ed26008709702f377416153c002d38001ec7c00060e400c83800231b401a87500053180738c1
  | 12 => 0x1614401a44800152dc017c47004b11800bc450020110009043002f108008041000e10000d43f002e0f801943d00112b8007898002125c00ad370039280019d3a000117c001c87000b1a0008cea00028480028f40009234001cb0000114800048300030d400046d00041d40010c6
  | 13 => 0x4464000b2dc005c4700091180060450023108001c4100200fc00443e00040f4002cae0010260004097001127c0029d8001176800203a00011a4000915000121c0004e000051c40010700003844000ce900010dc0004f8000619c000e0700065fc0008350002318001849
  | 14 => 0xa19000345100291200028b7002711c003c46002c114002c44001210c002ca90024104008840000a2d8002c3e00210f40038ae0013260005c97000d2b00048a800204f4000968000424400153f00012940004b9000126800043800032140008a2000315c00087600032bc000467000214800097f00031d40004c6
  | 15 => 0x7464001d1200034b7001211c0118460012114016842002410401643f001c0f800783d000b2b8001498000d25c0145c1001765c017dda000317400046800011c40038b9000e268003839000e0e000446f001116000048d00022bc00097f000131c00086d00021d40004c6
  | _ => 0
private def hardBlobB41 : ℕ → ℕ
  | 0 => 0xca19006d04800b12dc023c4701d611803084500d810803684100ea0fc02603e01a20f402c0ae009526002a897015776c04c9f200341f00095b6000b5000024b100030e4002c3800271480028c700031b4008c7500033180220c1
  | 1 => 0xf19000dc510019120010047004d11800c845005b410006044005240c00e443005a10800504000620fc00103e00280f400ba18001b18400614e000250c01114a001251c00046a000421c0034ea000b16c001cf60007238001ca2000712c00144a0007160002c5700033d000108d000a2c000186e00023e0000867000181c00103500011d40014c6
  | 2 => 0x1914400cc48002411c00344600251140035040018110001103000410c012442001610400444000550fc00503e00110f400b4bb001743c007cfd000d72c00910d00085300004870005848001db7000f1c40050a500088440029b6000b2c400046f000121400147700020dc000836000115800057c000b3e0004067000a19800245200020d4000cc6
  | 3 => 0x15864000c12000ac470017118008845001541000d442001310401743f000d140013c3d006b53800b1c9001572c00052a000e1c4001a1100096d80040b1000729000048d00032c0000a0100085f00030f8001619c0034660008148000c3500011d40008c6
  | 4 => 0xc640017144002448001c11c00b0460017114013504001c110006118002a10c013442001210401203f00080f800383d001b37800c14f001b51c00de16000b7d000053300082ac000611000e268003c6f00102140034dc000e28800404a000423400047800011d8002454000c1b8000c5200025fc000475
  | 5 => 0x6190006451000f11c001c450002410001c8a000810c0060420005104002c3f00140f800203d0003408000d01000389c0020bb000a41c000d0600031c80014e7000234800190d0004858001547000117400045c00021a400049000012740005b700013800014a500022e4000c6f00042140004dc000128800044b0002234000cb000010dc000c3600012bc0004e50001804001067000114800117f0003194000c83
  | 6 => 0x24190010447000411800c845001b410008c420026104006c3f00330f8001c3d0001408006507000b8a000c109000d868005d740019534004dcc000638400188700066dc00207100041c0000c7c00092c400143800081bc0014a2000512c00144a0008160001436000115800060100083e0003c67000881c00257f000820c0004c6
  | 7 => 0x1111900258510287120013447028c11802bc450113410098044029f40c10ec43002b108007c41000810000643f006c0f80b743d0190530066125004353800087000221f0000a0100085f00020f800451d40008c6
  | 8 => 0x419000305100771200088470080118001c450044410001444001d40c0128430027108001441007410000a43f001e0f801d43d0010414008d46000e8600125c900417d0003147000c1a00004ea00026dc0010e000010e000106f00013700004a2000416000148d00032c00018780003804000d7c00033e0003467000a198002075
  | 9 => 0x4c64003512000b04700201180050450016410013c4200133ac01a43f00460f800150200098a0006df3002141c004574001373000fdc900041700010e1000b21c0008ea00038480028e000016d80034a400031bc000c580002234000cb000090d8002a01000a5f00048f8000b19c002c66000381c000875
  | 10 => 0x3bb19012844801b411c1528460217114077504032e1081a9c4103910fc0d603e043e0f40e4502026186c1a0d4d000a0e401643800421b4018c750008318071142
  | 11 => 0x1190003051000e1200034470003118004845000241000088a000710c003c420002104000440000e0fc000c50000f0f4002c98000b25c00155200057000019e40005280000c95001746800195700021a800145d00051700004e1000321c000c9d000329400083800031bc000c85000212c00084a00022e0000878000315800187600022bc00046e00013e0000467
  | 12 => 0x91200028b7001111c0040460007410001842000310400183f001a0f8004cae000240800151c000274c0019fd000a41c0025e60004740000de500017040025c4000765c000ce1000821c00186800021c400087000012140008a2000212c00084a000115c0004f500032e00008f40007234000cb000021e00008670001148000465
  | 13 => 0x1864003f14400404800072dc00dc47002911800bc450018410003c44001210c0040420042104012440000b0fc00343e00140f4001cae001b260006c97000e5bc002895002a7f00039f800497a000615700031f0002ca500016d800389a000f1bc0034dc000d28800384a001016000148d00012c0001c6e0003198001452000231c000475
  | 14 => 0x304800012dc0030470007118001c450001428002842000810400403f00070f800143d000259800210200084700009ea00047fc0011f5000d740000dad00016340021d1000f7100004b3000421c00106800033a800049000023800008a400012e400049a00010e000046f00012140004a200010dc0008360004158000c7600012bc00097c00043e0000c670003198000e07
  | 15 => 0x1190017448002a2dc005c4700361180054450015410019c4200203ac01b43f00140f801183d003b2b8001098000125c000552001440800411c00027d400462900268a0012e23002c74400086800078480038e000021c000394000092900018380002370000477000780400297c00113e000257f001431c001075
  | _ => 0
private def hardBlobB42 : ℕ → ℕ
  | 0 => 0x1c64000f14400444700061180044450005410002444000240c0004430017108003c41001410000443f000d0f8001d020007404004509000743800094e0008420004545000351c000db700031c4000c7000021f00014a500032c400046f000116000083700040d8000456000519c000c66000314800146500010d40004c6
  | 1 => 0x4f19000c447001811800d0450011410019c42000310401e03f00390f4002502005b53800290700107a800f1c900011a00054e000071c000107c000b5000010a400011bc00048500070dc000436000215800157c00183e0003467000819800105200030d400046d00011d4000cc6
  | 2 => 0x11900060510034120001c4700131180020450008410002044000840c0050430051108003441000c54401043f00430f800043d0031408000501001952400a8bb00184480059470025434000890000216c0041b7000a380002871000a1c0003ca500048440030a300020e000317c000c19c00306600051480044650007208000875
  | 3 => 0x2f190003448003011c002446001a114006504002e10801103f00020f800e83d0004408010d4e00175d00041cc002672400114d001421c001c68000b3a8001612000b3800015b6000a29000046f000137000045800052e000088d00030d8005056000b5f00030f8000d19c0020660006208000475
  | 4 => 0xed19006c448009a11c08904600d81140325040123108030c41014b0fc02bc3e01880f402f502011a86c00cdc901605340008e000071c400447000281f0003c38000119c00c45200051b400a0750005318021542
  | 5 => 0x10460015114003c4100210fc00358300035d00009750002318002d42
  | 6 => 0x1c046008b114011843004810402744000f60fc026c3e000a4d400ad7d007e80000697700063140028c9000620c002075000c31800fd42
  | 7 => 0x88118017045001410c009041001e10003243f00180f800343d001218401717a000d5d4004572001280001a1830007268000839000312c000cf4000123400122b00018a800108300011d40038c6
  | 8 => 0x5446004511400bc4100240fc00845000260f40004c300233080019750026328000d8100055d000047800021dc0018c6
  | 9 => 0x1d011805d845010210c045841011610008fc3f00880f807403d020460c033a03000d5d40068c9000d148009c75001a318028942
  | 10 => 0x2c11800d045003c10c0080eb0027100011c3f00140f801483d003d34400a17e002f5f400d583000433400149a00080e40010a2000412c001cb80015234001cb000071e0000c77000d2bc00122a000481c00097f0002194000875
  | 11 => 0x39118006045001f1040004b600320f8004c3d002e60400a4c200255d00094c300075c8002d7500023340030b9000361400150c0008370001c4b00082e000288d00072c000107800041dc0048760004394000e01000c8a8001a0700025fc0008c70002194000482
  | 12 => 0x73846011d114082443016a104041c4000aa0fc01cc3e01f70f404457e00093140198c2013880c000cb9000426800883900390e000722a000981c00b075000931801cd42
  | 13 => 0x3c118000c74003c10400483f00330f8002135002e61000a4c300256040094c20007310002cca00043b40020cd00123980028b900040e000118500074300008b8000c2340020b000051e0000c3700072bc00322b000680400097c000219c000c6600018a80008c7
  | 14 => 0xc411800b44500fa10c002041000510000483f00c90f803f83d003e8b401397700195e8001190000e8b000062b00131d40004c6002a32c00d034
  | 15 => 0x2511800d84500023ac00103f000c0f8011c3d0001308008d8200045d400957400063280015810003364001875
  | _ => 0
private def hardBlobB43 : ℕ → ℕ
  | 0 => 0x54460004114003c3e00210f400358200036040008ca00021d4002c34
  | 1 => 0xb44600c4114030c4100640fc00203e00120f40014ae00ea25c02359a006965c00498b00018a80004750013318003d42
  | 2 => 0x7184601c611404bc430125104041040018c0fc024c3e02120f4020cae011d25c024d9601fd5dc008e2b000580400206600238a8009875002631802e0c0
  | 3 => 0x11d118073845018410403983f016a0f802a83d01072b803e09701116580024cc006630c04e20600032340030b0001b1e000e47700258ac002475002c31801cc34
  | 4 => 0x7184601c61140474430093104020c4002120fc04943e018c0f40410ae012f25c024e0001fd824008e2b00238a8001607000820c009875002631802e0c0
  | 5 => 0x10118018045004310400243f000114000c83d003d2b8005097003d65c011d96002f64c0058c300152e4000d850007430001cdc000d12c001c4a00042e00010f400042340014b000081e000122b000480400097c00025fc0008c6
  | 6 => 0x4b118026045001710400343f00260f803243d00492b80050970012634017197000d8b8004573001265801a18200033980004dc0003234001cb000021e000062b0004148001207000e1d40004c6
  | 7 => 0x176118074045008810407403f00fc0f809603d00fc2b80408970204608033a06000d328006973000d2080068750027318028834
  | 8 => 0x8b11801c04500b51040090b600420f803f03d00972b8011897002b64c02659600063280028c40006198003075000831800fc34
  | 9 => 0x13c11806904500b341000ed0300a310c03304102161000d543f01f60f801913500f340809f90100b268806499c003769c00049a000a0e4001c78000d0dc00085600011d8002d7c000c148001207000b20c005075002031803cd42
  | 10 => 0x44460032114006504001710400cc3f002e0f80059350004408002da3001967000a9a100081dc00046600018a8000d7f0005318001034
  | 11 => 0x65446010b11402f504003a40c032443016d104049c4000f30fc02b83e01a60f4026d02009b404044a2f002a6700425a700606c400209a00320e000450c00012880008670009198007a2a000620c009075000b318026d42
  | 12 => 0x5446006011400a904001b10401103f000b0f801103d000b85c000a300021738009174001868001599f001368c000d0c0006370001ca200072e0003cf400092340034b0000a1e000320100015f0000467000131c0010c6
  | 13 => 0xc846001111400650400110fc005c3e00320f400a9a800196c4003d9b00030e400183800018ac00060100035f0001475
  | 14 => 0x42c4601ac11402f504008510407283f001c14009a83d01da2b803c897006354806b50201564700449aa002a8c405a19f00082c0006c7800280dc000476001e8ac001a07000b20c002c750024318026c34
  | 15 => 0x19e11805184500b341007ec41004e2d803e43e03070f40934ae00a325c00ed5201a540807351c00b26a80649b1003767000343800074300008dc00012880004b0000a15800322b0004804002c67000b198008075001431803cc34
  | _ => 0
private def hardBlobB44 : ℕ → ℕ
  | 0 => 0x15411806704500a141005f44102750fc01a03e012f0f4041102019b67c0335a900066980058dc000528800487700090d8001456000c5f0004c75001c318041142
  | 1 => 0x2d1180088450012410003c4100180fc00503e00570f4006d02002567c0019b1001368000098500010d800062b00015fc000c750002318006c34
  | 2 => 0x119000305100011200198470015118019845005e110002443005e1080068410029100017c3f000b1840011b80008220000cd300090d40004e2000931800e0d0
  | 3 => 0x6411c0044460064114015c420023104015c3f000935c003574000933c002435000931800d0d0
  | 4 => 0x5190001451000e120003847001f118004445000222800784300281080008eb000710000903f001a0f8001c6200111c80014d3000639c0005bb0019374002ce80001268000839000137000185700012e00008b000021d80008af00041b800097c00023e00004750002318000c08
  | 5 => 0x6c510001120009847000e1180088450016110001043001d1080058410017100004c3f000f0f8004cd1000a34800091400066ec003dd9000c6f4000c6800033a80014a5000326800085700013d400048d00021d80008af000320c00188200020d4000cc6
  | 6 => 0x57464035711c01ac63033611405f042008810404503f01e50f401fcd801fc6ec02583a003836808117400a83b000c92a00a821c01646800463a800347100342e401309a00580e4015085007423401cc5600631d80120af003039402062b003d5f00034f8008120c001cc6
  | 7 => 0x17006407431442d8c48085811c2aac460aa51142bac44069510c111c4216d11045b4440049c0fc0dcc3e0b0e0f43d35bd041633c03ad2f00a7188088c7d008527402121200846dc03fc7002d61f002f5b6008450007fc6e001119c02185200890d403b07500eb318117542
  | 8 => 0x2114400b448002611c012046000e11400504300172a401244100341000064b600230f800a03d00193480018e7000b1cc00503a001f1ac000c62001233c00edbd000421c00506800043a8000c8e0007398001c9a00080e4002485000343000284b00012e00018f400092c0000c36000c1d800117c00068a800120700021d4001008
  | 9 => 0x1319000344800f411c00406300dc11401384200c910400d83f002b0f800943d00ca5ec00d57400b135c0060d3003a3b0002c5c00121a000ccea00046dc0018e000121c4007070001d1f000889a00180e4006038001821400604b00181280088b8000b158008c7600045f000b866000d14800497f000631c000475
  | 10 => 0x3119001545100eb12001a04700e011801a045003a110021c43004c2a4027441009d10000d8b600310f803583d008c6f40164cf00024bc00146200030d40054750005318008c28
  | 11 => 0x4b190012c5100b412000a04700b611800ac45001a110016c43000a2a400a44100bf10000a43e00c80f400345f00161ac00484e000435401b5bd00042200154d300012e400089a00020e000088500032c000117c00033e0000c67000419800105200101d40004c6
  | 12 => 0x9048004f11c006846004011400904100060fc008c3e000a0f40020d60014360008cd7000a35000657400285ec0028d5000b33c0010b3000521c002c6800043a80005b600063340028850003614001d0c00083700020a2000712c000cb800102340020b000040d80020af000319c002c66000c8a8000475
  | 13 => 0x7190001c5100121200018470015118001c45000a10c00103e00140f40008e7000c34800046b00011780028e8000217c000875
  | 14 => 0x40190009048001d11c011c46001d11400904200243ac00903f00120f801483d002e6ec002d74002434c001c75
  | 15 => 0x4a46403ca120051c470362118062c4500ce10801ec4101080fc05d83e02ff0f400a8da00916f000123300086dc0048a4000126800143900090e000ac5600061d800322b000780400117c00043e0002c3500411d4003cc600ec0d005b632
  | _ => 0
private def hardBlobB45 : ℕ → ℕ
  | 0 => 0x2c470011118002c45000b108003441000b0fc002898000a25c0031c100014f00029c3000165c00083500023180008d0
  | 1 => 0x2f86400e714407744800a12dc054847019111805d44500fc11004944301d510803884100d5100077c3f01f70f801dc3d01f72b805bc98017525c007d3f007a76c00853b00376ec064e3400273ec00a47d00016dc003439001b370000456000c1d800046e001a0d4008c75001b3180214c1
  | 2 => 0xf190004c48000e2dc00f04700a011800e445004b108019841004b0fc00103e00200f40020ae0040260013497000617c016dc10013710001cf1005b77400253c00113e80019da000117000149a00030e00014a2000d15c0008f8000119c0004660002194001c3500021d4002cc6
  | 3 => 0x619000245100191200024b7000311c0088460001110006c4300092a4009c4100201000024b600090f800643d00092b8001ca0000628400316c00214f400193200054e00010e600042e400109a00030e4000438000515c00047600021b8000c660003148000875
  | 4 => 0x5064001a1200048b7001c11c011846000c1140014420053104000cb600030f801103d00192b8001098000925c00385f00143c40061c4002270400eddd00104f00059c30004174000c6900051a00020b900080e4001038000f2140024a20006128001cb800063d000308d00010d800145600015f0001c6700051980018c700021d40004c6
  | 5 => 0x17c19018d84801782dc0cf047066c1180df045032110808604103680fc04f03e05ee0f404c0ae02f12600d0497049f8d40019c303c776c0010b3000638400c212001226802a185004943000307700180d402087500223180518c1
  | 6 => 0x3190002c4800032dc009847000c118007845002110800284100200fc00383e000a0f4009cae0009260003c97000a65c0025da000a76c0050f1000184c0059c2000121c00089a00020e400044a000715c00048d00022c0000d7c000519c000cc700011d40008c6
  | 7 => 0x1031900a004801032dc05fc4701ef118064445017110801a04101860fc03783e027e0f40378ae00e726003e497021a7c80061ee002c17c000c380001214001a01001b8a8008e07000120800643500291d40070c6004d0d0026049
  | 8 => 0x2d19001785100153cc0114470019118007c4500164100050430030108002841000410000d83f000b0f800c83d000a5100028720009414001c6b0018184012236000d858002947000621c003468000b3a800149000082380014b900020e0002c85000228800184b00062e00030f40012234001c780007158000c6e00058ac001a0100021480006070002318001008
  | 9 => 0x8c48005011c01f846004a114027104006910801184100680fc003c3e001b0f400e102000143c0029f300155d00169c8003086800b23700147240021cc000338400088700060e4000c38000b21400144b00012340010b000013e000046600015fc001c3500021d40028c6
  | 10 => 0x3864001814400dc48003a11c00d846002d11400388a00044600120430012108012c41003f100006c3e00490f400110600181c8009dde000552c00594c003c7d0007a1600134340024e600122e400349a00064300030dc001015c000c8d00078a800120700045fc001475
  | 11 => 0x719000e448002a11c0138460023114010104000d10800e44100060fc00703e00320f40039ea00155d0001e1700086d0009dc80043868003dcc001372400048700016dc0024b9000b0e400348500094300028a20008128001c8d00010d800185600052bc000cf8000919800262a00035fc001075
  | 12 => 0x3319002e848002611c02e846002e114018504002610400303f003f0f8026c3d000941c0055c800137cc018a1a000872c003d4d0056724000d4000012e4000c9a00020e400083800022140004b000055f0000cf8000519c000852000f1d40004c6
  | 13 => 0x151200054b7004911c007846001e114003504003f10800b441001c0fc00443e00510f40184ae001f26000b097001b5480081e600392f0004e2800123e800a22400137f40011b7000738000061100046d8000439000237000285700031e0002077000115800417c00078a8003207000d5fc003cc7000520c00043500011d4000cc6
  | 14 => 0x1464000d1200014b7000711c016c4600101d000d104004e10800ac3f001c0f800c03d00052b80025c100076b400e1d2001088c0115d100157f4000870000f21400210c000a3700028a2000912c00244a000b3d0002c8d00012c000717f000831c000475
  | 15 => 0x8019004cc48013111c04b446012f11402450401be10805b04101a10fc02083e01500f4037d02012686c00be1a00b95340069cc00041c400407c000d844000d4000240e00040a2000212c00245700021e0001876000519c00662a001d81c0018c7000f0d40054750011318037d42
  | _ => 0
private def hardBlobB46 : ℕ → ℕ
  | 0 => 0x3b190024048002f11c01dc46002e11400d50400991080030eb00950fc00f03e00940f400d502006b86c014dc900011c000107c000a0e00010dc0001288005a2a000981c00117f000131c00043500011b4002c75000131800a142
  | 1 => 0xac460055114007c430011104003c40004e0fc003c3e00230f4002d7200018e4000575000f80c00043800011e0000477000119c000a3800018a8000875000831800dcd0
  | 2 => 0x19118017445001a10401883f00040f800303d000b5d000598300015c80028c500018e0000475000931800b8d0
  | 3 => 0x71118023445007110c00a841002a10003003f004b0f802583d003464000260000bc60c002475000e3180070cb
  | 4 => 0xe21180a5c4500de1040c303f006f0f8010172016133000b4c301536080120c200151e000807700031d40120c6
  | 5 => 0x90460024114005443004810401204000130fc00303e00290f4000d72000f80c00b4c2000860c001a3800028a8000c750003318003d42
  | 6 => 0x17111805c445011210402f83f009b0f804d83d00d65d40358cc01653080060c300182680030390024614009077000c0d800605600181d40060c6
  | 7 => 0x32118006c45002f10c002841000d10000803f003a0f801203d001980000917700075e400063a00061d40008c6000432c004834
  | 8 => 0xa5c4600e211401bc4100970f80d503d00405cc002d750156314064182003830800d43800481d4000cc6
  | 9 => 0x5d118006445000410400303f00300f8012c3d000b6040058c300015cc0028cc00018e8002475000131800ba32
  | 10 => 0x1b11800c845003a10401203f000a0f800803d000d2b800bc970019658009209000762c00063800021d40018c600125080010c1
  | 11 => 0x24118009045000c10400a43f001e0f800f43d001e2b80054970003310003e060035608001a3a00028ac000c750003318003c34
  | 12 => 0x8d11801c445001710403283f002a0f803003d002a2b801c497003462c00259600bc60800387500093180070c1
  | 13 => 0x15446002c114003c4100240fc00403e004d0f40038ae001f25c002d73000132800063b000f81800043900010e000045600028e800062b0001804002075000231800de32
  | 14 => 0x3e118053845009341001504101350fc00143e00090f400090200245d0003da600206a4000475001c31802f0d0
  | 15 => 0x10046008a114011104004410402c03f002f0f8012c3d0022408001da0004568402019f00106c4002c7800020dc00323a00048ac000875000e318008834
  | _ => 0
private def hardBlobB47 : ℕ → ℕ
  | 0 => 0x88118010045004441001684100260fc00cc3e00bc0f4008902004d6a401bd9f00226c4000c9a000a0e0001066000c8e00038750002318008942
  | 1 => 0x14e11800f845009341000144100090fc00d43e01550f40089020024604003da500208f0007075000131802f232
  | _ => 0
def hardBlob (i : ℕ) : ℕ := (if i < 384 then (if i < 192 then (if i < 96 then (if i < 48 then (if i < 16 then hardBlobB0 (i%16) else (if i < 32 then hardBlobB1 (i%16) else hardBlobB2 (i%16))) else (if i < 64 then hardBlobB3 (i%16) else (if i < 80 then hardBlobB4 (i%16) else hardBlobB5 (i%16)))) else (if i < 144 then (if i < 112 then hardBlobB6 (i%16) else (if i < 128 then hardBlobB7 (i%16) else hardBlobB8 (i%16))) else (if i < 160 then hardBlobB9 (i%16) else (if i < 176 then hardBlobB10 (i%16) else hardBlobB11 (i%16))))) else (if i < 288 then (if i < 240 then (if i < 208 then hardBlobB12 (i%16) else (if i < 224 then hardBlobB13 (i%16) else hardBlobB14 (i%16))) else (if i < 256 then hardBlobB15 (i%16) else (if i < 272 then hardBlobB16 (i%16) else hardBlobB17 (i%16)))) else (if i < 336 then (if i < 304 then hardBlobB18 (i%16) else (if i < 320 then hardBlobB19 (i%16) else hardBlobB20 (i%16))) else (if i < 352 then hardBlobB21 (i%16) else (if i < 368 then hardBlobB22 (i%16) else hardBlobB23 (i%16)))))) else (if i < 576 then (if i < 480 then (if i < 432 then (if i < 400 then hardBlobB24 (i%16) else (if i < 416 then hardBlobB25 (i%16) else hardBlobB26 (i%16))) else (if i < 448 then hardBlobB27 (i%16) else (if i < 464 then hardBlobB28 (i%16) else hardBlobB29 (i%16)))) else (if i < 528 then (if i < 496 then hardBlobB30 (i%16) else (if i < 512 then hardBlobB31 (i%16) else hardBlobB32 (i%16))) else (if i < 544 then hardBlobB33 (i%16) else (if i < 560 then hardBlobB34 (i%16) else hardBlobB35 (i%16))))) else (if i < 672 then (if i < 624 then (if i < 592 then hardBlobB36 (i%16) else (if i < 608 then hardBlobB37 (i%16) else hardBlobB38 (i%16))) else (if i < 640 then hardBlobB39 (i%16) else (if i < 656 then hardBlobB40 (i%16) else hardBlobB41 (i%16)))) else (if i < 720 then (if i < 688 then hardBlobB42 (i%16) else (if i < 704 then hardBlobB43 (i%16) else hardBlobB44 (i%16))) else (if i < 736 then hardBlobB45 (i%16) else (if i < 752 then hardBlobB46 (i%16) else hardBlobB47 (i%16)))))))
private def floorBlobB0 : ℕ → ℕ
  | 0 => 0x28c00a0400238026d0002a0000000000000000000002400165000a0
  | 1 => 0xe005fc007b8000700138000000000000000000000000006900000
  | 2 => 0x96000ec00328003300076000000000000000000000000001800000
  | 3 => 0x19200354000a8002300042000000000000000000000000001800000
  | 4 => 0x21a00074004b801130059600000000000000000000000000c000180
  | 5 => 0x55a0011400878007d00004000000000000460000000118000000000
  | 6 => 0xee001dc000e8003700026000000000000000000000000000000000
  | 7 => 0x3a60038c008d800c700056000100000000000000000000005400000
  | 8 => 0x9a001b40035800b700000000ec0000000000000000000001800000
  | 9 => 0x3e2005c40083800dd00000000bc0000000000000000000001800000
  | 10 => 0x3fe002dc00df80161006ae003500000000a2000000000000c000252
  | 11 => 0xc600164001780025000e2000000000000000000000000000000000
  | 12 => 0x3a6005a4000a800f90011a00530000000170000000000000cf000a2
  | 13 => 0x11e0032c00108002b00000000080000000000000000000000000000
  | 14 => 0xfb002a2000000000000000016800000005a00180
  | 15 => 0xc3c000000b27013b2000000000000a00064000280019001080
  | _ => 0
private def floorBlobB1 : ℕ → ℕ
  | 0 => 0x151001f6000000000000b400000002d0000000180
  | 1 => 0x5d60016800aa8022f004ee0000000000033c00000005e800e100380
  | 2 => 0x6f60006c012d801e700606000000000001400000000500000000348
  | 3 => 0x986001540000003fb0070e000000000000c6000e000318003f00510
  | 4 => 0x4a2004ec0063802e1003760000000000026400000007e0003c00428
  | 5 => 0xa16002c40000003730070e000000000000a0000fc00280004600510
  | 6 => 0x65e0038c0000003f3004ce0000000000007e00000001f80000004b0
  | 7 => 0x12000b2400a78014f000ae0000000000000000000004c800c400154
  | 8 => 0x734007b801d7002ce00000000000000000a000000002000000
  | 9 => 0x5f2004ec0025800f7001e6000000000000000000000000000000168
  | 10 => 0xae8a014fc146d8393107c6600000000000000009000000001c005b80
  | 11 => 0xaee00340000580123007fe000000000000000007000000002000310
  | 12 => 0x4e0027c00358008f00000000000000000000000000000000000000
  | 13 => 0xae00624001b8008f0026e000000000000000000000000000000090
  | 14 => 0x11e000b000378007b000f6000000000000000000000000000000100
  | 15 => 0x131fe0000400f9832b10bebe000000000005a0005a0016800195058d0
  | _ => 0
private def floorBlobB2 : ℕ → ℕ
  | 0 => 0x2d200000000000147002aa0000000000000000000000000000001e0
  | 1 => 0x62002bc000a00013000b6000000000000000000000000000000048
  | 2 => 0x369e0344c042b8017b01ade00000000001a80000000450005c802380
  | 3 => 0x54e002fc000a00005003460000000000028800000007e00050003f0
  | 4 => 0x98a0020400000036f007be000000000000a0000c000280003c00570
  | 5 => 0xf600bd400e58040d0027e000000000002bc0000000af0000000300
  | 6 => 0x43200d8400bf8021b0032e000000000003c00000000f00000000380
  | 7 => 0x64e0047c0000003cb0057e0000000000007e00000001f80000004b0
  | 8 => 0x2e20050c0028801150029a0004c00000000000000000000010000f0
  | 9 => 0x516000e0002b8018b004f2002000000002400000000000010000288
  | 10 => 0x18e0021c000d8000f0009e000c00000000000000000000000000000
  | 11 => 0x1da0076c0011800f3000ae000000000000000000000000000000090
  | 12 => 0x91a007b0001c0027700576000e00000000fc0000000000007e00480
  | 13 => 0x366005940063800af0026600000000d800000000000000000000000
  | 14 => 0x3da000bc0159801ef005ae00000004a800000000000000002400300
  | 15 => 0x622003100000001ab004920000000b2800000000000000000000310
  | _ => 0
private def floorBlobB3 : ℕ → ℕ
  | 0 => 0x292001ac004c8016100008000000000000000000000000000000000
  | 1 => 0x24e0062c0002800d5002de00000002a800000000000000000000100
  | 2 => 0x2ca0086c0000000f70026e0000000038000000000000000000000e0
  | 3 => 0x9600374001e800330008600000000b800500000000118000000040
  | 4 => 0x326208614037a820c5019d2000000674823040000007c80000001e30
  | 5 => 0x2a2005fc005d8003b0027a000a80000000000000000000000000048
  | 6 => 0x34e005a400a5800970016a000000004800000000000000000000080
  | 7 => 0xf6e023fc0215807bf0075e000000000006c00000001b00035d00000
  | 8 => 0xc4002e4003b8008f000ae000000000000000000000000003f00000
  | 9 => 0x18002ec002d80063000de000000000000000000000000003f00000
  | 10 => 0x1600f34018e801270018e00000000000000000000000000fc00040
  | 11 => 0x32e004040002800c30034e0000000000015e0000000578000000000
  | 12 => 0x1e60033c00018011300232000000000000000000000000000000000
  | 13 => 0x24e0069c0006800f3000fe000000000000000000000000000000000
  | 14 => 0xcce003cc005b806b7013de000000000000000000000000007800ac0
  | 15 => 0x8ca002040005000770071a0000000000000000048000000048002a0
  | _ => 0
private def floorBlobB4 : ℕ → ℕ
  | 0 => 0x6e00144001d80039000fa000000000000000000000000000000000
  | 1 => 0x272004d40077800450028e000000000000000000000000000000000
  | 2 => 0x688610eb403dd80593057160000000000000000000000000000020c0
  | 3 => 0x5ba0068800000022f0042e000000000000000000000000000000380
  | 4 => 0xda0000000000005b000be000000000000000000000000000000090
  | 5 => 0x6de00e7c0128800000045a000000000004500000001140000000000
  | 6 => 0xb2000fc002c80063000ae000000000000000000000000000000000
  | 7 => 0x45e00134000f800eb001ae000000000000000000000000000000140
  | 8 => 0x10b20041c015a805fb008fe0000000000071a00000013b0013600a48
  | 9 => 0x85e002bc000000333006de000000000000a00000000280000000540
  | 10 => 0x4e000840001800330003e000000000000460000000118000000040
  | 11 => 0x4ae00b6400b780201002fe000000000003c00000000f00000000380
  | 12 => 0x226001b4000000145001ce0000000000007e00000001f8000000180
  | 13 => 0xce001ac00238004f000d60002c0000000000000000000000000000
  | 14 => 0xa00086400b980181002da001ac000000000000a80000000fc00000
  | 15 => 0xbe606e6c0e2f80c53017e600d8c00000000000bd0000000abf00750
  | _ => 0
private def floorBlobB5 : ℕ → ℕ
  | 0 => 0x4e001ec001b8009f0005a000000000000000000000000000000000
  | 1 => 0x12e0016c002680000000ca000000000000000000000000000000000
  | 2 => 0x17600144000000065000e6000000000000000000000000000000048
  | 3 => 0x23a0002c001d80087001ee0005c0000000000004800000003000100
  | 4 => 0x8120169c004680175005fe000000000000460000000140000000000
  | 5 => 0x88e00ca401d6801690077a000000000000000000000000000000048
  | 6 => 0x4a7e03730027580f5702e2e00bc0000000e58000e000230073501e00
  | 7 => 0xee0006c000b800a9000a2000000000000000000000000000000048
  | 8 => 0x1ea0039c0053800f5001fe001400000000000000000000000000100
  | 9 => 0x43e0066c0086800ad0042a000740000001a40000000870003000000
  | 10 => 0x521e0680c067183b25060b602cf4000000000014ac000000cf000000
  | 11 => 0x2056030ac061a8000901f9e00208000000c0802ec003de00d2600000
  | 12 => 0x1d6002f4006380087003fa000000004000000004000000003000028
  | 13 => 0x4ac1c68421f682ee300c7e0000006220008c000000e3d02568038be
  | 14 => 0x9c0051c006b8005f000e8000000010000000000000280006000080
  | 15 => 0x11a201eec0375804aa0113e00000000000af00021c02648010e00000
  | _ => 0
private def floorBlobB6 : ℕ → ℕ
  | 0 => 0x17e00194001f8000f000ee000000000000000000000000000000000
  | 1 => 0x1060016400098003b0011e000000000000000000000000000000000
  | 2 => 0x16a0004c001480099001c6000000001000000004800000003600118
  | 3 => 0x488e078e40c188093803c7e00000024e02a3802e18090c000000170c
  | 4 => 0xaa00274001c00071000ee000000000000000000000000000000000
  | 5 => 0x3560031400000010f00286000000003800000000000000000000080
  | 6 => 0x16a0015c00000007f0016600000000f8000000000000000000000e0
  | 7 => 0x460016400238000000056000000016000700000000180000000000
  | 8 => 0xeca0261c050e801f800bba0000000d780b900043802878000000620
  | 9 => 0x2bae04274042c8180101a52000000194831a400000057000f6201650
  | 10 => 0x206004940078800fb001560005c0001000000000000000003000000
  | 11 => 0x1e20025c00358001f00132000000000000a00000000280000000000
  | 12 => 0x2fe00244004d801210025e000000008800000000000000000000048
  | 13 => 0x3ce007740000000cd000ba0028c0031800000000000000000000100
  | 14 => 0x1da006ac00028012500216001740003800000000000000000000000
  | 15 => 0x8e002740044800530008600000000b800000000000000000000040
  | _ => 0
private def floorBlobB7 : ℕ → ℕ
  | 0 => 0xd8600b7400fd804d300c6e0000000000021c0000000690000000000
  | 1 => 0x672003fc018f80395004fe00000000b800780000000180000000040
  | 2 => 0xfe001340022800b30008e0000000098005a0000000118000000000
  | 3 => 0x126004b40083800c7000000000000000007e00000001f800c000000
  | 4 => 0x11e004bc00878011300000000000000000a0000000028000d800000
  | 5 => 0x8c00118001d00000000000000000000000000000001800000
  | 6 => 0x1320035c0040800cf0012e000000000001200000000480008c00000
  | 7 => 0xc01fd402cb803c5000da0000000000027600000009d8047c00000
  | 8 => 0x1460021c002f8005b000f2000000000000000000000000001c00000
  | 9 => 0x65008c940eb0809c10174600000000000000001e0000000bec00440
  | 10 => 0x607a0547c0504016c303f6e00000000002df0019e00b7c00f4000000
  | 11 => 0x4be0113c0136802ef0032e00000000000000000000000000a000000
  | 12 => 0x2fe011d400d7802e9004fa00000000000000000000000000a000000
  | 13 => 0x14e0023400058002d00026000000000000000000000000000000000
  | 14 => 0x1f1e01f7402ef8040c0140600000000000ba0008e802e80038d00000
  | 15 => 0x3d20070400c58010400322000000000001ea00000007a8000000000
  | _ => 0
private def floorBlobB8 : ℕ → ℕ
  | 0 => 0x876013ec01798023f00576000000000000000000000000000000000
  | 1 => 0x7a000ec00198005000056000000000000600000000180000000000
  | 2 => 0x6920081c00cf80173003a60065c0000004200015001290018800000
  | 3 => 0x41e0076c007d8010d002aa000b4000000000000480000000700003c
  | 4 => 0x2200bbc0133801030012e00274000000000000000000000e0000d8
  | 5 => 0x166e01c8c02ad801cd0153a00620000000f960098004740038000000
  | 6 => 0xa600154002f80047000de000000000000000000000000000000000
  | 7 => 0x9360163c01918024b00bf2000e40000000000000000000004000168
  | 8 => 0x5e200bac010780167004d60019400000000000118000000120002e0
  | 9 => 0xe2000c400178000b000920000000000006000000001c0000000000
  | 10 => 0xb56008c40104803a500bd60023c0000002300000000a00004800000
  | 11 => 0x1ea006740071800c300282000100000000000000000000000000000
  | 12 => 0x2ae0074400d7800c70025e000000000000000000000000000000080
  | 13 => 0x144e0309c050f8016c01032005b0000000c3000ccc038e0038e00000
  | 14 => 0x11b60247c02b58022800f2e00000000000a64000c002f8000000021c
  | 15 => 0x920023c003f80073000a6000000000000000000000000000000040
  | _ => 0
private def floorBlobB9 : ℕ → ℕ
  | 0 => 0x8e20201c0334806eb00c8a00674000000a200031805e10049f00bf2
  | 1 => 0x59261d52c2e5b83e750680e027dc0000013b0031ec06040369b03598
  | 2 => 0x242004b4009580059002660002400000011800000005a0002000000
  | 3 => 0x4da0126c016b8043b0052e0005c00000006000000001e0002000050
  | 4 => 0x4360091c0033800b500312000000000001ea00000009d8000000000
  | 5 => 0x2c7201a9c039981521027960091c0000005400024001a40018c00000
  | 6 => 0x176004b40075800e9001ee0005c0000000000000000000004000000
  | 7 => 0x3a002dc003c8008b00002000140000000000000000000002000000
  | 8 => 0x1a9e0651408ce8091f0207e00f04000001810004280604002e200000
  | 9 => 0xe600144002a8002f000b6000000000000000000000000000000000
  | 10 => 0x8540000000ea003420000000000000000f880000003e200046
  | 11 => 0x35400000004b0011e00000000000000000000000000000005a
  | 12 => 0x1cc0000001d90023200000000000000001b000000006000230
  | 13 => 0x44c000000055000da00000000000000000c00000000300008c
  | 14 => 0x1a400118007d00166000000000000c0000000030000000010e
  | 15 => 0x8f40000000970035e000000000000000000000000000000050
  | _ => 0
private def floorBlobB10 : ℕ → ℕ
  | 0 => 0x92c000000195001f600000000000000000000000000000008c
  | 1 => 0x2740011800b70013e0000000000012000000004800000000f0
  | 2 => 0x19c00000006b0012e000000000000000000000000000000046
  | 3 => 0x3ac00000006d000a600000000000060000000018000000008c
  | 4 => 0x8bc0000001a1001be000000000001a40000000690000000046
  | 5 => 0x95c00700007b001ae00000000000000000000000000000005a
  | 6 => 0x3dc00000009f000ca0008c00000000000240000000090000f0
  | 7 => 0x7940000000dd0030600000000000000000000000000000005a
  | 8 => 0x4cc000000129002ae000080000000000000000000000000190
  | 9 => 0x3240000002cf003b2001d00000000c00000000360000000230
  | 10 => 0xe40000000b30010a0008c000000000001800000000600010e
  | 11 => 0x32c0000000470009600000000000000000000000000000005a
  | 12 => 0x15b40000003ff004f600000008b800000000000000000000190
  | 13 => 0x661e4000009bbf0007e000001b35000002eb0059f60d218161e2
  | 14 => 0x6f40011800330026e0000000068006c00000001800000000a0
  | 15 => 0x240000001cb0039600000001d80000000000000000000015e
  | _ => 0
private def floorBlobB11 : ℕ → ℕ
  | 0 => 0x661dc00000003513782000001b351a4302cfb05d6000000161e2
  | 1 => 0x6d40000001390021200374001b80000000c0000000036000a0
  | 2 => 0x1ec00000009b000aa000000000000000000000000000000000
  | 3 => 0xb5c000000257000aa000000026000000078000dc80258003c6
  | 4 => 0xe5c000000096004ae000000026004b0006e400f000000003c6
  | 5 => 0x79e006340012801cd00016000000000000000028000000009a002d0
  | 6 => 0x5f5a04b8400e200d0b0195e000000000000000157000000055c01220
  | 7 => 0xa20007c00000001f00056000000000000000006000000002300046
  | 8 => 0x286a037fc000000ecf0028800000000000000018380000004d800000
  | 9 => 0xa8a0080c00c3804c900aae0000000000000000168000000050005a0
  | 10 => 0xb20016c00000007b0012e000000000000000000000000000000050
  | 11 => 0x5460071c0000001fd003ba000000000000000046000000018000348
  | 12 => 0x1a6002e40010800950016e000000000000d200000003480000000c8
  | 13 => 0x82005b400208013b00252000000000000000000000000000000000
  | 14 => 0x1060013c000000071000fe000000000000000000000000000000050
  | 15 => 0x2f2000440000001230046e0000000000000000000000000000001ea
  | _ => 0
private def floorBlobB12 : ℕ → ℕ
  | 0 => 0xc7e0190c000a0085500a120000000000102200000021e8057800ae6
  | 1 => 0x2de0046c00058014f0015e0000000000006000000001800000000f0
  | 2 => 0x10820101400000011d012ea000000000008dc0000002370000000578
  | 3 => 0xee005740029800870004e0000000000015e00000005780000000f0
  | 4 => 0x4060024400000029b003d2000000000001800000000600000000302
  | 5 => 0x13e024bc00000077700794000000000002300094805a2002880149e
  | 6 => 0xe600394006d8016b0037e00044000000060000b4001b000280012c
  | 7 => 0xa6001cc00028003b0011200000000000000000000000000000005a
  | 8 => 0x82e00058000000207006fe001bc000000000002300000000c0003c0
  | 9 => 0x7a0025400178005d0008e000000000000000000000000000000000
  | 10 => 0x7a0004000000003f000a2000000000000000000000000000000050
  | 11 => 0x26e0082c00000001f002aa0000000000006000000001b0000000140
  | 12 => 0x51e00424000000235005b6000fc00000000000118000000060003de
  | 13 => 0x336002d40000000eb00356000000000000000000000000000000168
  | 14 => 0x4e002cc0011800a50002000000000a8000000180000000070000b4
  | 15 => 0x3060056c000000155003e2000000018800000000000000000000050
  | _ => 0
private def floorBlobB13 : ℕ → ℕ
  | 0 => 0x22001c400068003d00126000000006000000000000000000000000
  | 1 => 0x336004fc00228009f001da00000002c8000000000000000000000a0
  | 2 => 0x536002d40000001ef004ae00000003980000004ec0000001dd0038e
  | 3 => 0x20e005ac004f8004d0016600000000a800f0000000034800000005a
  | 4 => 0x2420052400000009f0017200000000a8000000000000000000000a0
  | 5 => 0x212006440000000af002e6000000001800000000000000000000046
  | 6 => 0x42e01154004180216003220000000560055000398012980000002b0
  | 7 => 0x1b6002340000000df00166000000015801440000000480000000118
  | 8 => 0x234001d8006b000da000000000000000000000000000000000
  | 9 => 0x1fe005fc0000000c7003ba00000000c800000000000000000000050
  | 10 => 0x122e00a5c00000071f013320000000ea807980000001e60000000aa0
  | 11 => 0x3c00584001d80185001ca00000000700000000a000000003200000
  | 12 => 0x4260046c0000002a50040600000003200000002bc00000012c00302
  | 13 => 0x8e000a400000002900076000000005800780000000180000000046
  | 14 => 0x11ee02684026f8077d003da000000000007800173401e0007a100000
  | 15 => 0x496005f400308016d000c600000000000000001e000000009300000
  | _ => 0
private def floorBlobB14 : ℕ → ℕ
  | 0 => 0x43a006540029801070025200000000000000000fc0000000690005a
  | 1 => 0x32200a0c00a28018d000a6000000000000000024000000010a00280
  | 2 => 0x7e0007c00000001f0005e000000000000000003c00000002300046
  | 3 => 0x1660021c000f8001a0016e000000000000460000000118000000000
  | 4 => 0x9a0017c001180063000a2000000000000000000000000000000000
  | 5 => 0x22e00aa400000054b009c2000000000000000010000000004000000
  | 6 => 0x6b200084000000167003820000000000000000070000000020001e0
  | 7 => 0x20600154000000043001c6000000000000000006000000002000118
  | 8 => 0xee00124000b80039000c6000000000000000000000000000000000
  | 9 => 0x2a60031c00198009d0020600000000000000000000000000000005a
  | 10 => 0xb160087c00000047b002da0000000000000000000000000000002d0
  | 11 => 0xbc5e07f3800000568f0a12e000000000000000189c0000007e90977c
  | 12 => 0x21e00384001b800000011e000000000001200000000480000000000
  | 13 => 0x4e200a8c0043800a000196000000000001ea00000007a8000000000
  | 14 => 0x2560044c00140013f0027e0000000000000000000000000000000f0
  | 15 => 0x4fa0025c0000002cb001ea0000000000007e00000001f800000038e
  | _ => 0
private def floorBlobB15 : ℕ → ℕ
  | 0 => 0xb3e02ab40159802e5008fe000000000007ee0195001fb806f600910
  | 1 => 0x62001640000000350004e000000000000600000000180000000046
  | 2 => 0xf60058c00000008f000aa0000000000015e000000057800000008c
  | 3 => 0x16fe00aac001f800e500f960008c000000060000c0001b000460006e
  | 4 => 0x10e000dc001a800ab001720007c000000000000a8000000046000c8
  | 5 => 0x45e005dc0032800df00416000bc000000000000d8000000069001c2
  | 6 => 0x2420058400110001f00332000c000000008c0000000280000000000
  | 7 => 0xa3e00b2c0000001d700a02000ac0000000000010000000004000190
  | 8 => 0x40e003cc0000000fb003520009c000000000000700000000200010e
  | 9 => 0x62a002840000000db0060200020000000000000c000000005000370
  | 10 => 0x3360051c003a800d700232004100000000460000000140000000000
  | 11 => 0xb2001dc00000004900082000480000000000000000000000000000
  | 12 => 0x18a00010000000057000e20000000000000000000000000000001e0
  | 13 => 0x5220115c003f800170042200000000000460000000140000000010e
  | 14 => 0x30e005ec000000025002820000000000006000000001b0000000140
  | 15 => 0x1e000c40010000270003e000000000000000000000000000000000
  | _ => 0
private def floorBlobB16 : ℕ → ℕ
  | 0 => 0x107a004cc000000725011ba0043c0000001f800420009a0022000ae6
  | 1 => 0x696007fc0000000400061e0000000000036000000010e0000000168
  | 2 => 0x8e00274002180075000ca000000000000000006000000002800000
  | 3 => 0x13e0061400288012100396000000000000000015000000009000000
  | 4 => 0x3aa0083c008a8011f0031e00000001d80000001b00000000f000140
  | 5 => 0x22e0040c005b800d9002f2000000000000500000000118000000000
  | 6 => 0x1f200434004980113001de000000000000000000000000000000000
  | 7 => 0xce6016b400038020500bc600000018b80000001c0000000090002d0
  | 8 => 0x4920051c0000000ed0046e00000002780000001200000000a200302
  | 9 => 0xace0091c00778045900856000000000001900000000578000000000
  | 10 => 0xce00154001580049000b2000000000000000000000000000000000
  | 11 => 0x73e0171c000000225006b60000000178011800000003f00000000d2
  | 12 => 0x8a0025c002c8009f00042000000000000a00000000230000000000
  | 13 => 0x1b60031c0000000db00166000000015801440000000480000000118
  | 14 => 0x9a0013c001e80059000fa000000000000000000000000000000000
  | 15 => 0x46600694004c800950031a00258001d80000000900000000400005a
  | _ => 0
private def floorBlobB17 : ℕ → ℕ
  | 0 => 0x3a20065400418002b0035a000000016000500000000140000000000
  | 1 => 0x18e006ec000000119002c600254001080000000000000000000005a
  | 2 => 0x1460017c00000003f00136000000006000000000000000000000050
  | 3 => 0x1de00304002f800220018e00000001780140000000050000000005a
  | 4 => 0x5ea0062c00000022b005e6000140036802f40000000bd0000000320
  | 5 => 0x2a20026400348016d002e6000000000000b40000000230000000000
  | 6 => 0xb160093c00538041300966000000015800f00015000300008c000a0
  | 7 => 0x556004740000002810040e0000000378000000240000000168002bc
  | 8 => 0x2560068c008d8006900292000000034001680000000460000000000
  | 9 => 0x1f6003540000000ad001ae000000015801680000000480000000118
  | 10 => 0x88a00d7c0179800c5007a600000000000460001e00118001e000000
  | 11 => 0x5f6009d400f68025d005fe000000000004800040001200020600000
  | 12 => 0x2220063c00288011500346000000000000000000000000003f00000
  | 13 => 0x212006440039800ed0035e00000000000000000600000000460005a
  | 14 => 0x186003a400418005300092000000000000000005000000004600050
  | 15 => 0x7e000ac00000001f0007e000000000000000002000000002300046
  | _ => 0
private def floorBlobB18 : ℕ → ℕ
  | 0 => 0x64920583c084580a3a0422200000000003066028140c198103800000
  | 1 => 0x19200454003f800df0021a000000000000000000000000000000000
  | 2 => 0x35e0031400048010d000b6000000000000000000000000000000000
  | 3 => 0xa02009bc0000003af00802000000000000000012000000006000280
  | 4 => 0x2220014c00000003f00092000000000000000003c00000003000118
  | 5 => 0x7a20095400de8003a0043e00000000000450002800114000ab00000
  | 6 => 0x3a60047c007f8002a003d60000000000015e0000000578000000000
  | 7 => 0x752009b401918029f007da000000000000000000000000000000000
  | 8 => 0x95600fb40000002410031a0000000000000000000000000000000a0
  | 9 => 0x6060010400000002c005460000000000000000000000000000003d4
  | 10 => 0x21e0051c0083800000019a000000000001800000000600000000000
  | 11 => 0x3ee0061c00d48009b002ce000000000001a40000000690000000000
  | 12 => 0x22a003cc0000001190023e0000000000000000000000000000000a0
  | 13 => 0x12e001640000000b1000da0000000000007e00000001f8000000118
  | 14 => 0x920021c00278002c0006e000000000000600000000180000000000
  | 15 => 0xc5a026c403c580115008be000000000007a80122401ea0058b006e0
  | _ => 0
private def floorBlobB19 : ℕ → ℕ
  | 0 => 0xd3203274000000c2900a8e00000000000fc00000003f00000000aaa
  | 1 => 0xee0057c000000073000da0000000000015e000000057800000008c
  | 2 => 0xa3200c5c01d4802f3007ca003c40000000c0002300036000f500000
  | 3 => 0x10a00154001c80057001460002c0000000000003000000002300000
  | 4 => 0x2d20061c0093800ff0016200194000000000000a00000000a100168
  | 5 => 0x7c2007940077800530066a0014c0000003480000000f00001800000
  | 6 => 0x86001fc000680075000aa000000000000000000000000000000000
  | 7 => 0xed60087c007d8029500b2a0019c000000000001680000000f0003de
  | 8 => 0x2cade2b14400000e4292da1616cdc0000000000e40c00000b6701c7f0
  | 9 => 0x6ee00b6401138015600472000d4000000420001b001340006c00000
  | 10 => 0x5660086400af8000000426000000000002300000000a00000000000
  | 11 => 0x2ea0072c000280031002c6000000000000c00000000360000000000
  | 12 => 0xc6002fc00000009f000b2000000000000000000000000000000050
  | 13 => 0x32e0050c003380161001f600000000000118000000050000000005a
  | 14 => 0x8e0008400000001d000760000000000006000000001b0000000050
  | 15 => 0xd4a0249c03bf806cd0139e00aec000000ea0006900492004c900000
  | _ => 0
private def floorBlobB20 : ℕ → ℕ
  | 0 => 0x2a000d40006800190004a000040000000000000000000000000000
  | 1 => 0x23e002dc002980023001a6000bc00000011800000005a0000000000
  | 2 => 0xcfe016ac00cd8025300b5e002fc0000001e0000d800960009000258
  | 3 => 0x115e00e9400000080f0125a0052c000000276001e000c08018000b9a
  | 4 => 0x20a001a4002980045001ae0001c00000011800000005a0000000064
  | 5 => 0x155a019ec00000000b0107e00ee80000005a001bc001c200a6800a8c
  | 6 => 0x2560031c0061800c7002fe000000000000000000000000003000000
  | 7 => 0x40e0050c006c800db002ce000000000000000000000000000000000
  | 8 => 0xe20027c0021800550004800000000c800000002800000004000050
  | 9 => 0x131e01dc403a4801e100be600000000000be0003600299001e600000
  | 10 => 0x3260000000b68015f0029a000000000000000000000000000000000
  | 11 => 0xefa00d640073802750086a000000000000000024000000017a00000
  | 12 => 0x176000000000000cb0027600000000880000000000000000000015e
  | 13 => 0x24a00484007480174001ce00000000e00188000fc0054000000008c
  | 14 => 0x3b6004a400b9800b10035a000000000001900000000578000000000
  | 15 => 0x2c60031c00748014d0032600000000f8006c0000000180000000050
  | _ => 0
private def floorBlobB21 : ℕ → ℕ
  | 0 => 0x2c2006140000000950025e0000000148011800000003f000000008c
  | 1 => 0xd20064400a8800e4000ee000000000001c00000000600000000000
  | 2 => 0x2ea0068400528006300206000000000001900000000578000000000
  | 3 => 0x18e002240000000bf0013e000000017801b00000000600000000118
  | 4 => 0x2ee0050c007c80129000720010400238006c00030001b0005800000
  | 5 => 0x2be0056c0082800b10028e000cc000a80000000500000000500005a
  | 6 => 0x2960029c007e800bf001aa00000002c800500000000140000000000
  | 7 => 0x1ca002dc0002801850023e00194001980000000000000000000005a
  | 8 => 0x15600a3c0000001ed00156000ac001b8008c00000002300000000a0
  | 9 => 0x27a0073c00508010b0036e000000000001400000000500000000000
  | 10 => 0x1420018400000001900146001c000000006c00000001b00000000a0
  | 11 => 0x1300286402df805df000980000000db0013400460026d004d100900
  | 12 => 0x382004b400818008f00382000000000001c20000000578000000000
  | 13 => 0x26a0026400318013d0014e000000003800780000000180000000050
  | 14 => 0x12a0006400000005b0012600000000980000000000000000000008c
  | 15 => 0x2c60054c0091800730027e000000000001680000000460000000000
  | _ => 0
private def floorBlobB22 : ℕ → ℕ
  | 0 => 0x1f6002740000000ad001ae000000015801680000000480000000118
  | 1 => 0x8840045800d70016e0000000000007e00384001f800af00000
  | 2 => 0x15c0000000910011e00000000000000000a000000002300000
  | 3 => 0xccc0000002570009e000000000000000083400000020d001e0
  | 4 => 0x77c0033800c10032e00000000000180002d000600009000000
  | 5 => 0x1964000b8029b003ce0000000000007e001b0001f8006000000
  | 6 => 0xb9c0000003d30093e000000000000000060000000018000060
  | 7 => 0x37cc00ad8000000fb200000000000d6600ad403598023700438
  | 8 => 0x85400578015900252000000000001e00000000780000000000
  | 9 => 0x6540000000e70023e000000000000000000000000000000000
  | 10 => 0xe940031800050054e0000000000064a000000192800000006c
  | 11 => 0xb9c00000049300922000000000003000000000c00000000060
  | 12 => 0x4a400000001700116000000000001180000000460000000060
  | 13 => 0x10373c4d03bd5dd2c0f06923c00000e7548f7a040421f62b12570
  | 14 => 0xe940000002a70000a0018c00000000000c940000003250006c
  | 15 => 0x2b4000000043000ee0002c0000000000000000000000000000
  | _ => 0
private def floorBlobB23 : ℕ → ℕ
  | 0 => 0x854000000115000200013c000000000003c00000000f000000
  | 1 => 0x103734d2478001f7abba2681c00003ec56202111ef4073aa12570
  | 2 => 0x1c0c0000001ef005360005c0000000c0000fc00360003f00000
  | 3 => 0x2dc0000001970031e000000000000d200000003c0000000000
  | 4 => 0x37cc0000007d9003400056c00000046e01acc015a806b300438
  | 5 => 0x77c0000000c3001020031c00000012000300005a000c000000
  | 6 => 0xa2c00000003700386002d80000001ea001f8009d8007e00000
  | 7 => 0x56400000019d003a2000000000000000014000000005000000
  | 8 => 0x37fc00000062100d100000000ea000b0014c802cb005f0009f0
  | 9 => 0x3a540361800da02e1e00000000000e580000003300000000000
  | 10 => 0x1a4000000087000a6000000000000000000000000000000000
  | 11 => 0x274c0079804cc0081600000002c80d70013b002f08000000ca8
  | 12 => 0x11400000005900106000000002000000000000000000000000
  | 13 => 0x381c00000037c00c420000000ea00be001658029900058009f0
  | 14 => 0x258c00000040b0021e003cc002c80000017840276006b800ca8
  | 15 => 0x3a0c00000170301a3a01b0c0000000000198000000072c00000
  | _ => 0
private def floorBlobB24 : ℕ → ℕ
  | 0 => 0x2b3c0000002af00a7e004f0000000af000b1c02bc0031600000
  | 1 => 0x10dc0000001d30027800000003e0009a0069000d80021c002f0
  | 2 => 0x32c000000137003f6000000023800f00000000300000000000
  | 3 => 0x10b4000000138003a600000003e00438006c000d20004d002f0
  | 4 => 0xa6008740029801b50035e00000000000000003600000000cb00108
  | 5 => 0x7e0019c0007800970001e000000000000000010000000003f00000
  | 6 => 0xde0061c00000008f00522000000000000000000000000000000000
  | 7 => 0x2b400000006d0010a00000000000000000c000000003800060
  | 8 => 0x20e0079c003f800d900366000000000001a40019000690005000000
  | 9 => 0x60400598011d0009600000000000000000b400000002800000
  | 10 => 0xae004e400018016f0033e00000000000000000000000000000006c
  | 11 => 0x5ce00c5c00000044b00886000000000000000011800000005000180
  | 12 => 0x2be005d4001580177003be0000000000023000000008c0000000000
  | 13 => 0x8001dc001180029000e6000000000000000000000000000000000
  | 14 => 0xa2003c40000001030026e000000000000000000000000000000000
  | 15 => 0x161202f5c00a98002100ea6000000000014c80000005320000000144
  | _ => 0
private def floorBlobB25 : ℕ → ℕ
  | 0 => 0x18a004e40000000e9001f2000000000001200000000480000000000
  | 1 => 0x3a600ef4000000019002e6000000000003020061800c0801ad00240
  | 2 => 0x256003d4001d8024700496000ec00000006000280001b000af0018c
  | 3 => 0xee001fc00148002f000f2001500000000000000000000000000000
  | 4 => 0x306007bc0000000f700196001ac000000000001e00000000a800000
  | 5 => 0x760010c00010007d00116000000000000460000000140000000000
  | 6 => 0x76007f40003000c9002520007c00000006000000001b0000000000
  | 7 => 0x1ce0048c0000000f900166000a40000000000008c000000028000d8
  | 8 => 0x35a6068d403e980b180245a00f20000001928039f0073000e7c00438
  | 9 => 0x87a0108c00000036b00c4a000000000004200000001290000000000
  | 10 => 0x350e0829c0000004aa0286600f38000001c2a03f00080c01180009b4
  | 11 => 0x2075e2fd84000008c970da0e019c400000c0f01d4903af40991200000
  | 12 => 0x53e01ce400000019500bbe000000000003000000000f00000000000
  | 13 => 0x143202ac40000005600115e00530000000a1e0154003408061e001e0
  | 14 => 0x26e0036c001580117002fe000000000000000010000000004000000
  | 15 => 0xe60019c0007800310016e000000000000000000000000000000000
  | _ => 0
private def floorBlobB26 : ℕ → ℕ
  | 0 => 0xca005dc0000001970047e000000029800000012000000006000060
  | 1 => 0xde0042c00178003b001e6000000001800500000000118000000000
  | 2 => 0x136012e400010031b009160000000070000000000000000000000d8
  | 3 => 0x1ee202314000000c2701e8e0000001448000000000000000000005a0
  | 4 => 0xfa00274000880010000fe000000010000a00000000230000000000
  | 5 => 0x30005f400000010f0038e000000000000d80000000300000000000
  | 6 => 0xf9e0316c00000031300b3e0000000ce00af00156002648009a00d20
  | 7 => 0x20400218008f0009e0000c0001000000007000000002000000
  | 8 => 0x4160061c0000000ff00116001340023800000012000000006000000
  | 9 => 0x2e001f4001280095000c2000080000000000000000000000000000
  | 10 => 0x120016400000008d000fe000000000000000000000000000000000
  | 11 => 0x1e20073c000000129001ae000000000001900000000640000000000
  | 12 => 0x2ae027fc000000501000400000000b20013400ae0023b804e300830
  | 13 => 0x36e20631402ee8003d025f600000029401b120408005438025802304
  | 14 => 0x107e01d240000004bc00fee0000000e800d200108402a00000000a90
  | 15 => 0x5b20113c0000002f80039e000000040004380064000d20004200380
  | _ => 0
private def floorBlobB27 : ℕ → ℕ
  | 0 => 0xa6005ec007f8010b0008e00000000000000001e00000000d800028
  | 1 => 0x3be0080c00d180305003fe00000000000300004e000c0001b900000
  | 2 => 0x35a004ec0043800cf002e6000000000000000000000000002a00000
  | 3 => 0x37e004440000001030036e000000000000000004800000001500000
  | 4 => 0x30a005040000001230021600000000000000001a40000000d900060
  | 5 => 0x1d60020c00198005c001f2000000000000d20000000348000000000
  | 6 => 0x3e60030c002e800db00336000000000000000000000000000000000
  | 7 => 0x1be006340000001ab0024200000000000000000e000000004000000
  | 8 => 0x2de004b4000000061002a20000000000000000000000000000000c0
  | 9 => 0x21a003e400238000d000ba000000000000f0000c8003c0003f00000
  | 10 => 0x44a004a4004a8007f0049a0000000000023000000008c0000000000
  | 11 => 0x22e0040c0000000cb0022e000000000000000000000000000000000
  | 12 => 0x93600c8c00000008300946000000000000000000000000000000000
  | 13 => 0x1f600464001d8000000166000000000001800000000600000000000
  | 14 => 0x15f2022d40133801110111e0000000000143c00000050f0000000144
  | 15 => 0x8b2015bc0000002f7006f2000000000004800000001200000000000
  | _ => 0
private def floorBlobB28 : ℕ → ℕ
  | 0 => 0x660017c00000000b00046000000000000600000000180000000000
  | 1 => 0xbf20387c00000037b0098e00000000000a1e0122402878058b007e0
  | 2 => 0xea0017c001180053000c60005c0000000000005400000002300000
  | 3 => 0x1b200604001e8017700098000d40000000000012000000007000000
  | 4 => 0x3a60075c00000012d00456001c4000000000000f000000008c0006c
  | 5 => 0xb20008c00098000000082000000000000460000000140000000000
  | 6 => 0x25a0059400000008b001c6000000000000c00000000360000000000
  | 7 => 0x301e0331c0000006df01b820055c000000000004e00000001a0004a4
  | 8 => 0x48a0081400018003c0038e000000000002300000000a00000000000
  | 9 => 0x166005a40000000e50016a000000000000c00000000360000000000
  | 10 => 0x36760917c00000198c02956015b0000001cfc03d8008480133800ec4
  | 11 => 0x67e0070400338014700556001540000001800012000780007e00084
  | 12 => 0x10a0020400000006b001060008c0000000000007800000004600000
  | 13 => 0x19e002340009800040013e000a40000000d20007000438002000000
  | 14 => 0x186006740000001c70014e000ec0000000c000060003c00020000f0
  | 15 => 0x161a02acc00000002b01102006700000009920108403138054f00168
  | _ => 0
private def floorBlobB29 : ℕ → ℕ
  | 0 => 0x26e004d4000b801e30014e0000000000006c001a40018000b800000
  | 1 => 0x3460040c0021800ff0027a00000000000000000d800000006800000
  | 2 => 0x3ba004640000000ad004ae000000000000b00007800280006000000
  | 3 => 0x10600534003a80237000e2000000000000500000000118000000000
  | 4 => 0x5e0010400038006300126000000000000000000000000000000000
  | 5 => 0x20a004a4000000153002e2000000005800000006000000002400000
  | 6 => 0x153a0265c00e68010700d9600000000000f1800168033c0006400000
  | 7 => 0x30e008fc002480154003820000000000028000000008c0000000000
  | 8 => 0x18a0044c0000000b30035e00000001d800d80000000300000000000
  | 9 => 0x2e36086d400000154b01ec60000001fe01ef003e8006c48021003500
  | 10 => 0xfe0017c00068005500106000300000000000000000000000000000
  | 11 => 0x12e0020c00000003700116000000001000000000000000000000000
  | 12 => 0x2020065c004080127001c2000e00000000500000000140000000000
  | 13 => 0xda0014400000007300106000000000000000000000000000000000
  | 14 => 0x212006040000000a3001d60006c0002801400000000500000000000
  | 15 => 0xc2001bc000980097000ae000000000000000004800000002d00000
  | _ => 0
private def floorBlobB30 : ℕ → ℕ
  | 0 => 0x3560053c0000000b10032e00000000b8009a000b4001f8008700060
  | 1 => 0x292001ec002780175002b6000000032000b40000000230000000000
  | 2 => 0x266002340000000cb0035e000000017800780000000180000000000
  | 3 => 0x144a032cc00000001f00cae0000000a100e100114802bc0011300a30
  | 4 => 0x11c00000000f0000000000000000000001c8000000030000c6
  | 5 => 0xa7c0059800db00014000000000003000114c00c0001a40056a
  | 6 => 0x89c004c802b5001020000000000007e008c0001f801ea00000
  | 7 => 0x4c4000000031000fc00000000000000003480000000d200000
  | 8 => 0x23fc00cb805470100600000000000aaa031b002aa804e000dec
  | 9 => 0x9dc001f8006b0040e000000000000c00000000300000000000
  | 10 => 0x514000000035002c2000000000000000000000000000000000
  | 11 => 0x2eac008f8006300d0600000000000c0801bd0030200237008fc
  | 12 => 0x67c00000014f0006a000000000000000000000000000000000
  | 13 => 0x8fc0000000910004a000000000005880016001fe0005000410
  | 14 => 0x36c0000000090017a000000000001a40000000690000000000
  | 15 => 0x11c0000000000001e0000000000006000000003900000000c6
  | _ => 0
private def floorBlobB31 : ℕ → ℕ
  | 0 => 0x8fc000000006001220011c0000000a000888002c001c80012c
  | 1 => 0x234c01528073301356008e4000000e40017c004020053200000
  | 2 => 0x2eac00000023f000ae0047c00000046e01810037a00604008fc
  | 3 => 0x234c011c809ab00e6600a94000000a640201002f80072000000
  | 4 => 0x81c0000000eb0001e000fc0000000000018000000006000000
  | 5 => 0x96400000008100602002640000003d4000fc01180003f00000
  | 6 => 0x23fc00000080300a7e0065c0000009c00155406360055500dec
  | 7 => 0xa7c00000007c00186002cc000000348006000229801800056a
  | 8 => 0x254c00bc800e70001e00000005b008700326001e000500012fc
  | 9 => 0x47c0000000c70005000000000800000002bc0012000c800048
  | 10 => 0x277400728001900e2e00000013600b4001f1402760025200c1c
  | 11 => 0x8ec0000001c70023e00000000000000003000000000d800000
  | 12 => 0x4840000000c80018e000000000001900000000578000000000
  | 13 => 0x27740000007cd00570003840096804a4013b003e2805a000c1c
  | 14 => 0x254c00000000100016005e4005a00a0000f00064c00438012fc
  | 15 => 0x2a4c00000027f00cea000000208008e802bc001c8004ec01248
  | _ => 0
private def floorBlobB32 : ℕ → ℕ
  | 0 => 0x464000000083000000000000360010e00180009300078001e6
  | 1 => 0x3a0059c0047801210000000000000000000002a00000000d800014
  | 2 => 0x4d400000010b00000000000000000000021c0000000d800000
  | 3 => 0xa6001ac00090006300106000000000000600010000180003800000
  | 4 => 0xaa0026c00098008d00022000000000000000015000000006200000
  | 5 => 0x20ce030a400000078f01fee00000000000000002a00000000c400000
  | 6 => 0xdb160cd840c3080948067ea000000000040881425010220290005ffe
  | 7 => 0x24a00644000d80025002f6000000000000c00000000300000000000
  | 8 => 0x9de011ec00000012f00a020000000000007e00000001f8000000000
  | 9 => 0x82600eec0066800900057e000000000003f0004b000fc0012900000
  | 10 => 0x6c200a640035802880054a00000000000460000d801180003600000
  | 11 => 0x1d60071400000008f0019e000000000000600000000180000000000
  | 12 => 0x7e0013c0001800000005e000000000000600000000180000000000
  | 13 => 0x1be004940000000900022e000000000001ea00000007a8000000000
  | 14 => 0x95a04584000000761001be00000000000c30012c005d0005a101098
  | 15 => 0xf400000002b000000001c0000000000007800000003000000
  | _ => 0
private def floorBlobB33 : ℕ → ℕ
  | 0 => 0x15ea0200c0165802d70048200184000000d2001a5c03b10074d00000
  | 1 => 0xf600954000000073000d2000040000000fc0042000460016500000
  | 2 => 0x102001ac00010000c001520000000000008c0000000280000000000
  | 3 => 0x16e0061c00000004500282000640000000c00008c00360002800000
  | 4 => 0x33fe08aa40000008350275e017e400000238c042400a280137a00000
  | 5 => 0x6e001fc0000000b30004e00094000000060000c0001e0003800000
  | 6 => 0x155e027840000006d50100600a34000000b3600f5004f5005280069e
  | 7 => 0x18e0044c000000119002de00000000000000000e000000004000000
  | 8 => 0x102009a40000000f90014e00000000400118003c0003f0017800000
  | 9 => 0x1fa005ac0002000db00312000000000001900000000578000000000
  | 10 => 0x1e20062400000001200306000000000001b00000000600000000000
  | 11 => 0x5ea00ca400000022400512000000000004b0000c001068003c00000
  | 12 => 0xba004f400000018d0013e0001800000006c00120001b0006800000
  | 13 => 0xb60037400000017300332000000000000500000000140000000000
  | 14 => 0x10f6024d40000000060104e0000001be009d801b4801f8002eb00fae
  | 15 => 0x67a00a440000000fe00592000000032003de004ec00c08003c0034e
  | _ => 0
private def floorBlobB34 : ℕ → ℕ
  | 0 => 0x61c005a800b7001f6000000000000fc00380003f000c000000
  | 1 => 0x4440000001390007e000000000000a0003600028000d800000
  | 2 => 0x95c004380327003d600000000000520008c00148001ea00000
  | 3 => 0x2c7c0000008e3000a60000000000017a02760005e809d800000
  | 4 => 0x2cc00118000b0018e000000000000d2004a40034800900014a
  | 5 => 0x2c6c00000030000b1e000000000009000120002400048000000
  | 6 => 0x27c001e800cd0001e0000000000015000230008a0007e0018c
  | 7 => 0x2c7c0000000040140a000000000013b0002f404ec000bd00000
  | 8 => 0x44400000003f001be000000000001b000140006c0005000000
  | 9 => 0x27c00000000f0019a000f40000000fc004500046000a80018c
  | 10 => 0x2cc0000000c70017e0008c000000120001a40094800690014a
  | 11 => 0x95c00000011b0064e0021c0000003d400a4001180029000000
  | 12 => 0x61c0000000fb00166002d4000000180001f800700007e00000
  | 13 => 0x129c0000004010009e00000000f8008c00a80001f8031000000
  | 14 => 0xb1c00000032b0003a000000044000d8007a800b800230002a8
  | 15 => 0xb1c00000004e006b600000004400460005c000f50006c002a8
  | _ => 0
private def floorBlobB35 : ℕ → ℕ
  | 0 => 0x129c00000004f0072200000000f80620000fc01500004600000
  | _ => 0
def floorBlob (i : ℕ) : ℕ := (if i < 288 then (if i < 144 then (if i < 64 then (if i < 32 then (if i < 16 then floorBlobB0 (i%16) else floorBlobB1 (i%16)) else (if i < 48 then floorBlobB2 (i%16) else floorBlobB3 (i%16))) else (if i < 96 then (if i < 80 then floorBlobB4 (i%16) else floorBlobB5 (i%16)) else (if i < 112 then floorBlobB6 (i%16) else (if i < 128 then floorBlobB7 (i%16) else floorBlobB8 (i%16))))) else (if i < 208 then (if i < 176 then (if i < 160 then floorBlobB9 (i%16) else floorBlobB10 (i%16)) else (if i < 192 then floorBlobB11 (i%16) else floorBlobB12 (i%16))) else (if i < 240 then (if i < 224 then floorBlobB13 (i%16) else floorBlobB14 (i%16)) else (if i < 256 then floorBlobB15 (i%16) else (if i < 272 then floorBlobB16 (i%16) else floorBlobB17 (i%16)))))) else (if i < 432 then (if i < 352 then (if i < 320 then (if i < 304 then floorBlobB18 (i%16) else floorBlobB19 (i%16)) else (if i < 336 then floorBlobB20 (i%16) else floorBlobB21 (i%16))) else (if i < 384 then (if i < 368 then floorBlobB22 (i%16) else floorBlobB23 (i%16)) else (if i < 400 then floorBlobB24 (i%16) else (if i < 416 then floorBlobB25 (i%16) else floorBlobB26 (i%16))))) else (if i < 496 then (if i < 464 then (if i < 448 then floorBlobB27 (i%16) else floorBlobB28 (i%16)) else (if i < 480 then floorBlobB29 (i%16) else floorBlobB30 (i%16))) else (if i < 528 then (if i < 512 then floorBlobB31 (i%16) else floorBlobB32 (i%16)) else (if i < 544 then floorBlobB33 (i%16) else (if i < 560 then floorBlobB34 (i%16) else floorBlobB35 (i%16)))))))
private def assignBlobB0 : ℕ → ℕ
  | 0 => 0xc0000c0400c0300000004020000000002008120100300c04048000000000800000000040200000
  | 1 => 0x416058010000000000000000000000000000000000000001000000000e00c02000030080000803
  | 2 => 0x1004010040100401004010040100000004000000000401004010000e0580100401
  | 3 => 0x400000000040100000000010000000000000010040100800000010040100402000000000000001
  | 4 => 0x412034040181204804040160586c1340d0584f0f03c0344b0f0250000000000000000000000000
  | 5 => 0x10020181204804094250880e058161340d010160f44c034250944c0000000001004040000000016
  | 6 => 0x183d0f4040101204800000000040200000000000000100801004120100002004000020080100432
  | 7 => 0x4800000000000000800000030040100801000080100300432008020041204804048080041608802
  | 8 => 0x2000000040200003004020200200003008000200200000008010480204003008010480200812
  | 9 => 0x330330104e32cca32433138c80f8550980c0306f034c731833314c430c6e308c11b4260980000000
  | 10 => 0x801060040000801003010010043201004018721440405c3e0f80c0300d058711c0560101613ccd
  | 11 => 0x80100000c32010040045915c04040170200303004010ce144131d0501cc0c000000000000000
  | 12 => 0x3441b34076004cf1d401004040000000c00000080100000c0405c0800c03000000100000c1801000
  | 13 => 0x1b038010041d14801004000780600400000000040000401018010000e0041d004010780600400
  | 14 => 0x600401000000000000000000010040000001004010000600000000000040e004010180100400
  | 15 => 0x4010040000000004010040100000000060040000000004010380100401
  | _ => 0
private def assignBlobB1 : ℕ → ℕ
  | 0 => 0x10000000000000000000000000000000040100001000000000100401004010040000000
  | 1 => 0x35c79358d51001b350d334801004011dc3f018010000000000000000000000000000000000000000
  | 2 => 0x1f00601821010000040000000004010180100400000000000e1001d1ec010041e0fc060040000000
  | 3 => 0x40e0040100401018060040100406000000001b0387806c1b0081d148010040d0081e
  | 4 => 0x80e004010080201806004210100000000000000000100000000000000000401004010000001801
  | 5 => 0x401004010000000000000000040100401004010040201806000000000100402
  | 6 => 0x100401000000000000001004010080100401008000000000000
  | 7 => 0x3740d010dc36cda3647e0344b3607d00000000000000000000000000040000000000000040000001
  | 8 => 0x74ed3b0eb034020783f3a8e91fc04040101e82f028003a0e739822394e438ce20340d384e037cde
  | 9 => 0x4010040000000000000000000401004010180600401010060000000000038402000d
  | 10 => 0x40102142f00c0306c1b0880d038f53d0220101d3ccf23c4840101e3c0ef3b88303410208810e000
  | 11 => 0x10040100801004210080601800020040000000423008020380114c4300806018f610404
  | 12 => 0x41b054020380114c0401006018f710404040250200000000000000000000001004010000000000
  | 13 => 0x800000000000100402000000200400000004010080200401104040180605c0800c03
  | 14 => 0x402000000000000000000020000000401008000000800000004010080200401060040181702000
  | 15 => 0xcc0d400ff3f8fd3f05e3ecfa3e4f8160540985d0000000000000000000000001000000000000400
  | _ => 0
private def assignBlobB2 : ℕ → ℕ
  | 0 => 0x10040791444d12444134410f438550980c1080c4350c42c860350a4250841d06035054110340901
  | 1 => 0x10000000801000000010051c010040180646d1a01010040870200c0300e46518158040751745915
  | 2 => 0x392a4a5280101d49d26495240101e48d224852004d1f4791d160260300000000000000000100401
  | 3 => 0x100601817020030300108c430100e4c12f010040192e4b52c0101005d2b020100300c06c8810c22
  | 4 => 0x4c9310101005c500200c000000000000000000000040100800000080100000001004040080100418
  | 5 => 0x6004000000200300c0108c0401001164570100604017020030300108c150100e22d33010040188a
  | 6 => 0x20000000106004000000200300c0108c0401001084180100605c0800c0000000000000100000001
  | 7 => 0x4f13b2353a4e5384dc8c4d9354d00000000000000000000002000000000000400004020000300000
  | 8 => 0x5414f5385a0754d5314b528450794952147518450414551143244901108f23942169415013f4f93d
  | 9 => 0x5401004180b00605c3400c0c08c15005565542c010062515454c45041525443411044108932480e
  | 10 => 0xb006040980d00a00c0c0b02c5695925c10561570d08925895000000000000000010000000400001
  | 11 => 0x20000001505c0800c030000000000010000000000404000000200000c0108c150100126899
  | 12 => 0x84000d4270000000000595640b5635882d5856057c095795d570210000056c1c070000000000000
  | 13 => 0x100000004140000b0000003d6c0056b0840002c270000003d6a0b5695a00959d66
  | 14 => 0xf5cc0900572118070000b170000000003d7126c095c16f024025b96d118070001c0701c00000
  | 15 => 0x574118090000b0700000000000000000000400000000000000009050070000b000000000300000
  | _ => 0
private def assignBlobB3 : ℕ → ℕ
  | 0 => 0x80100000000030000002402050090080b0000000003000000000f0097502402
  | 1 => 0x4000000000000000000000000802000000000000000008020081401c0202c0000000
  | 2 => 0x24000d42709c00000006198561183609810b5805fd7e5f4090097c5ed7a5e45b015785dd7627000
  | 3 => 0x500102c00000000000003d8e0258d274090000b09c00000000000003d8c0b58b628090098962187
  | 4 => 0xc0003d9865c4800996655940a40264d926445b0901c6418f000000000000000000000000000001
  | 5 => 0x24140240202c000000000c000000003d9b024020099a664470080b1700000000
  | 6 => 0x802050090080b000000000300c0003c020099e024020099d6709e0900b07000000000000000001
  | 7 => 0x200800000000000002402008140240202c000000000000000000000900800000000000000009
  | 8 => 0x6b1ab6a9a927c0d6a1a7699a56902468da2685a067c6507c64000000000000800000000000000000
  | 9 => 0xf6fdbe0d9bd6f1bb284026e9b96e1b704c356d9b56d02f0280a029b36c9b1281b06bdae6b40d
  | 10 => 0x1050090080000000000000000003dc202402705c011c1302c270000000003
  | 11 => 0x741cf0bc0300c0303c60739cd28c22731cb728a2091c9721c771824071c5711c30e0250300000000
  | 12 => 0x100800000000000000009008140240202c000bc0800c030000f055d575002009d3749d104c0b
  | 13 => 0x24020081411c0202c000200300c0303c02009da76402009d875dd604c0b294a4020030000000000
  | 14 => 0x70080000000000090080205018008000000800c00000000000000009008000000200000
  | 15 => 0x7b1eb17dea7a5e879de6091e5791e3789e1179e077dde775dc2985476c5d00000000000080000000
  | _ => 0
private def assignBlobB4 : ℕ → ℕ
  | 0 => 0x300f7fdfe0d8367f5fc7edfa04df97e1f77d8130d5f57d1f32a0a703042029f27c5f07bc5f7b9ed
  | 1 => 0x1050090080000000010000000f81a050d804812038081302e018000802803
  | 2 => 0x85a150200a0300c03c6085213848ab8461083e0e04e0d8320b8281307209822072a8a90300000000
  | 3 => 0x1008000000400000024020501804c0b1880800c0300c0f0561b86861012198621704c0b
  | 4 => 0x9008020501804c0b1880800c0300c0f05402886201840487e1e8741302e1c2b00800c0300000
  | 5 => 0x8000000000007008000200000009008020501804c000000800c0000002000090080002000
  | 6 => 0x8be2e0c0000001f02803000008b4638b22b0de2a8a6280162789a250a00589223888000000000000
  | 7 => 0x68020640000003000008dc028d82800a350c0000001f00c00002340de338c8058c6300a002
  | 8 => 0xa3f0c0070002e00c00000498f8488f63c014028ee3a0a0058e6380c0000002e028030000000000
  | 9 => 0xa430a0059083001c0000c03000000080700003000030081a0081901c0000c00000159040290028
  | 10 => 0x8000000201c030081a0081901c03000050080700803000030081a0081901c0000c030001591002
  | 11 => 0x9525301c0007c0a0280094863946500de4f93a4d0a4059324b92a4912a4891e469140707c0a0280a
  | 12 => 0x1a008190000000c000025e00a5d2b802970ad01c00028030000096c3796a590165895e5601655
  | 13 => 0x16699a0070142e00c03126671200599a650a40299263988299866097c680b80a00c030000000000
  | 14 => 0xa6f9b8299b4af01c0300c030000201c0200c0000c0206802064070080300c000566c008029ae6a
  | 15 => 0xc402000000080700c02068020640700c030000201c0200c0300c0206802064070140300c159c002
  | _ => 0
private def assignBlobB5 : ℕ → ℕ
  | 0 => 0xa1684a0cb107c1f07c31a0a81a027f9f82a9f67c9ee7a092799e2779d8b09d6749ce721941f9c464
  | 1 => 0x6802064070080300000a4002a3e8e0168da300701c0a00c03a2cb4a2a892cc05a2287a18b2
  | 2 => 0xa7a9d2e69ca6cb80280300c49a68b70aa99a62970aa96a569419a93a4a910e02e2d8b50c40000000
  | 3 => 0x56a40a402a8ea219aa1a803800c0300c000080700800000030081a0081901c0500c030569f01402
  | 4 => 0xa9807002a50e40a02802000000080700002068020640700c030000201c0200c02068020640700c03
  | 5 => 0xadc070143a0280019eb6016b5ad005aceb201c05ac43a02800ac2afabaadab005aaeaaaa405aa2a7
  | 6 => 0x16bf016be080051a81101c69af405016bcaec05aeab90ec050e43902803008070081100c05ae005
  | 7 => 0xb26c8b1c4ab1ac5b10bab0ec22f0310140700c0508011016c1016c00801102807014200141101c03
  | 8 => 0xc05b5c05b58200143a0280719ed501405b52d3016d2b44bd016d00e80ab3eceb342ab32cbb2805
  | 9 => 0x141101c0301402b7805b74200146a04469016dc01405b6eda12ad9b60682fcbe0c4030080700803
  | 10 => 0x2ae90aae8b9c05b9ae50aee4b8c3b016e2b84110080700c0508011016e0016df080030440701420
  | 11 => 0xec110acc00442abc6f00aeef0eeee044390442b1ac0504411046ed016ec0aeeb1ac05ba811044bb
  | 12 => 0x2b
  | _ => 0
def assignBlob (i : ℕ) : ℕ := (if i < 48 then (if i < 16 then assignBlobB0 (i%16) else (if i < 32 then assignBlobB1 (i%16) else assignBlobB2 (i%16))) else (if i < 64 then assignBlobB3 (i%16) else (if i < 80 then assignBlobB4 (i%16) else assignBlobB5 (i%16))))
def hardRuleAt (i : ℕ) := (assignBlob (i/32) >>> (10*(i%32))) % 1024
def hardDecode : ℕ → ℕ → Certificate
  | 0,_ => []
  | fuel+1,x => if x=0 then [] else ((x >>> 10) % 65536,hardRow (x % 1024)) :: hardDecode fuel (x >>> 26)
def hardCert (k : ℕ) : Certificate := hardDecode 56 (hardBlob k)
def hardFloor (k : ℕ) (c : Cell) : ℤ := let x := (floorBlob (k-193) >>> (19*c.val)) % 524288; if x % 2 = 0 then (x/2:ℕ) else -((x/2+1:ℕ) : ℤ)
def coarseCount : ℕ := 193
end PentagonGeneral

-- AdjFrozen

namespace PentagonGeneral
open Finset

def factorCell (e : EIx) := cix ((0x670560950890780cbaed >>> (4*e.val))%16)
private theorem triData : ∀ i : Phase,
    factorCell (tri0 i)=excCell i ∧ factorCell (tri1 i)=coreCell (i+3) ∧
    factorCell (tri2 i)=coreCell (i+2) ∧ tri0 i ≠ tri1 i ∧ tri0 i ≠ tri2 i ∧ tri1 i ≠ tri2 i := by decide +kernel

/-- The additional triangle consists of C3,T0,T1. -/
def extraOn (e : EIx) : ℤ := if e=20 ∨ e=7 ∨ e=9 then 1 else 0
def extraFactor (e : EIx) : Cell := if e=20 then 8 else if e=7 then 11 else 10
def extraRow (r : ProofRow) : ℤ := match r with
  | .triExtra => 1
  | _ => 0

private theorem atom_affine (r : ProofRow) (co : coarseRow r=true) (s : Cell → ℕ) (e : EIx) :
    r.ec s e = r.ec (fun _ => 0) e +
      (r.ec (fun _ => 1) e-r.ec (fun _ => 0) e-extraRow r*extraOn e)*(s (factorCell e) : ℤ) +
      (extraRow r*extraOn e)*(s (extraFactor e) : ℤ) := by
  cases r <;> try contradiction
  all_goals try simp [ProofRow.ec,extraRow]
  case triExtra =>
    by_cases a : e=20
    · subst e; simp [extraOn,extraFactor]
    by_cases b : e=7
    · subst e; simp [extraOn,extraFactor]
    by_cases c : e=9
    · subst e; simp [extraOn,extraFactor]
    · simp [a,b,c,extraOn]
  case tri i =>
    obtain ⟨p,q,r,x,y,z⟩ := triData i
    by_cases a : e=tri0 i
    · subst e; simp [x,y,p]
    by_cases b : e=tri1 i
    · subst e; simp [x.symm,z,q]
    by_cases c : e=tri2 i
    · subst e; simp [y.symm,z.symm,r]
    · simp [a,b,c]

private theorem affine (L : Certificate) (co : L.all (fun wr => coarseRow wr.2)=true)
    (s : Cell → ℕ) (e : EIx) :
    eWeight L s e=eWeight L (fun _ => 0) e +
    (eWeight L (fun _ => 1) e - eWeight L (fun _ => 0) e - wsum L extraRow*extraOn e)*(s (factorCell e) : ℤ) +
    wsum L extraRow*extraOn e*(s (extraFactor e) : ℤ) := by
  induction L with
  | nil => simp [eWeight,wsum]
  | cons z L ih =>
    rcases z with ⟨w,r⟩
    simp only [List.all_cons,Bool.and_eq_true] at co
    change (w:ℤ)*r.ec s e + eWeight L s e = _
    rw [atom_affine r co.1, ih co.2]
    simp only [eWeight,wsum]
    ring

/-- Two evaluations with constant sizes determine every edge coefficient of
these 130 combinations of the basic inequalities. -/
structure Frozen where
  base : ℕ
  slope : ℕ
  extra : ℕ

def packedDigit (p n : ℕ) := (p >>> (24*n))%16777216
def cBase (F : Frozen) (e : EIx) : ℤ := (packedDigit F.base e.val : ℤ)-8388608
def cSlope (F : Frozen) (e : EIx) : ℤ := packedDigit F.slope ((0x55555555555555555555555555555544533522511500521043 >>> (4*e.val))%16)

def freezeOK (F : Frozen) (L : Certificate) : Bool :=
  decide ((F.extra : ℤ)=wsum L extraRow) &&
  (List.finRange 50).all fun e =>
    decide (cBase F e=wsum L (fun r => qec r (fun _ => 0) e)) &&
    decide (cBase F e+cSlope F e+(F.extra : ℤ)*extraOn e=wsum L (fun r => qec r (fun _ => 1) e))

def frozenEdge (F : Frozen) (s : Cell → ℕ) (e : EIx) :=
  let z := cBase F e + cSlope F e*(s (factorCell e) : ℤ) + (F.extra : ℤ)*extraOn e*(s (extraFactor e) : ℤ)
  if 30 ≤ e.val ∨ z < 0 then z*((s (fastPair e).1*s (fastPair e).2 : ℕ) : ℤ) else 0

private theorem frozenEdge_eq (F : Frozen) (L : Certificate) (s : Cell → ℕ)
    (ok : freezeOK F L = true) (co : L.all (fun w => coarseRow w.2)=true) (e : EIx) :
    frozenEdge F s e=edgeLower s L e := by
  simp only [freezeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := List.all_eq_true.mp ok.2 e (by simp)
  simp only [Bool.and_eq_true,decide_eq_true_eq,qec_eq] at h
  change cBase F e = eWeight L (fun _ => 0) e ∧ cBase F e+cSlope F e+(F.extra : ℤ)*extraOn e=eWeight L (fun _ => 1) e at h
  have he : eWeight L s e=cBase F e+cSlope F e*(s (factorCell e) : ℤ)+(F.extra : ℤ)*extraOn e*(s (extraFactor e) : ℤ) := by
    rw [affine L co s e, ←h.1, ←h.2, ←ok.1]; ring
  simp [frozenEdge,edgeLower,edgeCap,fastPair_eq,he]

def frozenTest (F : Frozen) (s : Cell → ℕ) (L : Certificate) := decide (budget L s < sumE (frozenEdge F s))

theorem frozenTest_eq (F : Frozen) (s : Cell → ℕ) (L : Certificate)
    (ok : freezeOK F L = true) (co : L.all (fun w => coarseRow w.2)=true) : frozenTest F s L=testCoarse s L := by
  simp [frozenTest,testCoarse,funext (frozenEdge_eq F L s ok co)]

end PentagonGeneral

-- AdjFrozenData

namespace PentagonGeneral
private def freezeB0 : ℕ → Frozen
  | 0 => ⟨0x7fff857fffc87fff858000008000008000007fffc87fffc88000007fffc88000007fffbd8000007fffc87fffbd7fffc88000008000007fffc87fffbd7fff4d7fff4d7fff4d7fff4d7fff4d7fff4d7fffbd7fffbd7fffbd7fffbd7fff4d8000007fff858000007fff907fffc87fff907fff857fff4d7fff857fffc88000007fffc87fffbd8000007fffc88000007fffc88000007fffbd,0xb,11⟩
  | 1 => ⟨0x7ffeaa8000007ffeaa8000008000008000007fff488000007fff977fff978000007fff628000007fff487fff627fff487fff977fff977fff977fff627ffe417ffe417ffe417ffe417ffe417ffe417fff627fff627fff627fff627ffe418000007ffeaa8000007ffedf7fff977ffedf7ffeaa7ffe417ffeaa7fff978000007fff487fff628000007fff488000007fff978000007fff62,0x1a,26⟩
  | 2 => ⟨0x7fffd07ffff97fffd07ffff98000008000007fffde8000007fffd57fffe58000007fffeb8000007fffee7fffeb7fffde7fffe57fffe57fffe57fffeb7fffae7fffae7fffae7fffae7fffae7fffae7ffff27ffff27ffff27ffff27fffb57ffff97fffe07ffff97fffbc7fffde7fffbc7fffe07fffb57fffe07fffde7ffff97fffde7fffeb8000007fffee7ffff07fffe58000007fffeb,0x8000005,4⟩
  | 3 => ⟨0x7fffdf7fffeb7fffdf8000008000008000007ffff47fffed7ffff97fffeb8000007fffeb7ffffe7ffffb7fffeb7ffff48000008000007fffeb7fffeb7fffca7fffca7fffca7fffca7fffca7fffca7fffeb7fffeb7fffeb7fffeb7fffcc8000007fffe68000007fffdf7fffeb7fffdf7fffe67fffcc7fffe67fffeb8000007ffff47fffe98000007ffffb7ffff97fffed7ffffe7fffeb,0x4000003,3⟩
  | 4 => ⟨0x7fee0b7ff1147fee0b7ffadf8000008000007ff2b57ff6357ff84e7ff1148000007ff6358000007ffa677ffb567ff2b58000008000007ff6357ff6357fdf1f7fdf1f7fdf1f7fdf1f7fdf1f7fdf1f7ffb567ffb567ffb567ffb567fe4408000007ff5bd8000007fe3c97ff1147fe3c97ff5bd7fe4407ff5bd7ff1148000007ff2b57ff6358000007ffa677ff84e7ff6357ffadf7ffb56,0x291000273,299⟩
  | 5 => ⟨0x7ffff58000007ffff58000008000008000007ffff98000007ffff97ffff98000007ffffc8000007ffff97ffffc7ffff97ffff97ffff97ffff97ffffc7fffee7fffee7fffee7fffee7fffee7fffee7ffffc7ffffc7ffffc7ffffc7fffee8000007ffff58000007ffff27ffff97ffff27ffff57fffee7ffff57ffff98000007ffff97ffffc8000007ffff98000007ffff98000007ffffc,0x1,1⟩
  | 6 => ⟨0x7ffeaa8000007ffeaa8000008000008000007fff628000007fff977fff978000007fff488000007fff627fff487fff627fff977fff977fff977fff487ffe417ffe417ffe417ffe417ffe417ffe417fff487fff487fff487fff487ffe418000007ffeaa8000007ffef97fff977ffef97ffeaa7ffe417ffeaa7fff978000007fff627fff488000007fff628000007fff978000007fff48,0x1a,26⟩
  | 7 => ⟨0x7fff908000007fff908000008000008000007fffc88000007fffbd7fffbd8000007fffc88000007fffc87fffc87fffc87fffbd7fffbd7fffbd7fffc87fff4d7fff4d7fff4d7fff4d7fff4d7fff4d7fffc87fffc87fffc87fffc87fff4d8000007fff908000007fff857fffbd7fff857fff907fff4d7fff907fffbd8000007fffc87fffc88000007fffc88000007fffbd8000007fffc8,0xb,11⟩
  | 8 => ⟨0x7fffd37fffd97fffd38000008000008000007fffe87fffe27fffef7fffd98000007fffeb7ffff77ffff97fffeb7fffe88000008000007fffd97fffeb7fffac7fffac7fffac7fffac7fffac7fffac7fffeb7fffeb7fffeb7fffeb7fffb58000007fffe48000007fffc17fffd97fffc17fffe47fffb57fffe47fffd98000007fffe87fffe28000007ffff97fffef7fffe27ffff77fffeb,0x6000006,4⟩
  | 9 => ⟨0x7fff628000007fff628000008000008000007fffa48000007fffbe7fffbe8000007fffbe8000007fffa47fffbe7fffa47fffbe7fffbe7fffbe7fffbe7fff207fff207fff207fff207fff207fff207fffbe7fffbe7fffbe7fffbe7fff208000007fff628000007fff627fffbe7fff627fff627fff207fff627fffbe8000007fffa47fffbe8000007fffa48000007fffbe8000007fffbe,0xd,13⟩
  | 10 => ⟨0x7fffdb7fffec7fffdb8000008000008000007ffff37fffec8000007fffec8000007fffe88000007ffff37fffe87ffff38000008000007fffec7fffe87fffc77fffc77fffc77fffc77fffc77fffc77fffe87fffe87fffe87fffe87fffc78000007fffdb8000007fffdf7fffec7fffdf7fffdb7fffc77fffdb7fffec8000007ffff37fffe88000007ffff38000007fffec8000007fffe8,0x3,3⟩
  | 11 => ⟨0x7ffff38000007ffff38000008000008000007ffffb8000007ffff37ffffb8000007ffff88000007ffff37ffff87ffffb7ffffb7ffffb7ffffb7ffff87fffee7fffee7fffee7fffee7fffee7fffee7ffff87ffff87ffff87ffff87fffee8000007ffffb8000007ffff67ffffb7ffff67ffffb7fffee7ffffb7ffffb8000007ffffb7ffff88000007ffff37fffee7ffffb8000007ffff8,0x1,1⟩
  | 12 => ⟨0x7fff9e7fffb77fff9e8000008000008000007fffdb7fffc87fffe37fffb78000007fffc37fffef7ffff87fffc37fffdb8000008000007fffb77fffc37fff557fff557fff557fff557fff557fff557fffc37fffc37fffc37fffc37fff668000007fffbb8000007fff927fffb77fff927fffbb7fff667fffbb7fffb78000007fffdb7fffb28000007ffff87fffe37fffc87fffef7fffc3,0xa00000b,9⟩
  | 13 => ⟨0x7ffffa7ffff87ffffa7ffffc8000008000007ffffe7ffffc7ffffe7ffffc8000007ffff88000007ffffc7ffffc7ffffa8000008000007ffffc7ffffc7ffff27ffff27ffff27ffff27ffff27ffff28000008000008000008000007ffff67ffffc7ffffc7ffffc7ffff67ffff87ffff67ffffc7ffff67ffffc7ffff87ffffc7ffffa7ffffc7ffffc8000007ffffe7ffffc8000007ffff8,0x1000001,0⟩
  | 14 => ⟨0x7ffff18000007ffff18000008000008000007ffff88000007ffff17ffffc8000007ffff98000007ffff57ffff97ffff87ffffc7ffffc7ffffc7ffff97fffed7fffed7fffed7fffed7fffed7fffed7ffff97ffff97ffff97ffff97fffed8000007ffffc8000007ffff47ffffc7ffff47ffffc7fffed7ffffc7ffffc8000007ffff87ffff98000007ffff57fffed7ffffc8000007ffff9,0x1,1⟩
  | 15 => ⟨0x7ffff28000007ffff28000008000008000007ffff78000007ffff27ffffb8000007ffffb8000008000007ffffb7ffff77ffffb7ffffb7ffffb7ffffb7fffed7fffed7fffed7fffed7fffed7fffed7ffffb7ffffb7ffffb7ffffb7fffed8000007ffffb8000007ffff27ffffb7ffff27ffffb7fffed7ffffb7ffffb8000007ffff77ffffb8000008000007ffff77ffffb8000007ffffb,0x1,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB1 : ℕ → Frozen
  | 0 => ⟨0x7ffff27ffffc7ffff28000008000008000007ffffb7ffffc8000007ffffc8000007ffff78000007ffffb7ffff77ffffb8000008000007ffffc7ffff77fffee7fffee7fffee7fffee7fffee7fffee7ffff77ffff77ffff77ffff77fffee8000007ffff28000007ffff77ffffc7ffff77ffff27fffee7ffff27ffffc8000007ffffb7ffff78000007ffffb8000007ffffc8000007ffff7,0x1,1⟩
  | 1 => ⟨0x7fffdf8000007fffdf8000008000008000007ffff38000007fffe87fffe88000007fffec8000007ffff37fffec7ffff37fffe87fffe87fffe87fffec7fffc77fffc77fffc77fffc77fffc77fffc77fffec7fffec7fffec7fffec7fffc78000007fffdf8000007fffdb7fffe87fffdb7fffdf7fffc77fffdf7fffe88000007ffff37fffec8000007ffff38000007fffe88000007fffec,0x3,3⟩
  | 2 => ⟨0x7fffef7ffff67fffef7ffffc8000008000007ffff67ffffa7ffffc7ffffa8000007ffff58000007ffffa7ffff57ffff68000008000007ffffa7ffff57fffe57fffe57fffe57fffe57fffe57fffe57ffff97ffff97ffff97ffff97fffe97ffffc7ffff37ffffc7fffec7ffff67fffec7ffff37fffe97ffff37ffff67ffffc7ffff67ffff58000007ffffa7ffffc7ffffa8000007ffff5,0x2000002,1⟩
  | 3 => ⟨0x7fffe47fffe57fffe48000008000008000007fffed7fffec7ffff47fffec8000007ffff77ffff97ffff97ffff07fffed8000008000007fffe57ffff77fffc97fffc97fffc97fffc97fffc97fffc97ffff77ffff77ffff77ffff77fffd07ffff97ffff07ffff97fffd27fffe57fffd27ffff07fffd07ffff07fffe57ffff97fffed7ffff08000007ffff97ffff47fffec8000007ffff0,0x4000004,2⟩
  | 4 => ⟨0x7fff628000007fff628000008000008000007fffb18000007fffb17fffbe8000007fffb18000007fff207fffb17fffb17fffbe7fffbe7fffbe7fffb17fff207fff207fff207fff207fff207fff207fffb17fffb17fffb17fffb17fff208000007fff6f8000007fff6f7fffbe7fff6f7fff6f7fff207fff6f7fffbe8000007fffb17fffb18000007fff207fff6f7fffbe8000007fffb1,0xd,13⟩
  | 5 => ⟨0x7fffdb7fffff7fffdb7fffff8000008000007fffe78000007fffd77ffff08000007ffff38000008000007ffff37fffe77ffff07ffff07ffff07ffff37fffca7fffca7fffca7fffca7fffca7fffca7ffff47ffff47ffff47ffff47fffcb7fffff7ffff47fffff7fffd67fffef7fffd67ffff47fffcb7ffff47fffef7fffff7fffe77ffff38000008000007fffe77ffff08000007ffff3,0x3000003,3⟩
  | 6 => ⟨0x7fffd08000007fffd08000008000008000007fffe88000007ffff68000008000007fffe88000007fffe87fffde7fffe87ffff67ffff67ffff67fffe87fffc67fffc67fffc67fffc67fffc67fffc67fffe87fffe87fffe87fffe87fffc67ffff67fffd07ffff67fffde7ffff67fffde7fffd07fffc67fffd07ffff67ffff67fffe87fffe88000007fffe88000007ffff67ffff67fffde,0x3,3⟩
  | 7 => ⟨0x7fea4c7ff4b07fea4c8000008000008000007ff67f7ff7737ff97d7ff4b08000007ff3cd7ffd3d7ffd027ff3cd7ff67f8000008000007ff4b07ff3cd7fdefc7fdefc7fdefc7fdefc7fdefc7fdefc7ff3cd7ff3cd7ff3cd7ff3cd7fe1bf8000007ff0cf8000007feb2f7ff4b07feb2f7ff0cf7fe1bf7ff0cf7ff4b08000007ff67f7ff10a8000007ffd027ff97d7ff7737ffd3d7ff3cd,0x22c000223,446⟩
  | 8 => ⟨0x7ffef57fff6a7ffef58000008000008000007fff6a7fff7b7fff9c7fff6a8000007fff8b7fffef7fffce7fff8b7fff6a8000008000007fff6a7fff8b7ffe5f7ffe5f7ffe5f7ffe5f7ffe5f7ffe5f7fff8b7fff8b7fff8b7fff8b7ffe708000007fff598000007ffed47fff6a7ffed47fff597ffe707fff597fff6a8000007fff6a7fff7a8000007fffce7fff9c7fff7b7fffef7fff8b,0x2100001b,23⟩
  | 9 => ⟨0x7fff6f8000007fff6f8000008000008000007fffbe8000007fff6f7fffb18000007fffb18000008000007fffb17fffbe7fffb17fffb17fffb17fffb17fff207fff207fff207fff207fff207fff207fffb17fffb17fffb17fffb17fff208000007fffb18000007fff6f7fffb17fff6f7fffb17fff207fffb17fffb18000007fffbe7fffb18000008000007fffbe7fffb18000007fffb1,0xd,13⟩
  | 10 => ⟨0x7fffc68000007fffc68000008000008000007fffe08000007fffa67fffe08000007fffe68000007fffe67fffe67fffe07fffe07fffe07fffe07fffe67fffa67fffa67fffa67fffa67fffa67fffa67fffe67fffe67fffe67fffe67fffa68000008000008000007fffc07fffe07fffc08000007fffa68000007fffe08000007fffe07fffe68000007fffe67fffc67fffe08000007fffe6,0x5,5⟩
  | 11 => ⟨0x7fffd48000007fffd48000008000008000007fffe58000007ffff37fffc78000007fffef8000007fffe57fffe57fffe57ffff37ffff37ffff37fffef7fffc77fffc77fffc77fffc77fffc77fffc77fffef7fffef7fffef7fffef7fffc77fffd47fffd47fffd47fffd87ffff37fffd87fffd47fffc77fffd47ffff37fffd47fffe57fffef8000007fffe58000007ffff37fffd47fffe5,0x3,3⟩
  | 12 => ⟨0x7ffff28000007ffff28000008000008000007ffffb8000007ffffb7ffff28000007ffff78000007ffffb8000007ffffb7ffffb7ffffb7ffffb7ffff77fffed7fffed7fffed7fffed7fffed7fffed7ffff77ffff77ffff77ffff77fffed7ffff77ffff27ffff77ffff67ffffb7ffff67ffff27fffed7ffff27ffffb7ffff77ffffb7ffff78000007ffffb8000007ffffb7ffff7800000,0x1,1⟩
  | 13 => ⟨0x7ffff18000007ffff18000008000008000007ffff98000007ffff97ffffc8000007ffff88000007ffffc7ffff87ffff97ffffc7ffffc7ffffc7ffff87fffed7fffed7fffed7fffed7fffed7fffed7ffff87ffff87ffff87ffff87fffed8000007ffff48000007ffff57ffffc7ffff57ffff47fffed7ffff47ffffc8000007ffff97ffff88000007ffffc7ffff57ffffc8000007ffff8,0x1,1⟩
  | 14 => ⟨0x7fffd48000007fffd48000008000008000007fffef8000007fffe57ffff38000007fffe58000007fffc77fffe57fffef7ffff37ffff37ffff37fffe57fffc77fffc77fffc77fffc77fffc77fffc77fffe57fffe57fffe57fffe57fffc78000007fffe28000007fffe27ffff37fffe27fffe27fffc77fffe27ffff38000007fffef7fffe58000007fffc77fffd87ffff38000007fffe5,0x3,3⟩
  | 15 => ⟨0x7ffff37ffffa7ffff38000008000008000008000007ffffa8000007ffffa8000007ffff38000007ffffc7ffff77ffffc8000008000007ffffa7ffff77fffed7fffed7fffed7fffed7fffed7fffed7ffff77ffff77ffff77ffff77fffed8000007ffff38000007ffffa7ffffa7ffffa7ffff37fffed7ffff37ffffa8000007ffffc7ffff77ffffc8000008000007ffffa8000007ffff3,0x1,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB2 : ℕ → Frozen
  | 0 => ⟨0x7fffd37ffffd7fffd37ffffd8000008000007fffe88000007fffd57fffdd8000007fffe88000007ffff07fffe87fffe87fffdd7fffdd7fffdd7fffe87fffad7fffad7fffad7fffad7fffad7fffad7fffeb7fffeb7fffeb7fffeb7fffb07ffffd7fffdb7ffffd7fffc27fffda7fffc27fffdb7fffb07fffdb7fffda7ffffd7fffe87fffe88000007ffff07ffff87fffdd8000007fffe8,0x8000005,4⟩
  | 1 => ⟨0x7fff7a8000007fff7a8000008000008000007fffbd8000007fffd47fffd48000007fffbd8000007fffbd7fffbd7fffbd7fffd47fffd47fffd47fffbd7fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffbd7fffbd7fffbd7fffbd7fff4e8000007fff7a8000007fff917fffd47fff917fff7a7fff4e7fff7a7fffd48000007fffbd7fffbd8000007fffbd8000007fffd48000007fffbd,0xb,11⟩
  | 2 => ⟨0x7fff9e7fffe87fff9e7fffe88000008000007fffb28000007fffb27fffd38000007fffd48000007fffd37fff7a7fffb27fffd37fffd37fffd37fffd47fff597fff597fff597fff597fff597fff597fffec7fffec7fffec7fffec7fff717fff8e7fffbf7fff8e7fff6d7fffbb7fff6d7fffbf7fff717fffbf7fffbb7fff8e7fffb27fffd48000007fffd37fffdf7fffd37fffa67fff7a,0x1000000b,5⟩
  | 3 => ⟨0x7fff837ffffb7fff837ffffb8000008000007fffb18000007fff887fffd78000007fffcd8000008000007fffcd7fffb17fffd77fffd77fffd77fffcd7fff557fff557fff557fff557fff557fff557fffd27fffd27fffd27fffd27fff5a7ffffb7fffd27ffffb7fff837fffd27fff837fffd27fff5a7fffd27fffd27ffffb7fffb17fffcd8000008000007fffb17fffd78000007fffcd,0x900000a,9⟩
  | 4 => ⟨0x7fffee7fffd97fffee7fffef8000008000007fffee7fffea7ffffa7fffe48000007fffef8000007ffff47fffe97fffee8000008000007fffea7fffef7fffc77fffc77fffc77fffc77fffc77fffc78000008000008000008000007fffd87fffe97ffff47fffe97fffc77fffd97fffc77ffff47fffd87ffff47fffd97fffe97fffee7fffef8000007ffff47ffffa7fffea7ffffa7fffe9,0x3000004,0⟩
  | 5 => ⟨0x7fff9c7fffb27fff9c8000008000008000007fffea8000007fffea7fffb28000007fffb27fffb28000007fffb27fffea8000008000007fffb27fffb27fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffb27fffb27fffb27fffb27fff9c8000007fffb28000007fff9c7fffb27fff9c7fffb27fff9c7fffb27fffb28000007fffea7fff648000008000007fffea8000007fffb27fffb2,0xb000000,11⟩
  | 6 => ⟨0x7ffff57ffff57ffff58000008000008000008000007ffffd8000007ffff88000007ffff57ffff88000007ffff87ffffd7ffffd7ffffd7ffff87ffff87fffed7fffed7fffed7fffed7fffed7fffed7ffff87ffff87ffff87ffff87ffff58000007ffff88000007ffff87ffff87ffff87ffff87ffff57ffff87ffff88000007ffffd7ffff07ffffd7ffffd7ffffd8000007ffff87ffff5,0x1000000,1⟩
  | 7 => ⟨0x7ffff38000007ffff38000008000008000007ffff38000007ffffb7ffffb8000008000008000007ffffb7ffff87ffffb7ffffb7ffffb7ffffb7ffff87fffee7fffee7fffee7fffee7fffee7fffee7ffff87ffff87ffff87ffff87fffee8000007ffff38000007fffee7ffffb7fffee7ffff37fffee7ffff37ffffb8000007ffffb7ffff87ffff87ffff38000007ffffb800000800000,0x1,1⟩
  | 8 => ⟨0x7fff858000007fff858000008000008000007fffbd8000007fffbd7fffbd8000007fffc88000007fffbd7fffc87fffbd7fffbd7fffbd7fffbd7fffc87fff427fff427fff427fff427fff427fff427fffc87fffc87fffc87fffc87fff428000007fff858000007fff7a7fffbd7fff7a7fff857fff427fff857fffbd8000007fffbd7fffc88000007fffbd8000007fffbd8000007fffc8,0xb,0⟩
  | 9 => ⟨0x7fffd27ffff97fffd27ffff98000008000007fffdf8000007fffd97fffd98000007fffec8000007fffe87fffe37fffdf7fffe27fffe27fffe27fffec7fffad7fffad7fffad7fffad7fffad7fffad7ffff37ffff37ffff37ffff37fffb47ffff07fffdb7ffff07fffba7fffdb7fffba7fffdb7fffb47fffdb7fffdb7ffff07fffdf7fffec8000007fffe87ffff77fffe27ffff77fffe3,0x9000005,3⟩
  | 10 => ⟨0x7fffe27ffff07fffe27ffff08000008000007fffe88000007fffe07fffca8000007ffff68000007ffff47fffe87fffe87fffec7fffec7fffec7ffff67fffca7fffca7fffca7fffca7fffca7fffca7ffffa7ffffa7ffffa7ffffa7fffda7fffe27fffee7fffe27fffd07fffe87fffd07fffee7fffda7fffee7fffe87fffe27fffe87ffff68000007ffff47ffff47fffec7fffde7fffe8,0x6000003,2⟩
  | 11 => ⟨0x7fffdf8000007fffdf8000008000008000007fffec8000007fffe87fffe88000007ffff38000007fffec7ffff37fffec7fffe87fffe87fffe87ffff37fffc77fffc77fffc77fffc77fffc77fffc77ffff37ffff37ffff37ffff37fffc78000007fffdf8000007fffd47fffe87fffd47fffdf7fffc77fffdf7fffe88000007fffec7ffff38000007fffec8000007fffe88000007ffff3,0x3,3⟩
  | 12 => ⟨0x7fffce7fffde7fffce8000008000008000007fffde7fffe77fffe77fffde8000007ffff07ffff77ffff77ffff07fffde8000008000007fffde7ffff07fffac7fffac7fffac7fffac7fffac7fffac7ffff07ffff07ffff07ffff07fffb58000007fffe78000007fffbc7fffde7fffbc7fffe77fffb57fffe77fffde8000007fffde7fffe78000007ffff77fffe77fffe77ffff77ffff0,0x6000006,4⟩
  | 13 => ⟨0x7ffff28000007ffff28000008000008000007ffff68000007ffffb7ffffb8000007ffff28000007ffff77ffffb7ffff77ffffb7ffffb7ffffb7ffffb7fffed7fffed7fffed7fffed7fffed7fffed7ffffb7ffffb7ffffb7ffffb7fffed8000007ffff28000007ffffb7ffffb7ffffb7ffff27fffed7ffff27ffffb8000007ffff77ffffb7fffed7ffff68000007ffffb8000007ffff2,0x1,1⟩
  | 14 => ⟨0x7fffd88000007fffd88000008000008000007ffff38000007fffe57fffef8000007fffe58000007fffc77fffe57ffff37fffef7fffef7fffef7fffe57fffc77fffc77fffc77fffc77fffc77fffc77fffe57fffe57fffe57fffe57fffc78000007fffe28000007fffe27fffef7fffe27fffe27fffc77fffe27fffef8000007ffff37fffe58000007fffc77fffd47fffef8000007fffe5,0x3,3⟩
  | 15 => ⟨0x7fffd27fffd97fffd27ffff68000008000007fffe67fffe37ffff37fffd98000007fffe28000007ffff37fffec7fffe68000008000007fffe37fffe27fffab7fffab7fffab7fffab7fffab7fffab7fffec7fffec7fffec7fffec7fffb58000007fffdf8000007fffbf7fffd97fffbf7fffdf7fffb57fffdf7fffd98000007fffe67fffe28000007ffff37ffff37fffe37ffff67fffec,0x6000006,4⟩
  | _ => ⟨0,0,0⟩
private def freezeB3 : ℕ → Frozen
  | 0 => ⟨0x7fffbd7fff427fffbd7fff428000008000007fffc88000007fffbd7fffbd8000007fffbd8000007fffc87fffbd7fffc87fffbd7fffbd7fffbd7fffbd7fff427fff427fff427fff427fff427fff427fff857fff857fff857fff858000007fff427fffbd7fff427fffbd7fff857fffbd7fffbd8000007fffbd7fff857fff427fffc87fffbd8000007fffc88000007fffbd8000007fffbd,0xb,0⟩
  | 1 => ⟨0x7fff917fffbd7fff918000008000008000007fffd47fffbd8000007fffbd8000007fffbd8000007fffd47fffbd7fffd48000008000007fffbd7fffbd7fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffbd7fffbd7fffbd7fffbd7fff4e8000007fff918000007fff917fffbd7fff917fff917fff4e7fff917fffbd8000007fffd47fffbd8000007fffd48000007fffbd8000007fffbd,0xb,11⟩
  | 2 => ⟨0x7ffff48000007ffff48000008000008000007ffff98000007ffffd7ffffd8000007ffffb8000007ffff97ffffb7ffff97ffffd7ffffd7ffffd7ffffb7ffff17ffff17ffff17ffff17ffff17ffff17ffffb7ffffb7ffffb7ffffb7ffff18000007ffff48000007ffff67ffffd7ffff67ffff47ffff17ffff47ffffd8000007ffff97ffffb8000007ffff98000007ffffd8000007ffffb,0x1,1⟩
  | 3 => ⟨0x7feefe7fefe17feefe7ff9ed7ffa428000007fe6297ff5f47ff8b67ff5f48000007feeaa8000008000007ff0357ff8b68000008000007ff5f47ff0357fdedf7fdedf7fdedf7fdedf7fdedf7fdedf7ffc067ffc067ffc067ffc067fe4f27ff9ed7ff6487ff9ed7ff6487fefe17ff6487ff6487fe4f27ff6487fefe17ff9ed7ff2f87ff5f37fe49d7fdedf7ff8b67ff5f48000007feeaa,0x26e000283,254⟩
  | 4 => ⟨0x7fffd27fffc67fffd28000008000008000007fffe87fffd18000007fffda8000007fffea7ffff57ffffc7fffea7fffe87fffec7fffec7fffda7fffea7fffac7fffac7fffac7fffac7fffac7fffac7fffea7fffea7fffea7fffea7fffb78000007fffe68000007fffc27fffda7fffc27fffe67fffb77fffe67fffda8000007fffe87fffdf8000007ffffc7fffec7fffe57ffff57fffea,0x5000007,4⟩
  | 5 => ⟨0x7ffff28000007ffff28000008000008000007ffff68000008000007ffffb8000007ffff28000007ffff67ffff77ffffb7ffffb7ffffb7ffffb7ffff77fffed7fffed7fffed7fffed7fffed7fffed7ffff77ffff77ffff77ffff77fffed8000007fffed8000007ffffb7ffffb7ffffb7fffed7fffed7fffed7ffffb8000007ffffb7ffff77ffffb7ffffb7ffffb7ffffb8000007ffff2,0x1,1⟩
  | 6 => ⟨0x7ffdff7fffbf7ffdff7fffbf8000008000007ffe948000007ffe1f7ffefb8000007fff2a8000007fff6b7fff2f7ffe8f7ffefb7ffefb7ffefb7fff2f7ffcb97ffcb97ffcb97ffcb97ffcb97ffcb97fff707fff707fff707fff707ffcfa7fffbf7ffedb7fffbf7ffd4e7ffeba7ffd4e7ffedb7ffcfa7ffedb7ffeba7fffbf7ffe8f7fff2f7ffedb7fff707fff247ffefb8000007fff2a,0x49000034,36⟩
  | 7 => ⟨0x7fffe27ffffb7fffe27ffffb8000008000007fffd18000007fffe87fffe98000007fffe88000007fffef7ffff97fffe97fffee7fffee7fffee7ffff47fffcb7fffcb7fffcb7fffcb7fffcb7fffcb7ffff97ffff97ffff97ffff97fffd08000007fffe88000007fffe87fffe97fffe87fffe87fffd07fffe87fffe98000007fffe97ffff47fffdc7fffcb7ffffa7fffee7ffffb7fffe3,0x6000003,2⟩
  | 8 => ⟨0x7fffa97fffad7fffa98000008000008000007fffcf7fffbe7fffe77fff7f8000007fffda7fffef7fffe87fffd67fffcf8000008000007fffad7fffda7fff567fff567fff567fff567fff567fff567fffda7fffda7fffda7fffda7fff677fffb07fffc27fffb07fff7c7fffad7fff7c7fffc27fff677fffc27fffad7fffb07fffcf7fffc98000007fffe87fffe77fffbe7fffc17fffd6,0xc00000b,8⟩
  | 9 => ⟨0x7ffff57ffff17ffff57ffff18000008000007ffffc8000007ffff97ffff88000007ffff88000007ffffc7ffff97ffffc7ffff97ffff97ffff97ffff87fffed7fffed7fffed7fffed7fffed7fffed7ffff97ffff97ffff97ffff97ffffc8000007ffff58000007ffff47ffff87ffff47ffff57ffffc7ffff57ffff88000007ffffc7ffff88000007ffffc8000007ffff97ffff17ffff9,0x1,0⟩
  | 10 => ⟨0x7ffff58000007ffff58000008000008000007ffff58000007ffff97ffff98000008000008000007ffffc7ffff97ffffc7ffff97ffff97ffff97ffff97fffee7fffee7fffee7fffee7fffee7fffee7ffff97ffff97ffff97ffff97fffee8000007ffff58000007fffee7ffff97fffee7ffff57fffee7ffff57ffff98000007ffffc7ffff97ffff97ffff58000007ffff9800000800000,0x1,1⟩
  | 11 => ⟨0x7ffe257fff2d7ffe257fff2d8000008000007fff7c8000007fff2d8000008000007fff7c8000007fff7c7ffea97fff7c7fff2d7fff2d7fff2d7fff7c7ffe257ffe257ffe257ffe257ffe257ffe257ffea97ffea97ffea97ffea97ffef88000007ffe258000007fff7c8000007fff7c7ffe257ffef87ffe258000008000007fff7c7fff7c8000007fff7c8000007fff2d7fff2d7ffea9,0x1a,0⟩
  | 12 => ⟨0x7fff6f7fffdf7fff6f8000007fffb28000008000007fffdf8000007fff6f8000007fff6f8000008000007fffdf8000008000008000007fffdf7fff6f7fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffbd7fffbd7fffbd7fffbd7fff4e7fff4e7fff6f7fff4e7fffdf7fffdf7fffdf7fff6f7fff4e7fff6f7fffdf7fff4e7fffb27fffbd7fffb28000008000007fffdf7fff4e7fffdf,0xb,11⟩
  | 13 => ⟨0x7fff937fffc47fff937fffe58000008000007fffe57fffdf7fffe57fff9a8000007fff938000007fffd67fff787fffbb8000008000007fffdf7fffbd7fff577fff577fff577fff577fff577fff577fffd87fffd87fffd87fffd87fff727fffa07fffae7fffa07fffa97fffc47fffa97fffae7fff727fffae7fffc47fffa07fffbb7fffbd7fffd68000007fffe57fffdf7fffbb7fffa2,0xe00000b,7⟩
  | 14 => ⟨0x7fff167ffef77fff168000007fffd48000007fff2f7fff4e8000007fff458000007fff397fffa98000007fff647fffb27fffb27fffb27fff457fff647ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7fff907fff907fff907fff907ffeb28000007fff648000007fff227fff457fff227fff647ffeb27fff647fff458000007fff867fff397fffa97fff7d7fffb27fff9c7fffa97fff39,0x1a000021,19⟩
  | 15 => ⟨0x7ffff28000007ffff28000008000008000007ffff68000007ffffc7ffffc8000007ffff48000007ffffa7ffff87ffffa7ffffc7ffffc7ffffc7ffff87fffee7fffee7fffee7fffee7fffee7fffee7ffff87ffff87ffff87ffff87fffee8000007ffff28000007ffffa7ffffc7ffffa7ffff27fffee7ffff27ffffc8000007ffffa7ffff87ffffc7ffff68000007ffffc8000007ffff4,0x1,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB4 : ℕ → Frozen
  | 0 => ⟨0x7ffff28000007ffff28000008000008000007ffff68000007ffffc7ffffc8000007ffff48000007ffff87ffffa7ffff87ffffc7ffffc7ffffc7ffffa7fffee7fffee7fffee7fffee7fffee7fffee7ffffa7ffffa7ffffa7ffffa7fffee8000007ffff28000007ffffa7ffffc7ffffa7ffff27fffee7ffff27ffffc8000007ffff87ffffa7fffee7ffff68000007ffffc8000007ffff4,0x1,1⟩
  | 1 => ⟨0x7fff9e7fffba7fff9e7fffe98000008000007fffc27fffd17fffe47fffd18000007fffc58000007fffde7fffc57fffc28000008000007fffd17fffc57fff587fff587fff587fff587fff587fff587fffdc7fffdc7fffdc7fffdc7fff6f7fffe97fffba7fffe97fff7c7fffba7fff7c7fffba7fff6f7fffba7fffba7fffe97fffc27fffc58000007fffde7fffe47fffd18000007fffc5,0xe00000c,7⟩
  | 2 => ⟨0x7fffe47fffdd7fffe48000008000008000007fffed7fffe68000007fffe68000007ffff77ffff77ffffd7ffff07ffff47ffff77ffff77fffe67ffff07fffca7fffca7fffca7fffca7fffca7fffca7ffff07ffff07ffff07ffff07fffd38000007fffed8000007fffd37fffe67fffd37fffed7fffd37fffed7fffe68000007ffff47fffe77fffe77fffe47ffff77fffef7ffff77ffff7,0x3000004,3⟩
  | 3 => ⟨0x7fff957ffff17fff957ffff18000008000007fffb28000007fffa67fffd48000007fffd48000007fffe07fffd47fffb27fffd47fffd47fffd47fffd47fff5a7fff5a7fff5a7fff5a7fff5a7fff5a7fffe37fffe37fffe37fffe37fff697ffff17fffc37ffff17fff777fffc57fff777fffc37fff697fffc37fffc57ffff17fffb27fffd48000007fffe07fffd27fffd48000007fffd4,0xf00000b,7⟩
  | 4 => ⟨0x7ffff47ffff57ffff48000008000008000007ffff58000008000007ffff98000007ffff17ffff58000007ffff87ffffc7ffffc7ffffc7ffff97ffff87fffed7fffed7fffed7fffed7fffed7fffed7ffff87ffff87ffff87ffff87ffff88000007ffff88000007ffffc7ffff97ffffc7ffff87ffff87ffff87ffff98000007ffffc7fffed7ffff97ffff97ffffc7ffffc7ffff57ffff1,0x1000000,1⟩
  | 5 => ⟨0x7fffaa7fff827fffaa8000008000008000007fffd77fff9d8000007fffad8000007fff9d7fffe57ffff27fffe37fffc77fffd57fffd57fffad7fffe37fff577fff577fff577fff577fff577fff577fffe37fffe37fffe37fffe37fff728000007fffd58000007fffba7fffad7fffba7fffd57fff727fffd57fffad8000007fffc77fffc87fffba7fffac7fffd57fffc87fffe57fff9d,0xb00000e,7⟩
  | 6 => ⟨0x7fff857fff857fff857fff858000008000007fffbd8000007fffc87fffc88000007fffbd8000007fffbd7fffbd7fffbd7fffc87fffc87fffc87fffbd7fff427fff427fff427fff427fff427fff427fff427fff427fff427fff427fffbd7fff857fff857fff858000007fffbd8000007fff857fffbd7fff857fffbd7fff857fffbd7fffbd8000007fffbd8000007fffc88000007fffbd,0xb,0⟩
  | 7 => ⟨0x7fff858000007fff858000008000008000007fffbd8000007fffc87fffc88000007fffc88000007fffbd7fffc87fffbd7fffc87fffc87fffc87fffc87fff4d7fff4d7fff4d7fff4d7fff4d7fff4d7fffc87fffc87fffc87fffc87fff4d8000007fff858000007fff857fffc87fff857fff857fff4d7fff857fffc88000007fffbd7fffc88000007fffbd8000007fffc88000007fffc8,0xb,11⟩
  | 8 => ⟨0x7fff9b7ffff87fff9b7ffff88000008000007fffb88000007fffb57fffb08000007fffdb8000007fffcc7fff647fffb87fffc97fffc97fffc97fffdb7fff5c7fff5c7fff5c7fff5c7fff5c7fff5c7fffe37fffe37fffe37fffe37fff647fff817fffaf7fff817fff797fffc17fff797fffaf7fff647fffaf7fffc17fff817fffb87fffdb8000007fffcc7fffec7fffc97fff797fff64,0x14000009,7⟩
  | 9 => ⟨0x7ffff38000007ffff38000008000008000007ffff78000007ffff17ffffc8000007ffffc8000008000007ffffa7ffff77ffffa7ffffa7ffffa7ffffc7fffed7fffed7fffed7fffed7fffed7fffed7ffffc7ffffc7ffffc7ffffc7fffed7ffff67ffffc7ffff67ffff17ffffa7ffff17ffffc7fffed7ffffc7ffffa7ffff67ffff77ffffc8000008000007ffff77ffffa7ffff67ffffa,0x1,1⟩
  | 10 => ⟨0x7ffffb7ffffc7ffffb7ffffc8000008000007ffffb8000007ffff97ffff48000007ffffc8000007ffffb7ffff77ffffb7ffff97ffff97ffff97ffffc7ffff07ffff07ffff07ffff07ffff07ffff08000008000008000008000007ffff47ffff77ffffb7ffff77ffff07ffff57ffff07ffffb7ffff47ffffb7ffff57ffff77ffffb7ffffc8000007ffffb8000007ffff97ffffb7ffff7,0x1,0⟩
  | 11 => ⟨0x7ffff57ffffc7ffff57ffffc7ffffe8000007ffffa8000008000008000008000007ffff78000008000007ffff18000008000008000008000007ffff17ffff17ffff17ffff17ffff17ffff17ffff17ffff77ffff77ffff77ffff77ffff57ffffc7ffff57ffffc7ffffe7ffffc7ffffe7ffff57ffff57ffff57ffffc7ffffc7ffffe7ffff37ffffc7ffffa8000008000008000007ffff7,0x0,1⟩
  | 12 => ⟨0x7ffff97ffffa7ffff97ffffd7ffffd8000007ffffb7ffffd7ffffe7ffffd8000007ffffb8000008000007ffff87ffffe8000008000007ffffd7ffff87ffff37ffff37ffff37ffff37ffff37ffff37ffffe7ffffe7ffffe7ffffe7ffff67ffffd7ffffb7ffffd7ffff57ffffa7ffff57ffffb7ffff67ffffb7ffffa7ffffd7ffffb7ffffb8000007ffffd7ffffe7ffffd8000007ffffb,0x1000001,0⟩
  | 13 => ⟨0x7fff967fffe47fff967fffe48000008000007fffb28000007fffc07fffd08000007fffc88000007fffd07fff767fffb27fffde7fffde7fffde7fffc87fff587fff587fff587fff587fff587fff587fffe47fffe47fffe47fffe47fff747fff927fffb47fff927fff747fffc27fff747fffb47fff747fffb47fffc27fff927fffb27fffc88000007fffd07fffe27fffde7fffae7fff76,0xf00000b,6⟩
  | 14 => ⟨0x7fff6f7fffdf7fff6f8000008000008000007fffa77fffdf8000007fffdf8000007fff868000007fffc87fffa77fffc88000008000007fffdf7fffa77fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffa77fffa77fffa77fffa77fff4e8000007fff6f8000007fffc87fffdf7fffc87fff6f7fff4e7fff6f7fffdf8000007fffc87fffa77fffdf7fffa78000007fffdf8000007fff86,0xb,11⟩
  | 15 => ⟨0x7fffb67ffff07fffb68000008000008000007fffcb7ffff08000007ffff08000007fffcb8000007fffdb7fffdb7fffdb8000008000007ffff07fffdb7fffa67fffa67fffa67fffa67fffa67fffa67fffdb7fffdb7fffdb7fffdb7fffa68000007fffb68000007fffdb7ffff07fffdb7fffb67fffa67fffb67ffff08000007fffdb7fffdb7fffa67fffcb8000007ffff08000007fffcb,0x5,5⟩
  | _ => ⟨0,0,0⟩
private def freezeB5 : ℕ → Frozen
  | 0 => ⟨0x7fff9c7fffb27fff9c8000008000008000007fffdf8000007fffdf7fffb28000007fffbd7fffb28000007fffbd7fffdf8000008000007fffb27fffbd7fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffbd7fffbd7fffbd7fffbd7fff9c8000007fffbd8000007fff917fffb27fff917fffbd7fff9c7fffbd7fffb28000007fffdf7fff6f8000008000007fffdf8000007fffb27fffbd,0xb000000,11⟩
  | 1 => ⟨0x7fed027ff24c7fed028000008000008000007ff8e17ff83b7ff8e17ff24c8000007ff4217ffa117ffb257ff8fc7ff4068000008000007ff24c7ff8fc7fdf4e7fdf4e7fdf4e7fdf4e7fdf4e7fdf4e7ff8fc7ff8fc7ff8fc7ff8fc7fe53d8000007ff4218000007feb2d7ff24c7feb2d7ff4217fe53d7ff4217ff24c8000007ff4067ff30d7ffb258000007ff8e17ff83b7ffa117ff421,0x260000297,359⟩
  | 2 => ⟨0x7ffff28000007ffff28000008000008000007ffff98000007ffffc7ffff58000007ffff98000007ffff98000007ffff97ffffc7ffffc7ffffc7ffff97fffee7fffee7fffee7fffee7fffee7fffee7ffff97ffff97ffff97ffff97fffee7ffff97ffff27ffff97ffff57ffffc7ffff57ffff27fffee7ffff27ffffc7ffff97ffff97ffff98000007ffff98000007ffffc7ffff9800000,0x1,1⟩
  | 3 => ⟨0x7fff967fffef7fff967fffef8000008000007fffbb8000007fffb77fffd58000007fffca8000007fffd97fffca7fffbb7fffd57fffd57fffd57fffca7fff5a7fff5a7fff5a7fff5a7fff5a7fff5a7fffdb7fffdb7fffdb7fffdb7fff6b7fffef7fffb47fffef7fff7f7fffc47fff7f7fffb47fff6b7fffb47fffc47fffef7fffbb7fffca8000007fffd97fffe27fffd58000007fffca,0xf00000b,7⟩
  | 4 => ⟨0x7ffff47ffff97ffff48000008000008000007ffff78000007ffffd8000008000007ffffd7ffff98000007ffff07ffffd8000008000007ffff97ffff77fffed7fffed7fffed7fffed7fffed7fffed7ffff77ffff77ffff77ffff77ffff47ffff97ffff77ffff97ffff07ffff97ffff07ffff77ffff47ffff77ffff97ffff97ffffd7ffff07ffff47ffff47ffffd8000008000007ffff6,0x1000000,1⟩
  | 5 => ⟨0x7fffaa7fff8d7fffaa8000008000008000007fffcb7fffab8000007fffad8000007fff757fffe27fffef7fffdb7fffcf7fffe07fffe07fffad7fffdb7fff577fff577fff577fff577fff577fff577fffdb7fffdb7fffdb7fffdb7fff758000007fffca8000007fffe27fffad7fffe27fffca7fff757fffca7fffad8000007fffcf7fffbd7fff9a7fffab7fffe07fffcb7fffe27fff75,0xb00000d,7⟩
  | 6 => ⟨0x7fff057fff577fff057fffca8000008000007fff8d7fff8d7fff947fff8d8000007ffe5c8000007fffae7fff8d7fff428000008000007fff8d7fff8d7ffe5c7ffe5c7ffe5c7ffe5c7ffe5c7ffe5c7fffc37fffc37fffc37fffc37ffe927fffca7fff717fffca7fffca7fff577fffca7fff717ffe927fff717fff577fffca7fff427fff8d7ffecf7fff217fff947fff8d8000007ffe5c,0x2400001d,15⟩
  | 7 => ⟨0x7fff977fffc27fff978000008000008000007fffc37fffd17fffd97fffc28000007fffd47ffff17fffea7fffd47fffc38000008000007fffc27fffd47fff597fff597fff597fff597fff597fff597fffd47fffd47fffd47fffd47fff688000007fffbe8000007fff857fffc27fff857fffbe7fff687fffbe7fffc28000007fffc37fffc58000007fffea7fffd97fffd17ffff17fffd4,0xd00000c,9⟩
  | 8 => ⟨0x7ffff07fffb67ffff08000008000008000007ffff07fffdf7ffffa7ffffa8000008000007fffd77ffff67fffb07ffff08000008000007fffb68000007fffa67fffa67fffa67fffa67fffa67fffa68000008000008000008000007fffcf7fffb07ffff67fffb07fffa67fffb67fffa67ffff67fffcf7ffff67fffb67fffb07ffff07fffd78000007ffff67ffffa7fffdf7fffd97fffb0,0x2000008,0⟩
  | 9 => ⟨0x7fff8c7ffff87fff8c8000008000008000007fffc48000007fffae7fffcd8000007fffc87ffff87fffeb7fffc87fffc47fffd57fffd57fffcd7fffc87fff597fff597fff597fff597fff597fff597fffc87fffc87fffc87fffc87fff618000007fffb38000007fff917fffcd7fff917fffb37fff617fffb37fffcd8000007fffc47fffc08000007fffeb7fffd97fffd57ffff87fffc8,0xd00000b,9⟩
  | 10 => ⟨0x7ffff97ffffa7ffff98000008000008000007fffff7ffffc7ffffc7ffffc8000007ffffa7ffffe7ffffe7ffffd7ffffa8000008000007ffffa7fffff7ffff37ffff37ffff37ffff37ffff37ffff37fffff7fffff7fffff7fffff7ffff57ffffe7ffffd7ffffe7ffff97ffffa7ffff97ffffd7ffff57ffffd7ffffa7ffffe7ffffa7ffffd7ffff97ffffb7ffffc7ffffc8000007ffff8,0x1000001,0⟩
  | 11 => ⟨0x7fff1c7fff407fff1c7fffc78000008000007fff6a7fff797fffda7fff538000007fff798000007fff907fff537fff6a8000008000007fff797fff797ffe5c7ffe5c7ffe5c7ffe5c7ffe5c7ffe5c7fffb27fffb27fffb27fffb27ffe957fffa17fff427fffa17ffeaa7fff407ffeaa7fff427ffe957fff427fff407fffa17fff6a7fff798000007fff907fffda7fff797fffda7fff53,0x2600001b,16⟩
  | 12 => ⟨0x7fff628000007fff628000008000008000007fffbe8000007fffbe7fffbe8000007fffa48000007fffbe7fffa47fffbe7fffbe7fffbe7fffbe7fffa47fff207fff207fff207fff207fff207fff207fffa47fffa47fffa47fffa47fff208000007fff628000007fff7c7fffbe7fff7c7fff627fff207fff627fffbe8000007fffbe7fffa48000007fffbe8000007fffbe8000007fffa4,0xd,13⟩
  | 13 => ⟨0x7fedd27feb497fedd28000008000008000007fe01a7fef878000007ffe758000007fef327ffbc27ffe757fe4037ff9017ffa8c7ffa8c7ff0bd7ff4d17fde8f7fde8f7fde8f7fde8f7fde8f7fde8f7ff4d17ff4d17ff4d17ff4d17fe2cd7fef327ff3467fef327fef5d7ff0bd7fef5d7ff3467fe2cd7ff3467ff0bd7fef327ff9017ff0937fe4037fe58e7ffa8c7ff4fb7ff370800000,0x1d1000234,409⟩
  | 14 => ⟨0x7fffd37fff677fffd37fffc48000008000007fffe67fffa38000008000008000007fffb18000007fffe67fff7a7fffd37fffed7fffed7fffb67fffc47fff4d7fff4d7fff4d7fff4d7fff4d7fff4d8000008000008000008000007fff897fff7a7fffe67fff7a7fff607fff7a7fff607fffe67fff897fffe67fff7a7fff7a7fffd37fffc47fffed7fffd37fffed7fffb67fffb67fff67,0x600000f,0⟩
  | 15 => ⟨0x7ffff17ffff17ffff17ffff97ffffd7ffffd7ffffd7ffff57ffff77fffef7ffffd7fffed7ffffd7ffff77ffff37ffff17ffffd7ffffd7ffff57ffff97fffe57fffe57fffe57fffe57fffe57fffe57ffffd7ffffd7ffffd7ffffd7fffe97ffff37ffff77ffff37ffff17ffff17ffff17ffff77fffe97ffff77ffff17ffff37ffff17ffff97ffff17ffff77ffff77ffff57ffff77ffff3,0x3000002,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB6 : ℕ → Frozen
  | 0 => ⟨0x7ffe7f7fffe87ffe7f7fffe88000008000007ffe7f8000007fff3d7fff438000007fffe88000007fff247fff3d7ffe7f7fffe27fffe27fffe27fffe87ffe497ffe497ffe497ffe497ffe497ffe498000008000008000008000007ffe617fff3d7fff247fff3d7ffe497fffca7ffe497fff247ffe617fff247fffca7fff3d7ffe7f7fffe88000007fff247fff5b7fffe27fff257fff3d,0x37000006,0⟩
  | 1 => ⟨0x7fff9d7fffbc7fff9d8000008000008000007fffbc7fffc97fffd57fffbc8000007fffe17ffff37fffe77fffe17fffbc8000008000007fffbc7fffe17fff597fff597fff597fff597fff597fff597fffe17fffe17fffe17fffe17fff668000007fffc88000007fff787fffbc7fff787fffc87fff667fffc87fffbc8000007fffbc7fffd48000007fffe77fffd57fffc97ffff37fffe1,0xe00000b,8⟩
  | 2 => ⟨0x7ffeec7fff6c7ffeec8000008000008000007fff807fff797fff807fff6c8000007fff6c7ffff38000007fff6c7fff808000008000007fff6c7fff6c7ffe587ffe587ffe587ffe587ffe587ffe587fff6c7fff6c7fff6c7fff6c7ffe658000007fff6c8000007ffeec7fff6c7ffeec7fff6c7ffe657fff6c7fff6c8000007fff807fff5f8000008000007fff807fff797ffff37fff6c,0x1900001b,25⟩
  | 3 => ⟨0x7ffff38000007ffff38000008000008000007ffff68000007ffffa7ffff68000007ffff18000007ffff78000007ffff77ffffa7ffffa7ffffa7ffffc7fffed7fffed7fffed7fffed7fffed7fffed7ffffc7ffffc7ffffc7ffffc7fffed7ffffc7ffff37ffffc7ffffc7ffffa7ffffc7ffff37fffed7ffff37ffffa7ffffc7ffff77ffffc7fffed7ffff68000007ffffa7ffffc7fffed,0x1,1⟩
  | 4 => ⟨0x7fffd27fffd97fffd27ffff88000008000007fffe67fffe17ffff67fffbd8000007fffe48000007ffff87ffff07fffee8000008000007fffe17fffdc7fffab7fffab7fffab7fffab7fffab7fffab7fffe47fffe47fffe47fffe47fffb37fffd47fffdc7fffd47fffcf7fffd97fffcf7fffdc7fffb37fffdc7fffd97fffd47fffee7fffdc7ffff87ffff07ffff67fffe17fffdc7ffff8,0x5000005,4⟩
  | 5 => ⟨0x7fffae7fffa87fffae7fffeb8000008000007fffa87fffbd7fffe97fff828000007fff6b8000007fffe87fffd37fffd18000008000007fffbd7fffc87fff567fff567fff567fff567fff567fff567fffdd7fffdd7fffdd7fffdd7fff6b7fffb07fffc57fffb08000007fffa88000007fffc57fff6b7fffc57fffa87fffb07fffd17fffc87fff797fff917fffe97fffbd7fffc57fffa6,0xc00000b,7⟩
  | 6 => ⟨0x7fffac7fffad7fffac7fffef8000008000007fffc77fffbe7fffe47fff878000007fffd48000007fffe37fffd37fffc78000008000007fffbe7fffd47fff597fff597fff597fff597fff597fff597fffe57fffe57fffe57fffe57fff6a7fffb87fffc87fffb87fff747fffad7fff747fffc87fff6a7fffc87fffad7fffb87fffc77fffd48000007fffe37fffe47fffbe7fffc97fffd3,0xe00000b,7⟩
  | 7 => ⟨0x7ffff48000007ffff48000008000008000007ffff58000007ffff47ffff98000007ffff18000007ffff57ffffc7ffff87ffff97ffff97ffff97ffffc7fffed7fffed7fffed7fffed7fffed7fffed7ffffc7ffffc7ffffc7ffffc7fffed8000007ffff98000007ffffc7ffff97ffffc7ffff97fffed7ffff97ffff98000007ffff87ffffc7fffed7ffff87fffed7ffff98000007ffff1,0x1,1⟩
  | 8 => ⟨0x7fffd57fffd77fffd57ffffa8000008000007fffe87fffdd7ffff97fffac8000007fffe78000007fffef7fffe87fffe88000008000007fffdd7fffe77fffac7fffac7fffac7fffac7fffac7fffac7fffed7fffed7fffed7fffed7fffb27fffd57fffdc7fffd57fffbf7fffd77fffbf7fffdc7fffb27fffdc7fffd77fffd57fffe87fffe78000007fffef7ffff97fffdd7fffcf7fffe8,0x7000005,4⟩
  | 9 => ⟨0x7ffff48000007ffff48000008000008000007ffff88000007ffff57ffff18000007ffffc8000007ffff47ffff47ffff87ffff97ffff97ffff97ffffc7fffed7fffed7fffed7fffed7fffed7fffed7ffffc7ffffc7ffffc7ffffc7fffed7ffff87ffff87ffff87ffff17ffff97ffff17ffff87fffed7ffff87ffff97ffff87ffff87ffffc8000007ffff47ffffc7ffff97ffff87ffff4,0x1,1⟩
  | 10 => ⟨0x7ffff58000007ffff58000008000008000007ffffc8000007ffff57ffff98000007ffff98000008000007ffff97ffffc7ffff97ffff97ffff97ffff97fffee7fffee7fffee7fffee7fffee7fffee7ffff97ffff97ffff97ffff97fffee8000007ffff98000007ffff57ffff97ffff57ffff97fffee7ffff97ffff98000007ffffc7ffff98000008000007ffffc7ffff98000007ffff9,0x1,1⟩
  | 11 => ⟨0x7ffef88000007ffef88000008000008000007ffef88000007fff2d7fff2d8000008000008000007fff7c7fff7c7fff7c7fff2d7fff2d7fff2d7fff7c7ffe257ffe257ffe257ffe257ffe257ffe257fff7c7fff7c7fff7c7fff7c7ffe258000007ffef88000007ffe257fff2d7ffe257ffef87ffe257ffef87fff2d8000007fff7c7fff7c7fff7c7ffef88000007fff2d800000800000,0x1a,0⟩
  | 12 => ⟨0x7fffb68000007fffb68000008000008000007fffd08000007ffff07fffa68000007fffc68000007fffd67fffd67fffd67ffff07ffff07ffff07fffe07fffa67fffa67fffa67fffa67fffa67fffa67fffe07fffe07fffe07fffe07fffa67fffb67fffb67fffb67fffe07ffff07fffe07fffb67fffa67fffb67ffff07fffb67fffd67fffe07fffa67fffd08000007ffff07fffb67fffd0,0x5,5⟩
  | 13 => ⟨0x7ffff77ffff47ffff78000008000008000007ffffd7ffffd8000007ffffa8000007ffffa7ffff78000007ffff77ffffd7ffffd7ffffd7ffff77ffffa7fffee7fffee7fffee7fffee7fffee7fffee7ffffa7ffffa7ffffa7ffffa7ffff77ffff17ffffa7ffff17ffff47ffff77ffff47ffffa7ffff77ffffa7ffff77ffff17ffffd7ffff18000008000007ffffd8000007ffffa7ffff7,0x1000000,1⟩
  | 14 => ⟨0x7fff267ffee07fff268000007fffbf8000007ffee07fff468000007fff468000007ffeaa7fff9a8000007ffec07fffae7fffae7fffae7fff327fff787ffe587ffe587ffe587ffe587ffe587ffe587fffb97fffb97fffb97fffb97ffebe7fff487fff787fff487fffae7fff327fffae7fff787ffebe7fff787fff327fff487fff6d7fff537ffef17fff327fffae7fff987fffae7ffebe,0x1b000023,14⟩
  | 15 => ⟨0x7fffe37fffe37fffe37fffec7fffec7ffffa7fffe37ffff17ffff17fffda7ffffa7fffec7ffffa7ffffa7fffe37ffff17ffffa7ffffa7ffff17fffde7fffcc7fffcc7fffcc7fffcc7fffcc7fffcc7ffffa7ffffa7ffffa7ffffa7fffda7fffd57fffec7fffd57fffcc7fffe37fffcc7fffec7fffda7fffec7fffe37fffd57fffe37fffec7ffffa7fffec7ffff17ffff17fffe37fffd5,0x5000005,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB7 : ℕ → Frozen
  | 0 => ⟨0x7ffef07fffc07ffef07fffc08000008000007fffa68000007fff447fffaa8000007fff0a8000007fffa67fff707fff407fffaa7fffaa7fffaa7fff707ffe5a7ffe5a7ffe5a7ffe5a7ffe5a7ffe5a7fffb07fffb07fffb07fffb07ffe9a7fffc07fff567fffc07fff107fff6a7fff107fff567ffe9a7fff567fff6a7fffc07fff407fff707fff9a7fff407fff9a7fffaa8000007fff0a,0x2200001d,16⟩
  | 1 => ⟨0x7fffd18000007fffd18000008000008000007fffc78000007ffff67ffff68000007ffff68000007fffe57fffec7fffe57ffff67ffff67ffff67fffec7fffc77fffc77fffc77fffc77fffc77fffc77fffec7fffec7fffec7fffec7fffc78000007fffd18000007fffd17ffff67fffd17fffd17fffc77fffd17ffff68000007fffe57fffec7fffe27fffc78000007ffff68000007ffff6,0x3,3⟩
  | 2 => ⟨0x7ffff47ffffd7ffff48000008000008000007ffffa7ffffd8000007ffffd8000007ffffa8000007ffffa7ffffa7ffffa8000008000007ffffd7ffffa7ffff17ffff17ffff17ffff17ffff17ffff17ffffa7ffffa7ffffa7ffffa7ffff18000007ffff48000007ffff77ffffd7ffff77ffff47ffff17ffff47ffffd8000007ffffa7ffffa7ffff47ffffa8000007ffffd8000007ffffa,0x1,1⟩
  | 3 => ⟨0x7fffa77fff867fffa78000008000008000007fffdf7fffdf8000007fffa78000007fffc87fffa78000007fffc87fffdf7fffdf7fffdf7fffa77fffc87fff4e7fff4e7fff4e7fff4e7fff4e7fff4e7fffc87fffc87fffc87fffc87fffa78000007fffc88000007fff867fffa77fff867fffc87fffa77fffc87fffa78000007fffdf7fff6f8000008000007fffdf8000007fffa77fffc8,0xb000000,11⟩
  | 4 => ⟨0x7fffca7fffe27fffca8000008000008000007fffe87fffee7ffff07fffe28000007fffe27ffff47ffff87fffe27fffe88000008000007fffe27fffe27fffac7fffac7fffac7fffac7fffac7fffac7fffe27fffe27fffe27fffe27fffb88000007fffda8000007fffca7fffe27fffca7fffda7fffb87fffda7fffe28000007fffe87fffd68000007ffff87ffff07fffee7ffff47fffe2,0x5000006,4⟩
  | 5 => ⟨0x7ffff97ffff87ffff97ffff88000008000007ffff88000007ffffc7ffff48000007ffff98000007ffff98000007ffff97ffffc7ffffc7ffffc7ffff87fffed7fffed7fffed7fffed7fffed7fffed8000008000008000008000007ffff58000007ffff98000007ffffc7ffff47ffffc7ffff97ffff57ffff97ffff48000007ffff97ffff87ffff17ffff88000007ffffc7ffff87ffff1,0x1,0⟩
  | 6 => ⟨0x7ffff18000007ffff18000008000008000007ffff98000007ffffc8000008000007ffff88000007ffff87ffff57ffff87ffffc7ffffc7ffffc7ffff97fffed7fffed7fffed7fffed7fffed7fffed7ffff97ffff97ffff97ffff97fffed7ffffc7ffff17ffffc7ffff57ffffc7ffff57ffff17fffed7ffff17ffffc7ffffc7ffff87ffff97ffff17ffff98000007ffffc7ffffc7ffff4,0x1,0⟩
  | 7 => ⟨0x7ffff18000007ffff18000008000008000007fffed8000007ffffc7ffff38000007ffffc8000007ffffa8000007ffffa7ffffc7ffffc7ffffc7ffff77fffed7fffed7fffed7fffed7fffed7fffed7ffff77ffff77ffff77ffff77fffed7ffff77ffff17ffff77ffff17ffffc7ffff17ffff17fffed7ffff17ffffc7ffff77ffffa7ffff77ffff37fffed8000007ffffc7ffff77ffff3,0x1,1⟩
  | 8 => ⟨0x7ffff28000007ffff28000008000008000007ffff88000007ffffc7ffff48000007ffffa8000007ffff87ffff27ffff87ffffc7ffffc7ffffc7ffffa7fffee7fffee7fffee7fffee7fffee7fffee7ffffa7ffffa7ffffa7ffffa7fffee7ffff87ffff27ffff87ffff47ffffc7ffff47ffff27fffee7ffff27ffffc7ffff87ffff87ffffa8000007ffff88000007ffffc7ffff87ffff2,0x1,1⟩
  | 9 => ⟨0x7ffff18000007ffff18000008000008000008000008000007ffffc8000008000007ffff18000007ffff77ffff67ffff77ffffc7ffffc7ffffc7ffffa7fffed7fffed7fffed7fffed7fffed7fffed7ffffa7ffffa7ffffa7ffffa7fffed7ffffc7ffff17ffffc7ffffc7ffffc7ffffc7ffff17fffed7ffff17ffffc7ffffc7ffff77ffffa7ffff78000008000007ffffc7ffffc7fffed,0x1,1⟩
  | 10 => ⟨0x7ffff57ffffc7ffff58000008000008000007ffff67ffffc8000007ffffc8000007ffff78000007ffffb7ffffa7ffffb8000008000007ffffc7ffffa7ffff17ffff17ffff17ffff17ffff17ffff17ffffa7ffffa7ffffa7ffffa7ffff18000007ffff58000007ffffa7ffffc7ffffa7ffff57ffff17ffff57ffffc8000007ffffb7ffffa7ffff17ffff68000007ffffc8000007ffff7,0x1,1⟩
  | 11 => ⟨0x7fffd48000007fffd48000008000008000007fffd48000007ffff37ffff38000008000008000007fffea7fffea7fffea7ffff37ffff37ffff37fffea7fffc77fffc77fffc77fffc77fffc77fffc77fffea7fffea7fffea7fffea7fffc78000007fffd48000007fffc77ffff37fffc77fffd47fffc77fffd47ffff38000007fffea7fffea7fffea7fffd48000007ffff3800000800000,0x3,3⟩
  | 12 => ⟨0x7ffff27ffff87ffff27ffff88000008000007ffffa8000007ffffc7ffff28000007ffff88000007ffffa7ffff67ffffa7ffffc7ffffc7ffffc7ffff87fffee7fffee7fffee7fffee7fffee7fffee7ffff87ffff87ffff87ffff87ffff67ffff67ffff27ffff67ffff67ffffc7ffff67ffff27ffff67ffff27ffffc7ffff67ffffa7ffff88000007ffffa8000007ffffc7fffee7ffff6,0x1,1⟩
  | 13 => ⟨0x7fffd37fffcc7fffd37fffef7ffff28000007fffef7fffdd8000007fffdb8000007fffd38000008000007fffda7ffff57ffff57ffff57fffe87fffcd7fffaa7fffaa7fffaa7fffaa7fffaa7fffaa7fffec7fffec7fffec7fffec7fffbb7fffd47fffde7fffd47fffe87fffd77fffe87fffde7fffbb7fffde7fffd77fffd47fffe77fffdb7fffd67fffe47ffff57fffe87fffc37fffbe,0x6000006,3⟩
  | 14 => ⟨0x7fffe47fffe57fffe47ffff57ffff58000007ffff57ffff07ffff87ffff88000007fffe48000008000007fffc97ffff88000008000007ffff07fffe17fffc97fffc97fffc97fffc97fffc97fffc97ffff77ffff77ffff77ffff77fffd47fffdd7fffec7fffdd7fffda7fffe57fffda7fffec7fffd47fffec7fffe57fffdd7fffed7fffec7ffff87fffed7ffff87ffff07fffe87fffdc,0x4000004,2⟩
  | 15 => ⟨0x7fffd27fffd97fffd27ffff18000008000007fffcc7fffe87ffff37fffe88000007fffc78000007fffef7fffe17fffe28000008000007fffe87fffe17fffab7fffab7fffab7fffab7fffab7fffab7ffff07ffff07ffff07ffff07fffba7ffff17fffdf7ffff17ffff37fffd97ffff37fffdf7fffba7fffdf7fffd97ffff17fffe27fffe17fffc87fffd97ffff37fffe88000007fffc7,0x7000006,3⟩
  | _ => ⟨0,0,0⟩
private def freezeB8 : ℕ → Frozen
  | 0 => ⟨0x7fffbc8000007fffbc8000008000008000007fffc18000007fffeb7fffeb8000007fffd18000007fffd67fffe67fffd67fffeb7fffeb7fffeb7fffe67fffa77fffa77fffa77fffa77fffa77fffa77fffe67fffe67fffe67fffe67fffa78000007fffbc8000007fffd67fffeb7fffd67fffbc7fffa77fffbc7fffeb8000007fffd67fffe67fffeb7fffc18000007fffeb8000007fffd1,0x5,5⟩
  | 1 => ⟨0x7fffa37fffb47fffa37fffe48000008000007fffce7fffd07fffe97fffa28000007fffb98000007fffe57fffb97fffce8000008000007fffd07fffb97fff577fff577fff577fff577fff577fff577fffd57fffd57fffd57fffd57fff737fff8e7fffba7fff8e7fff827fffb47fff827fffba7fff737fffba7fffb47fff8e7fffce7fffb98000007fffe57fffe97fffd07fff727fffb9,0xc00000c,7⟩
  | 2 => ⟨0x7ffdfa7ffeb67ffdfa8000008000008000007fff0d7fff247fff8d7ffe318000007ffeed7fff927fff807ffd8c7fff0d8000008000007ffeb67ffeed7ffcb07ffcb07ffcb07ffcb07ffcb07ffcb07ffeed7ffeed7ffeed7ffeed7ffd1e7ffe9f7ffe6d7ffe9f7ffdc37ffeb67ffdc37ffe6d7ffd1e7ffe6d7ffeb67ffe9f7fff0d7ffe7f8000007fff807fff8d7fff247fff0d7ffd8c,0x3a000037,39⟩
  | 3 => ⟨0x7fee1f7ff0ef7fee1f7ffa537ff94b8000007ff42f7ff69c7ffae47fe4bb8000007ff4438000008000007ff5377ffae48000008000007ff69c7fed8e7fdf0e7fdf0e7fdf0e7fdf0e7fdf0e7fdf0e7ff9f07ff9f07ff9f07ff9f07fe4bb7fe8727ff33b7fe8727fe51e7ff0ef7fe51e7ff33b7fe4bb7ff33b7ff0ef7fe8727ff42f7ff4438000007ff94b7ffae47ff69c7fee1f7fee82,0x28e000259,310⟩
  | 4 => ⟨0x7ffff17ffff37ffff17ffffb7ffff98000007ffffb7ffff87ffffb7fffec8000007ffff18000008000007ffffd7ffffb8000008000007ffff87ffff17fffe47fffe47fffe47fffe47fffe47fffe47ffffd7ffffd7ffffd7ffffd7fffe97ffff97ffff67ffff97fffee7ffff37fffee7ffff67fffe97ffff67ffff37ffff97ffff47ffff87ffff98000007ffffb7ffff87ffff47ffffd,0x2000002,1⟩
  | 5 => ⟨0x7fffcf7fffde7fffcf8000008000008000007fffe77fffe97ffff47fffde8000007fffe87ffff57ffff37fffe87fffe78000008000007fffde7fffe87fffad7fffad7fffad7fffad7fffad7fffad7fffe87fffe87fffe87fffe87fffb88000007fffdb8000007fffc57fffde7fffc57fffdb7fffb87fffdb7fffde8000007fffe77fffdd8000007ffff37ffff47fffe97ffff57fffe8,0x6000006,4⟩
  | 6 => ⟨0x7ffefd7fffc97ffefd7fffc98000008000007fffca8000007fff247ffefc8000007ffefc8000007fffa27ffe907fff337fff937fff937fff937fff937ffe597ffe597ffe597ffe597ffe597ffe597fffca7fffca7fffca7fffca7ffe907ffec67fff6c7ffec67fff267fff5c7fff267fff6c7ffe907fff6c7fff5c7ffec67fff337fff937ffefd7fff5b7fff917fff937ffe8f7fff93,0x2500001b,13⟩
  | 7 => ⟨0x7fff047fff577fff048000008000008000007fff2c7fff897fffac7fff578000007fffd87fffce7fffd87fff807fff848000008000007fff577fff807ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7fff807fff807fff807fff807ffe8d8000007fff588000007ffe837fff577ffe837fff587ffe8d7fff587fff578000007fff847fff4e7fff587fff807fffac7fff897fffce7fffd8,0x1c00001e,21⟩
  | 8 => ⟨0x7ffed27fffeb7ffed27fffeb8000008000007fff358000007fff2f7fff178000007fff888000007fffa67fff2f7fff357fffa07fffa07fffa07fff887ffe5d7ffe5d7ffe5d7ffe5d7ffe5d7ffe5d7fff9d7fff9d7fff9d7fff9d7ffe727ffecc7fff437ffecc7ffec07fff8b7ffec07fff437ffe727fff437fff8b7ffecc7fff357fff888000007fffa67fff8f7fffa07ffeb77fff2f,0x26000018,20⟩
  | 9 => ⟨0x7fffdb7fffec7fffdb8000008000008000007ffff68000007ffff67fffec8000007fffe57fffec8000007fffe57ffff68000008000007fffec7fffe57fffc77fffc77fffc77fffc77fffc77fffc77fffe57fffe57fffe57fffe57fffdb8000007fffe58000007fffe27fffec7fffe27fffe57fffdb7fffe57fffec8000007ffff67fffd18000008000007ffff68000007fffec7fffe5,0x3000000,3⟩
  | 10 => ⟨0x7fff887fffd07fff888000008000008000007fffc77fffd87fffdc7fff6d8000007fffc17ffff87fffeb7fffdc7fffc78000008000007fffd07fffc17fff587fff587fff587fff587fff587fff587fffc17fffc17fffc17fffc17fff607fff9d7fffac7fff9d7fff977fffd07fff977fffac7fff607fffac7fffd07fff9d7fffc77fffb98000007fffeb7fffdc7fffd87fff957fffdc,0xc00000a,9⟩
  | 11 => ⟨0x7f8b5a7ff8397f8b5a8000008000008000007fbecc8000007fb1a37f97518000007fcc8e7ff8397fe5ae7f83937fbecc7fd8857fd8857fd0be7fcc8e7f5c187f5c187f5c187f5c187f5c187f5c187fcc8e7fcc8e7fcc8e7fcc8e7f63df7fb7057fb23c7fb7057f8f8a7fd0be7f8f8a7fb23c7f63df7fb23c7fd0be7fb7057fbecc7fc4c78000007fe5ae7fd91e7fd8857fbecc7f8393,0xcf60009df,2195⟩
  | 12 => ⟨0x7ffff77fffab7ffff78000007ffffb8000008000007fffd88000007fffce8000007ffff77fffd38000007fffdc7ffffc7ffffc7ffffc7fffaf7ffffb7fffa67fffa67fffa67fffa67fffa67fffa68000008000008000008000007fffd37fffd77ffffb7fffd77fffaf7fffaf7fffaf7ffffb7fffd37ffffb7fffaf7fffd77ffff77fffd37ffff77ffffc7ffffc7fffdc7fffaa7fffd8,0x1000009,0⟩
  | 13 => ⟨0x7fffee7fffaf7fffee8000007ffff78000007fffd37fffd38000007fffd38000007fffd37fffdc8000007fffdc7ffff77ffff77ffff77fffb87ffff77fffa67fffa67fffa67fffa67fffa67fffa68000008000008000008000007fffca7fffd37ffff77fffd37fffd37fffb87fffd37ffff77fffca7ffff77fffb87fffd37fffee7fffdc7fffd37fffdc7ffff77fffdc7ffff77fffb8,0x2000009,0⟩
  | 14 => ⟨0x7ffff67ffff37ffff68000008000008000007ffff37ffff68000007ffff78000007ffff17ffff18000007ffffa7ffffc7ffffc7ffffc7ffff77ffffa7fffed7fffed7fffed7fffed7fffed7fffed7ffffa7ffffa7ffffa7ffffa7ffffc8000007ffffa8000007ffffc7ffff77ffffc7ffffa7ffffc7ffffa7ffff78000007ffffc7ffff77ffff77ffff77ffffc7ffffa7ffff17ffff1,0x1000000,1⟩
  | 15 => ⟨0x7ffff57ffff47ffff58000008000008000007ffff97fffed8000007ffff88000007ffffc7ffff98000007ffff97ffffc7ffffc7ffffc7ffff87ffff97fffed7fffed7fffed7fffed7fffed7fffed7ffff97ffff97ffff97ffff97ffff48000007ffff98000007ffff17ffff87ffff17ffff97ffff47ffff97ffff88000007ffffc8000007ffff57ffff57ffffc7ffff17ffff97ffffc,0x1000000,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB9 : ℕ → Frozen
  | 0 => ⟨0x7fff707fffd47fff708000008000008000007fffa87fffd48000007fffd48000007fff707fffa87fffd47fff9c7fffd48000008000007fffd47fff9c7fff447fff447fff447fff447fff447fff447fff9c7fff9c7fff9c7fff9c7fff9c8000007fff708000007fffd47fffd47fffd47fff707fff9c7fff707fffd48000007fffd47fff447fffd47fffa88000007fffd47fffa87fff70,0x0,11⟩
  | 1 => ⟨0x7fff267ffed47fff268000008000008000007ffe9e7fff178000007fff358000007fff787fffbd7fffed7fff9a7fff8c7fff9f7fff9f7fff357fff9a7ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7fff9a7fff9a7fff9a7fff9a7ffe9e8000007fff878000007ffee37fff357ffee37fff877ffe9e7fff877fff358000007fff8c7fff577fff127ffeff7fff9f7fff787fffbd7fff78,0x18000022,20⟩
  | 2 => ⟨0x7fffb87ffff77fffb87ffff78000008000007fffca8000007fffd37ffff78000007fffd38000007fffdc7ffff77fffb87ffff77ffff77ffff77ffff77fffa67fffa67fffa67fffa67fffa67fffa68000008000008000008000007fffaf7ffff77fffdc7ffff77fffdc7fffee7fffdc7fffdc7fffaf7fffdc7fffee7ffff77fffb87ffff77fffca7fffa67fffdc7ffff78000007fffd3,0x9000002,0⟩
  | 3 => ⟨0x7fffaf7ffffb7fffaf7ffffb8000008000007fffdc8000007fffd87ffffc8000007fffce8000007fffd37ffffb7fffaf7ffffc7ffffc7ffffc7ffffb7fffa67fffa67fffa67fffa67fffa67fffa68000008000008000008000007fffab7ffffb7fffd37ffffb7fffd37ffff77fffd37fffd37fffab7fffd37ffff77ffffb7fffaf7ffffb7fffd38000007fffdc7ffffc8000007fffce,0x9000001,0⟩
  | 4 => ⟨0x7fe5467ff7c77fe5468000008000008000007ff7c77ff7c78000007ff7c78000007fdd0d8000007ff3aa7ff19c7ff3aa8000008000007ff7c77ff19c7fdd0d7fdd0d7fdd0d7fdd0d7fdd0d7fdd0d7ff19c7ff19c7ff19c7ff19c7fdd0d8000007fe5468000008000007ff7c78000007fe5467fdd0d7fe5467ff7c78000007ff3aa7ff19c7feb717ff7c78000007ff7c78000007fdd0d,0x20e,526⟩
  | 5 => ⟨0x7fffe07fffd97fffe08000008000008000007ffff37fffe68000007fffe68000007fffed7ffff38000007fffed7ffff37ffff37ffff37fffe67fffed7fffc67fffc67fffc67fffc67fffc67fffc67fffed7fffed7fffed7fffed7fffd38000007fffed8000007fffd97fffe67fffd97fffed7fffd37fffed7fffe68000007ffff37fffe08000008000007ffff37fffd97ffff37fffed,0x3000000,3⟩
  | 6 => ⟨0x7fffdd7fffdd7fffdd8000008000008000007ffff38000008000007fffea8000007fffea7fffdd8000007fffea7ffff37ffff37ffff37fffea7fffea7fffc77fffc77fffc77fffc77fffc77fffc77fffea7fffea7fffea7fffea7fffea8000007fffea8000007fffdd7fffea7fffdd7fffea7fffea7fffea7fffea8000007ffff37fffc78000008000007ffff37ffff37fffdd7fffea,0x3000000,3⟩
  | 7 => ⟨0x7fffd27fffc37fffd28000008000008000007fffe27fffce8000007fffda8000007ffff07ffff57ffff97ffff07fffe27fffe97fffe97fffda7ffff07fffac7fffac7fffac7fffac7fffac7fffac7ffff07ffff07ffff07ffff07fffb78000007fffe98000007fffbc7fffda7fffbc7fffe97fffb77fffe97fffda8000007fffe27fffe58000007ffff97fffe97fffe57ffff57ffff0,0x6000007,4⟩
  | 8 => ⟨0x7fffc97fffe27fffc98000008000008000007fffe67fffe87fffea7fffe28000007fffe37ffffa7ffffc7fffe37fffe68000008000007fffe27fffe37fffab7fffab7fffab7fffab7fffab7fffab7fffe37fffe37fffe37fffe37fffb18000007fffdf8000007fffc87fffe27fffc87fffdf7fffb17fffdf7fffe28000007fffe67fffdd8000007ffffc7fffea7fffe87ffffa7fffe3,0x5000006,5⟩
  | 9 => ⟨0x7fff967fffc47fff968000008000008000007fffc47fffd17fffd17fffc48000007fffd27ffff37ffff37fffd27fffc48000008000007fffc47fffd27fff5a7fff5a7fff5a7fff5a7fff5a7fff5a7fffd27fffd27fffd27fffd27fff678000007fffc58000007fff887fffc47fff887fffc57fff677fffc57fffc48000007fffc47fffc58000007ffff37fffd17fffd17ffff37fffd2,0xc00000c,9⟩
  | 10 => ⟨0x7fffdb7ffff07fffdb8000008000008000007fffed7ffff27ffff17ffff08000007fffee7ffffe7ffffc7fffee7fffed8000008000007ffff07fffee7fffcb7fffcb7fffcb7fffcb7fffcb7fffcb7fffee7fffee7fffee7fffee7fffcd8000007fffea8000007fffdd7ffff07fffdd7fffea7fffcd7fffea7ffff08000007fffed7fffec8000007ffffc7ffff17ffff27ffffe7fffee,0x4000003,3⟩
  | 11 => ⟨0x7ffea97ffef87ffea97ffef88000008000007fff2d8000007fff7c7ffe258000007fff7c8000007fff2d7fff2d7fff2d7fff7c7fff7c7fff7c7fff7c7ffe257ffe257ffe257ffe257ffe257ffe257fff7c7fff7c7fff7c7fff7c7fff2d7ffea97ffea97ffea97ffea97fff7c7ffea97ffea97fff2d7ffea97fff7c7ffea97fff2d7fff7c8000007fff2d8000007fff7c7ffea97fff2d,0x1a,0⟩
  | 12 => ⟨0x7fff627fffbe7fff628000008000008000007fff207fffbe8000007fffbe8000007fffbe8000007fffbe7fff207fffbe8000008000007fffbe7fffa47fff207fff207fff207fff207fff207fff207fffa47fffa47fffa47fffa47fff207fff7c7fff627fff7c7fff627fffbe7fff627fff627fff207fff627fffbe7fff7c7fffbe7fffa47fff627fff208000007fffbe7fff7c7fffbe,0xd,13⟩
  | 13 => ⟨0x7fffc08000007fffc08000008000008000007fffa68000007fffe67fffe68000007fffe68000007fffe07fffe07fffe07fffe67fffe67fffe67fffe07fffa67fffa67fffa67fffa67fffa67fffa67fffe07fffe07fffe07fffe07fffa68000007fffc08000007fffc07fffe67fffc07fffc07fffa67fffc07fffe68000007fffe07fffe07fffc67fffa68000007fffe68000007fffe6,0x5,5⟩
  | 14 => ⟨0x7fff877fffec7fff877fffec8000008000007fffb58000007fffaa7fff738000007fffbe8000007fffc97fff737fffb57fffbe7fffbe7fffbe7fffbe7fff317fff317fff317fff317fff317fff317fffd27fffd27fffd27fffd27fff457fff457fff9b7fff457fff5f7fffaa7fff5f7fff9b7fff457fff9b7fffaa7fff457fffb57fffbe8000007fffc97fffec7fffbe7fff317fff73,0x1400000d,9⟩
  | 15 => ⟨0x7fff277fff327fff277fffc08000008000007fff467fff727fffb87ffeb88000007fffa18000007fffa17fffb87fff598000008000007fff727fff8e7ffe597ffe597ffe597ffe597ffe597ffe597fffce7fffce7fffce7fffce7ffe997fff867fff6f7fff867ffef87fff327ffef87fff6f7ffe997fff6f7fff327fff867fff597fff8e7fff2f7fff8e7fffb87fff727fff467ffee7,0x2400001c,12⟩
  | _ => ⟨0,0,0⟩
private def freezeB10 : ℕ → Frozen
  | 0 => ⟨0x7ffefe7fffda7ffefe7fffda8000008000007fff848000007fff317fffda8000007fff548000007fff8f7fff4c7fff397fff877fff877fff877fff9f7ffe5f7ffe5f7ffe5f7ffe5f7ffe5f7ffe5f7fffc57fffc57fffc57fffc57ffe857fff877fff547fff877fff317fff617fff317fff547ffe857fff547fff617fff877fff397fff9f7fff697fffda7fffaa7fff877fff617ffeb5,0x2b000018,15⟩
  | 1 => ⟨0x7fffa47fffec7fffa47fffec8000008000007fff958000007fffa97fffc88000007fff8b8000007fffdb7fffd47fffbc7fffc87fffc87fffc87fffd47fff587fff587fff587fff587fff587fff587fffe87fffe87fffe87fffe87fff6c7fffec7fffc37fffec7fffe17fffb47fffe17fffc37fff6c7fffc37fffb47fffec7fffbc7fffd47fff8f7fffb47fffe17fffc88000007fff8b,0xf00000b,6⟩
  | 2 => ⟨0x7fee187ffc057fee187ffc058000008000007ff2cc8000007fef2e8000008000007ff7518000007ff8c47fec777ff2cc7ff5267ff5267ff5267ff7517fdf437fdf437fdf437fdf437fdf437fdf437ffb4c7ffb4c7ffb4c7ffb4c7fe33e7ff12b7ff4107ff12b7fe3f77ff12b7fe3f77ff4107fe33e7ff4107ff12b7ff12b7ff2cc7ff7518000007ff8c47ffa087ff5267ff5267fec77,0x2fc00022c,301⟩
  | 3 => ⟨0x7fffce7ffff97fffce7ffff98000008000007fffdb8000007fffd57fffb48000007fffec8000007fffec7fffd47fffdb7fffe67fffe67fffe67fffec7fffad7fffad7fffad7fffad7fffad7fffad7ffff37ffff37ffff37ffff37fffb47fffc77fffdf7fffc77fffba7fffdf7fffba7fffdf7fffb47fffdf7fffdf7fffc77fffdb7fffec8000007fffec7fffef7fffe67fffce7fffd4,0x8000005,3⟩
  | 4 => ⟨0x7fff047fff577fff048000008000008000007fff847fff797fffc17fff3a8000007fff807fffde7fffc37fff1f7fff848000008000007fff577fff807ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7ffe5b7fff807fff807fff807fff807ffe7d7fff9f7fff437fff9f7ffedb7fff577ffedb7fff437ffe7d7fff437fff577fff9f7fff847fff5e8000007fffc37fffc17fff797fffc17fff1f,0x1f00001b,21⟩
  | 5 => ⟨0x7fff917fffc77fff918000008000008000007fffd07fffce7fffe77fffc78000007fffc17ffff97fffe97fffc17fffd08000008000007fffc77fffc17fff587fff587fff587fff587fff587fff587fffc17fffc17fffc17fffc17fff5f8000007fffaa8000007fff977fffc77fff977fffaa7fff5f7fffaa7fffc78000007fffd07fffba8000007fffe97fffe77fffce7ffff97fffc1,0xc00000a,9⟩
  | 6 => ⟨0x7fffe27fff5f7fffe28000008000008000007fffb57fffaa8000007ffff58000007fff977fffb57fffed7fff5f7fffe27ffff57ffff57fff6a8000007fff4c7fff4c7fff4c7fff4c7fff4c7fff4c8000008000008000008000007fff977fff5f7fffed7fff5f7fffb57fff6a7fffb57fffed7fff977fffed7fff6a7fff5f7fffe27fffb57fff977fffaa7ffff57fffb57fffaa7fffa2,0x400000f,0⟩
  | 7 => ⟨0x7fff947fffc07fff948000008000008000007fffad7fffcc7fffe37fffc08000007fffcf7ffff47ffff87fffb97fffdb8000008000007fffc07fffb97fff547fff547fff547fff547fff547fff547fffb97fffb97fffb97fffb97fff608000007fffb18000007fff857fffc07fff857fffb17fff607fffb17fffc08000007fffdb7fffad7fff887fff907fffe37fffcc7ffff47fffcf,0xa00000a,9⟩
  | 8 => ⟨0x7ffe4e7ffe647ffe4e8000008000008000007ffe647ffed07fff5d7ffe648000007ffcb27fff947fffb47fff3d7fff118000008000007ffe647fff3d7ffcb27ffcb27ffcb27ffcb27ffcb27ffcb27fff3d7fff3d7fff3d7fff3d7ffd1e8000007ffef18000008000007ffe648000007ffef17ffd1e7ffef17ffe648000007fff117ffed17ffd757ffdc17fff5d7ffed07fff947ffcb2,0x3600003d,39⟩
  | 9 => ⟨0x7fffdc7fffea7fffdc8000008000008000007ffff68000007ffff67fffea8000007fffe67fffea8000007fffe67ffff68000008000007fffea7fffe67fffc67fffc67fffc67fffc67fffc67fffc67fffe67fffe67fffe67fffe67fffdc8000007fffe68000007fffe07fffea7fffe07fffe67fffdc7fffe67fffea8000007ffff67fffd08000008000007ffff68000007fffea7fffe6,0x3000000,3⟩
  | 10 => ⟨0x7fffa97fffad7fffa98000008000008000007fffd07fffc37fffdf7fff9c8000007fffd97fffea7ffff17fffea7fffd08000008000007fffad7fffd97fff567fff567fff567fff567fff567fff567fffd97fffd97fffd97fffd97fff6c7fffc37fffca7fffc37fff7d7fffad7fff7d7fffca7fff6c7fffca7fffad7fffc37fffd07fffc38000007ffff17fffdf7fffc37fffd97fffea,0xb00000c,8⟩
  | 11 => ⟨0x7ffff17ffff47ffff17ffffd8000008000007ffff47ffff77ffff97ffff18000007ffffa8000007ffffb7fffe87ffff48000008000007ffff77ffffa7fffe57fffe57fffe57fffe57fffe57fffe57ffffd7ffffd7ffffd7ffffd7fffe87fffeb7ffff87fffeb7fffe87ffff47fffe87ffff87fffe87ffff87ffff47fffeb7ffff47ffffa8000007ffffb7ffff97ffff77fffe87fffe8,0x2000002,1⟩
  | 12 => ⟨0x7fec1d7ff2e87fec1d8000008000008000007ff6867ff5517ff95f7fe16e8000007ff5977ffd977ffd277ff41d7ff6868000008000007ff2e87ff5977fdf057fdf057fdf057fdf057fdf057fdf057ff5977ff5977ff5977ff5977fe16e7fe9b47ff2be7fe9b47fe96e7ff2e87fe96e7ff2be7fe16e7ff2be7ff2e87fe9b47ff6867ff32e8000007ffd277ff95f7ff5517fec1d7ff41d,0x236000223,444⟩
  | 13 => ⟨0x7fff6f8000007fff6f8000008000008000007fff628000007fffb17fffb18000007fff6f8000007fffbe7fffb17fffbe7fffb17fffb17fffb17fffb17fff207fff207fff207fff207fff207fff207fffb17fffb17fffb17fffb17fff208000007fff6f8000007fffb17fffb17fffb17fff6f7fff207fff6f7fffb18000007fffbe7fffb17fff207fff628000007fffb18000007fff6f,0xd,13⟩
  | 14 => ⟨0x7fff6f8000007fff6f8000008000008000007fffbe8000007fffb17fffb18000007fffb18000007fffb17fffbe7fffb17fffb17fffb17fffb17fffbe7fff207fff207fff207fff207fff207fff207fffbe7fffbe7fffbe7fffbe7fff208000007fff6f8000007fff6f7fffb17fff6f7fff6f7fff207fff6f7fffb18000007fffb17fffbe7fff6f7fffbe8000007fffb18000007fffb1,0xd,13⟩
  | 15 => ⟨0x7fec5f7ffe997fec5f7ffe998000008000007ff6918000007ff1997fef2d8000007ff4678000007ff95f7fec5f7ff6917ff4677ff4677ff4677ff4677fdf5f7fdf5f7fdf5f7fdf5f7fdf5f7fdf5f7ff5ce7ff5ce7ff5ce7ff5ce7fe0c67fe22d7fef2d7fe22d7fe9917ff3007fe9917fef2d7fe0c67fef2d7ff3007fe22d7ff6917ff4678000007ff95f7ffd327ff4677fe3947fec5f,0x2ce0001ef,435⟩
  | _ => ⟨0,0,0⟩
private def freezeB11 : ℕ → Frozen
  | 0 => ⟨0x7ffff87fffec7ffff87ffff88000008000008000007ffff47ffffd7fffec8000007ffff08000007ffffb7ffff07ffff88000008000007ffff47ffff87fffe47fffe47fffe47fffe47fffe47fffe48000008000008000008000007fffec7ffff07ffffb7ffff07fffec7fffec7fffec7ffffb7fffec7ffffb7fffec7ffff07ffff87ffff87ffff87ffffd7ffffd7ffff47ffff87ffff8,0x1000002,0⟩
  | 1 => ⟨0x7fffa97fffad7fffa97fffef8000008000007fffa57fffbe7fffe77fffbe8000007fff6f8000007fffe87fffc97fffcf8000008000007fffbe7fffc97fff567fff567fff567fff567fff567fff567fffda7fffda7fffda7fffda7fff677fffef7fffc27fffef7fffd67fffad7fffd67fffc27fff677fffc27fffad7fffef7fffcf7fffc97fffa67fffbe7fffe77fffbe8000007fff6f,0xc00000b,8⟩
  | 2 => ⟨0x7fffac7fffad7fffac7fffef8000008000007fffc87fffbe7fffe47fffbe8000007fffd38000007fffe37fffd47fffc78000008000007fffbe7fffd47fff597fff597fff597fff597fff597fff597fffe57fffe57fffe57fffe57fff6a7fffef7fffc87fffef7fff757fffad7fff757fffc87fff6a7fffc87fffad7fffef7fffc77fffd47fffc97fffac7fffe47fffbe8000007fffd3,0xe00000b,7⟩
  | 3 => ⟨0x7ffe2c7fffc27ffe2c7fffc28000008000007ffd4a8000007ffe327ffece8000007ffe408000007fff567fff347ffeba7ffece7ffece7ffece7fff347ffcbc7ffcbc7ffcbc7ffcbc7ffcbc7ffcbc7fff727fff727fff727fff727ffcfa7fffc27ffec87fffc27ffeba7ffe907ffeba7ffec87ffcfa7ffec87ffe907fffc27ffeba7fff347ffe907ffde67fff647ffece8000007ffe40,0x4e000033,35⟩
  | 4 => ⟨0x7fff007fffef7fff007fffef8000008000007ffeef8000007fff1e7fff738000008000008000007fffa27fffa27fff4d7fff737fff737fff737fffa27ffe627ffe627ffe627ffe627ffe627ffe627fffb37fffb37fffb37fffb37ffe737fffef7fff557fffef7ffe737fff627ffe737fff557ffe737fff557fff627fffef7fff4d7fffa27fffa27fff447fffab7fff73800000800000,0x2b000018,19⟩
  | 5 => ⟨0x7fffe17fffe87fffe18000008000008000007ffff47fffec7ffff97ffff08000007fffed7ffffc7ffffb7fffcd7ffff48000008000007fffe87fffed7fffc97fffc97fffc97fffc97fffc97fffc97fffed7fffed7fffed7fffed7fffcd7fffe07fffe87fffe07fffdc7fffe87fffdc7fffe87fffcd7fffe87fffe87fffe07ffff47fffe98000007ffffb7ffff97fffec7fffdc7fffcd,0x3000003,3⟩
  | 6 => ⟨0x7fffdd7fffec7fffdd8000008000008000007ffff47fffee7ffff97fffd28000007fffe97ffffe7ffffb7ffff97ffff48000008000007fffec7fffe97fffc97fffc97fffc97fffc97fffc97fffc97fffe97fffe97fffe97fffe97fffcb7fffe27fffe47fffe27fffe07fffec7fffe07fffe47fffcb7fffe47fffec7fffe27ffff47fffe78000007ffffb7ffff97fffee7fffe47ffff9,0x3000003,3⟩
  | 7 => ⟨0x7ffdff7fffde7ffdff7fffde8000008000007ffe998000007ffe3b7ffd7f8000007fff448000007fff447ffddd7ffe997ffee67ffee67ffee67fff447ffcc37ffcc37ffcc37ffcc37ffcc37ffcc37fff667fff667fff667fff667ffce57ffe777ffeaa7ffe777ffd5d7ffec47ffd5d7ffeaa7ffce57ffeaa7ffec47ffe777ffe997fff448000007fff447fff557ffee67ffe997ffddd,0x5500002f,38⟩
  | 8 => ⟨0x7fffa57fffb37fffa57ffff48000008000007fffcf7fffbf7fffe67fffb38000007fffca8000007fffe97fffd67fffcf8000008000007fffbf7fffca7fff587fff587fff587fff587fff587fff587fffd67fffd67fffd67fffd67fff648000007fffbf8000007fff827fffb37fff827fffbf7fff647fffbf7fffb38000007fffcf7fffca8000007fffe97fffe67fffbf7ffff47fffd6,0xd00000b,8⟩
  | 9 => ⟨0x7fffd37fffda7fffd37ffffa8000008000007fffe37fffe07ffff17fffe08000007fffea8000007ffff27fffea7fffe38000008000007fffe07fffea7fffad7fffad7fffad7fffad7fffad7fffad7ffff07ffff07ffff07ffff07fffb37ffffa7fffe27ffffa7fffbd7fffda7fffbd7fffe27fffb37fffe27fffda7ffffa7fffe37fffea8000007ffff27ffff17fffe08000007fffea,0x7000005,4⟩
  | 10 => ⟨0x7ffffc7ffff47ffffc7ffffb8000008000007ffff07ffff98000007ffff98000007ffff98000007ffffc7ffffb7ffffc8000008000007ffff97ffffb7ffff07ffff07ffff07ffff07ffff07ffff08000008000008000008000007ffff57ffffb7ffffc7ffffb7ffffc7ffff47ffffc7ffffc7ffff57ffffc7ffff47ffffb7ffffc7ffffb7ffff47ffff08000007ffff98000007ffff9,0x1,0⟩
  | 11 => ⟨0x7fffe87ffff37fffe87ffff38000008000007ffff38000007ffff37fffe88000007fffe88000007fffe87fffe87ffff37fffe87fffe87fffe87fffe87fffc37fffc37fffc37fffc37fffc37fffc37fffdb7fffdb7fffdb7fffdb7fffd07ffff37fffc37ffff37fffe87fffdb7fffe87fffc37fffd07fffc37fffdb7ffff37ffff37fffe88000007fffe87fffdb7fffe88000007fffe8,0x3,0⟩
  | 12 => ⟨0x7ffff57ffff97ffff58000008000008000007ffff57ffff98000008000008000007ffff28000007ffffc7ffff27ffffc8000008000007ffff97ffff97fffee7fffee7fffee7fffee7fffee7fffee7ffff97ffff97ffff97ffff97fffee7ffff97ffff57ffff97ffffc7ffff97ffffc7ffff57fffee7ffff57ffff97ffff97ffffc7ffff97ffff97ffff58000007ffff97ffff97ffff9,0x1,1⟩
  | 13 => ⟨0x7fff7c8000007fff7c8000008000008000007fff628000007fffa47fffa48000007fff628000007fffbe7fffbe7fffbe7fffa47fffa47fffa47fffbe7fff207fff207fff207fff207fff207fff207fffbe7fffbe7fffbe7fffbe7fff208000007fff7c8000007fffbe7fffa47fffbe7fff7c7fff207fff7c7fffa48000007fffbe7fffbe7fff207fff628000007fffa48000007fff62,0xd,13⟩
  | 14 => ⟨0x7fff0d7fff4b7fff0d7ffff18000008000007fffa47fff5a7fffe27fffe28000007fff5a8000007fffc27ffe967fffa48000008000007fff5a7fff5a7ffe587ffe587ffe587ffe587ffe587ffe587fff697fff697fff697fff697ffe677fff2d7fff2b7fff2d7ffeef7fff4b7ffeef7fff2b7ffe677fff2b7fff4b7fff2d7fffa47fff5a8000007fffc27fffe27fff5a7fff3c7ffe96,0x1e000018,22⟩
  | 15 => ⟨0x7ffff48000007ffff48000008000008000007ffffc8000007ffff57ffffc8000007ffff88000008000007fffed7ffffc7ffff97ffff97ffff97ffff87fffed7fffed7fffed7fffed7fffed7fffed7ffff87ffff87ffff87ffff87fffed7ffff57ffff87ffff57ffff57ffff97ffff57ffff87fffed7ffff87ffff97ffff57ffffc7ffff88000008000007ffffc7ffff97ffff57fffed,0x1,1⟩
  | _ => ⟨0,0,0⟩
private def freezeB12 : ℕ → Frozen
  | 0 => ⟨0x8000007ffef88000007ffef88000008000007fff7c8000007fff7c7fff2d8000007fff7c8000007ffe257fff7c7fff7c7fff2d7fff2d7fff2d7fff7c7ffe257ffe257ffe257ffe257ffe257ffe257fff7c7fff7c7fff7c7fff7c7fff2d7ffef87ffea97ffef87ffea97ffe257ffea97ffea97fff2d7ffea97ffe257ffef87fff7c7fff7c8000007ffe257ffea97fff2d8000007fff7c,0x1a,0⟩
  | _ => ⟨0,0,0⟩
def frozenAt (i : ℕ) := (if i < 96 then (if i < 48 then (if i < 16 then freezeB0 (i%16) else (if i < 32 then freezeB1 (i%16) else freezeB2 (i%16))) else (if i < 64 then freezeB3 (i%16) else (if i < 80 then freezeB4 (i%16) else freezeB5 (i%16)))) else (if i < 144 then (if i < 112 then freezeB6 (i%16) else (if i < 128 then freezeB7 (i%16) else freezeB8 (i%16))) else (if i < 176 then (if i < 160 then freezeB9 (i%16) else freezeB10 (i%16)) else (if i < 192 then freezeB11 (i%16) else freezeB12 (i%16)))))
end PentagonGeneral

-- WordBits

namespace PentagonGeneral
def wordGet (x : ℕ) (c : Cell) : ℕ := (x >>> (5*c.val)) % 32
def wordSet (x : ℕ) (c : Cell) (v : ℕ) : ℕ := x ^^^ ((wordGet x c ^^^ v) <<< (5*c.val))

private theorem get_xor (x y : ℕ) (c : Cell) :
    wordGet (x ^^^ y) c = wordGet x c ^^^ wordGet y c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wordGet,show 32=2^5 by decide,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_mod_two_pow]
  cases decide (i<5) <;> simp

private theorem get_shift {v : ℕ} (hv : v < 32) (a b : Cell) :
    wordGet (v <<< (5*a.val)) b = (if b=a then v else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wordGet,show 32=2^5 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases he : b=a
  · subst b
    simp only [if_true]
    by_cases h : i<5
    · simp [h]
    · have hz := Nat.testBit_lt_two_pow (i:=5) (x:=v) (by exact hv)
      have hpow : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 5 ≤ i))
      simp [h,Nat.testBit_lt_two_pow hpow]
  · simp only [if_neg he,Nat.zero_testBit]
    by_cases h : i<5
    · have ne : b.val ≠ a.val := fun h => he (Fin.ext h)
      by_cases hlt : 5*b.val+i < 5*a.val
      · simp [h,show ¬ 5*b.val+i ≥ 5*a.val by omega]
      · have five : 5 ≤ 5*b.val+i-5*a.val := by omega
        have hpow : v < 2 ^ (5*b.val+i-5*a.val) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (n:=2) (by decide) five)
        simp [h,Nat.testBit_lt_two_pow hpow]
    · simp [h]

theorem wordGet_set (x : ℕ) (a b : Cell) (v : ℕ) (hv : v<32) :
    wordGet (wordSet x a v) b = (if b=a then v else wordGet x b) := by
  have old : wordGet x a < 32 := Nat.mod_lt _ (by decide)
  have small : wordGet x a ^^^ v < 2^5 := Nat.xor_lt_two_pow old hv
  rw [wordSet,get_xor,get_shift small]
  by_cases h : b=a
  · subst b; simp
  · simp [h]
end PentagonGeneral

-- WordWalk

namespace PentagonGeneral
def wordSeed (g : Cell → ℕ) : List Cell → ℕ
  | [] => 0
  | c::cs => wordSet (wordSeed g cs) c (g c)

theorem wordSeed_eq {g : Cell → ℕ} (small : ∀ c, g c<32) (cs : List Cell) {b : Cell} (hb : b∈cs) :
    wordGet (wordSeed g cs) b = g b := by
  induction cs with
  | nil => simp at hb
  | cons c cs ih =>
    rw [wordSeed,wordGet_set _ _ _ _ (small _)]
    by_cases h : b=c
    · simp [h]
    · simp [h,ih (by simpa [h] using hb)]

def wordWalk (s : Cell → ℕ) (f : ℕ → Bool) : List Cell → ℕ → Bool
  | [], x => f x
  | c::cs,x => (List.range (s c+1)).all fun v => wordWalk s f cs (wordSet x c v)

theorem wordWalk_sound {s : Cell → ℕ} (small : ∀ c, s c<32) (axes : List Cell) (w : ℕ)
    (f : ℕ → Bool) {n : Neighborhood} (cap : ∀ b, n b ≤ s b)
    (outside : ∀ b, b∉axes → wordGet w b = n b) (good : wordWalk s f axes w=true) :
    ∃ z, (∀ d, wordGet z d=n d) ∧ f z=true := by
  induction axes generalizing w with
  | nil => exact ⟨w,fun d => outside d (by simp),good⟩
  | cons c cs ih =>
    obtain hv := List.all_eq_true.mp good (n c) (List.mem_range.mpr (by have := cap c; omega))
    apply ih _ _ hv
    intro d hd
    rw [wordGet_set _ _ _ _ (lt_of_le_of_lt (cap _) (small _))]
    by_cases h : d=c
    · simp [h]
    · simp [h,outside d (by simp [h,hd])]

theorem wordOutside {s c n} (h : allowedN s c n) {d} (hd : d∉ variableAxes s c) :
    initialN s c d=n d := by
  unfold initialN
  by_cases hf : fixedEdge c d = true
  · simp [hf,h.2.1 d hf]
  · have ff : fixedEdge c d=false := Bool.eq_false_iff.mpr hf
    simp only [ff,Bool.false_eq_true,if_false]
    by_cases hv : variableEdge c d = true
    · have z : s d=0 := by
        by_contra! nz
        exact hd (by simp [variableAxes,hv,show 0<s d by omega])
      have := h.1 d; omega
    · exact (h.2.2 d ff (Bool.eq_false_iff.mpr hv)).symm
end PentagonGeneral

-- WordSum

namespace PentagonGeneral
open Finset

def rangeGet (x j : ℕ) := (x >>> (5*j))%32

private theorem rem_digits (x n : ℕ) : (x % (32^n))%31 = (fsum (rangeGet x) n)%31 := by
  induction n with
  | zero => simp only [Nat.pow_zero,Nat.mod_one,Nat.zero_mod,fsum]
  | succ n ih =>
    have hp : 32 ^ n % 31 = 1 := by rw [Nat.pow_mod]; simp
    rw [Nat.pow_succ,Nat.mod_mul]
    rw [fsum]
    have hd : rangeGet x n = x / 32^n % 32 := by
      rw [rangeGet,Nat.shiftRight_eq_div_pow,show 2^(5*n)=32^n by rw [Nat.pow_mul]]
    rw [hd]
    conv_lhs => rw [Nat.add_mod,Nat.mul_mod,hp,ih]
    simp [Nat.add_mod]

def wordSum (x : ℕ) := (x % 37778931862957161709568)%31

theorem wordSum_eq (x : ℕ) : wordSum x = (∑ d : Cell, wordGet x d)%31 := by
  change (x%32^15)%31=_
  rw [rem_digits,show fsum (rangeGet x) 15 = ∑ d : Cell, wordGet x d from ?_]
  have spec (k : ℕ) : fsum (rangeGet x) k = ∑ j : Fin k, rangeGet x j.val := by
    induction k with
    | zero => simp [fsum]
    | succ k ih => rw [Fin.sum_univ_castSucc]; simp [fsum,ih]
  exact spec 15

def wordMask (p : Cell → Bool) : ℕ := wordSeed (fun d => if p d then 31 else 0) (List.finRange 15)

private theorem wordGet_and (x y : ℕ) (c : Cell) :
    wordGet (x &&& y) c=wordGet x c &&& wordGet y c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wordGet,show 32=2^5 by decide,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_mod_two_pow]
  cases decide (i<5) <;> simp

theorem wordMaskedSum_eq (x : ℕ) (p : Cell → Bool) (small : (∑ c : Cell, wordGet x c)<31) :
    wordSum (x &&& wordMask p)=∑ d : Cell, if p d then wordGet x d else 0 := by
  rw [wordSum_eq]
  have filters (d : Cell) : wordGet (x &&& wordMask p) d = if p d then wordGet x d else 0 := by
    rw [wordGet_and,wordMask,wordSeed_eq (by intro c; split <;> decide) _ (by simp)]
    split
    · exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=5) (Nat.mod_lt _ (by decide))
    · simp
  simp only [filters]
  apply Nat.mod_eq_of_lt
  apply lt_of_le_of_lt _ small
  exact sum_le_sum (fun d _ => by split <;> omega)
end PentagonGeneral

-- WordStrong

namespace PentagonGeneral
open Finset

set_option maxHeartbeats 1500000 in
inductive WordTerm
  | root (w : ℤ) (a : Cell)
  | flip (w : ℤ) (mask : ℕ)
  | high (w : ℤ) (d a : Cell) (t : ℕ)
  | low (w : ℤ) (d a : Cell) (t : ℕ)
  | link (w : ℤ) (a : Cell)

set_option maxHeartbeats 1500000 in
def wEval (x total : ℕ) : List WordTerm → ℤ
  | [] => 0
  | e::es =>
    (match e with
      | .root w a => w*((total*wordGet x a : ℕ) : ℤ)
      | .flip w k => w*((2*wordSum (x &&& k)-total : ℕ) : ℤ)
      | .high w d a t => if t ≤ wordGet x d then w*(wordGet x a : ℤ) else 0
      | .low w d a t => if wordGet x d ≤ t then w*(wordGet x a : ℤ) else 0
      | .link w a => w*(wordGet x a : ℤ)) + wEval x total es

set_option maxHeartbeats 1500000 in
private def wStep (s : Cell → ℕ) (c : Cell) (w : ℤ) (r : ProofRow) (next : List WordTerm) : List WordTerm := match r with
  | .rooted a => .root w a :: next
  | .flex p k => if maskColor k c then
      .flip w (wordMask (fun d => decide (maskColor p c=maskColor p d))) :: next else next
  | .hall a b d t =>
      let tail := if c=b then .low (-w) d a (s d-t) :: next else next
      if c=a then .high w d b t :: tail else tail
  | .link e rev neg => if c=qSource rev e then .link (sided neg w) (qTarget rev e) :: next else next
  | _ => next

set_option maxHeartbeats 1500000 in
def wCompile (s : Cell → ℕ) (c : Cell) : Certificate → List WordTerm
  | [] => []
  | (w,r)::L => wStep s c w r (wCompile s c L)

set_option maxHeartbeats 1500000 in
private theorem wStep_eq {s c x} (small : (∑ d, wordGet x d)<31) (w : ℤ) (r : ProofRow) (next : List WordTerm) :
    wEval x (wordSum x) (wStep s c w r next) =
      w*r.vc s c (wordGet x) + wEval x (wordSum x) next := by
  have ht : wordSum x = ∑ d, wordGet x d := by rw [wordSum_eq,Nat.mod_eq_of_lt small]
  cases r with
  | low | high | cut | bip | tri | triExtra => simp [wStep,ProofRow.vc]
  | rooted a => simp [wStep,wEval,ProofRow.vc,ht]
  | flex p k =>
    cases h : maskColor k c <;> simp [h,wStep,wEval,ProofRow.vc,ht,wordMaskedSum_eq _ _ small]
  | hall a b d t =>
    by_cases ha : c=a
    · subst c
      by_cases hh : a=b
      · subst b
        by_cases he : t ≤ wordGet x d <;> by_cases hl : wordGet x d ≤ s d - t <;>
          simp [wStep,wEval,ProofRow.vc,he,hl] <;> ring
      · by_cases he : t ≤ wordGet x d <;> by_cases hl : wordGet x d ≤ s d - t <;>
          simp [wStep,wEval,ProofRow.vc,he,hl,hh] <;> ring
    · by_cases hb : c=b
      · subst c
        by_cases he : t ≤ wordGet x d <;> by_cases hl : wordGet x d ≤ s d - t <;>
          simp [wStep,wEval,ProofRow.vc,he,hl,ha] <;> ring
      · simp [wStep,wEval,ProofRow.vc,ha,hb]
  | link e rev neg =>
    cases rev <;> cases neg <;>
      simp only [wStep,ProofRow.vc,qSource,qTarget,fastPair_eq,sourceCell,targetCell,
        sided,Bool.false_eq_true,if_true,if_false]
    all_goals split <;> simp [wEval]

set_option maxHeartbeats 1500000 in
theorem wCompile_eq {x s c} (small : (∑ d, wordGet x d)<31) (L : Certificate) :
    wEval x (wordSum x) (wCompile s c L) = vWeight L s c (wordGet x) := by
  induction L with
  | nil => rfl
  | cons zr rs ih =>
    rcases zr with ⟨w,r⟩
    rw [wCompile,wStep_eq small,ih]; rfl

set_option maxHeartbeats 1500000 in
def wordLocal (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  (List.finRange 15).all fun c => decide (s c=0) ||
    let prog := wCompile s c L
    let base := wordSeed (fun d => if quickFixed c d then s d else 0) (List.finRange 15)
    wordWalk s (fun x => decide (lo c ≤ wEval x (wordSum x) prog))
      ((List.finRange 15).filter fun d => quickVar c d && decide (0<s d)) base

set_option maxHeartbeats 1500000 in
theorem wordLocal_sound {s L lo} (bounds : (∑ d, s d)<31) (h : wordLocal s L lo=true)
    {c n} (active : s c≠0) (hn : allowedN s c n) : lo c ≤ vWeight L s c n := by
  have small (c' : Cell) : s c'<32 := by
    have hs : s c' ≤ ∑ d, s d := single_le_sum (fun d _ => Nat.zero_le (s d)) (mem_univ c')
    omega
  have row := List.all_eq_true.mp h c (by simp)
  simp only [active,decide_false,Bool.false_or,quickFixed_eq,quickVar_eq] at row
  have seed (d : Cell) : (if fixedEdge c d then s d else 0)<32 := by split <;> first | exact small _ | decide
  obtain ⟨z,hz,good⟩ := wordWalk_sound small (variableAxes s c) _ _ hn.1 (fun b outside => by
    rw [wordSeed_eq seed _ (by simp)]
    exact wordOutside hn outside) row
  have eq : wordGet z=n := funext hz
  have cap : (∑ d, wordGet z d)<31 := by rw [eq]; exact lt_of_le_of_lt (sum_le_sum (fun d _ => hn.1 d)) bounds
  have chk := of_decide_eq_true good
  simpa only [wCompile_eq cap,eq] using chk

set_option maxHeartbeats 1500000 in
def wordStrong (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) :=
  decide (sumC s<31) && decide (budget L s < sumE (qEdge s L) + sumC (fun c => (s c : ℤ)*lo c)) && wordLocal s L lo

set_option maxHeartbeats 1500000 in
theorem wordStrong_sound {s} (M : MassData s) (L : Certificate) (lo : Cell → ℤ)
    (ok : admissible L=true) (verified : wordStrong s L lo=true) : False := by
  simp only [wordStrong,Bool.and_eq_true,decide_eq_true_eq,sumC_spec,sumE_spec,qEdge_eq] at verified
  exact reject_local M L lo ok (fun x => wordLocal_sound verified.1.1 verified.2 (M.active x) (M.possible x)) verified.1.2
end PentagonGeneral

-- HallGroups

namespace PentagonGeneral
open Finset

inductive HallGuard
  | above (w : ℤ) (threshold : ℕ)
  | below (w : ℤ) (threshold : ℕ)
  | always (w : ℤ)

def HallGuard.atValue (v : ℕ) : HallGuard → ℤ
  | .above w t => if t ≤ v then w else 0
  | .below w t => if v ≤ t then w else 0
  | .always w => w

def guardedSum (v : ℕ) : List HallGuard → ℤ
  | [] => 0
  | h::hs => h.atValue v + guardedSum v hs

structure GuardGroup where
  d : Cell
  a : Cell
  guards : List HallGuard

def putGuard (d a : Cell) (h : HallGuard) : List GuardGroup → List GuardGroup
  | [] => [⟨d,a,[h]⟩]
  | g::gs => if g.d=d ∧ g.a=a then {g with guards:=h::g.guards}::gs else g::putGuard d a h gs

def evalGroups (x : ℕ) : List GuardGroup → ℤ
  | [] => 0
  | g::gs => guardedSum (wordGet x g.d) g.guards * (wordGet x g.a : ℤ) + evalGroups x gs

theorem putGuard_eq (x : ℕ) (d a : Cell) (h : HallGuard) (gs : List GuardGroup) :
    evalGroups x (putGuard d a h gs) = h.atValue (wordGet x d) * (wordGet x a : ℤ) + evalGroups x gs := by
  induction gs with
  | nil => simp [putGuard,evalGroups,guardedSum]
  | cons g gs ih =>
    by_cases he : g.d=d ∧ g.a=a
    · simp [putGuard,he,evalGroups,guardedSum,he.1,he.2,add_mul]; ring
    · simp [putGuard,he,evalGroups,ih]; ring

def plainWords (s : Cell → ℕ) (c : Cell) : List WordTerm → List WordTerm
  | [] => []
  | e::es =>
    let tail := plainWords s c es
    match e with
    | .high .. | .low .. => tail
    | .root _ a =>
        if decide (0<s a) && (quickFixed c a || quickVar c a) then e::tail else tail
    | _ => e::tail

def groupedWords : List WordTerm → List GuardGroup
  | [] => []
  | e::es => match e with
    | .high w d a t => putGuard d a (.above w t) (groupedWords es)
    | .low w d a t => putGuard d a (.below w t) (groupedWords es)
    | _ => groupedWords es

theorem groupWords_eq {x c s} (valid : allowedN s c (wordGet x)) (total : ℕ) (es : List WordTerm) :
    wEval x total (plainWords s c es) + evalGroups x (groupedWords es) = wEval x total es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | root w a =>
      simp only [plainWords,groupedWords]
      by_cases hp : (decide (0<s a) && (quickFixed c a || quickVar c a))=true
      · simp only [hp,if_true,wEval]; rw [add_assoc,ih]
      · have hz : wordGet x a=0 := by
          by_cases hs : 0<s a
          · simp [hs,quickFixed_eq,quickVar_eq] at hp
            exact valid.2.2 a hp.1 hp.2
          · have h := valid.1 a; omega
        simp [hp,hz,wEval,ih]
    | flip w k => simp only [plainWords,groupedWords,wEval,add_assoc,ih]
    | link w a => simp only [plainWords,groupedWords,wEval,add_assoc,ih]
    | high w d a t =>
      simp only [plainWords,groupedWords,putGuard_eq,HallGuard.atValue,wEval]
      by_cases ht : t ≤ wordGet x d <;> simp only [ht,if_true,if_false,zero_mul] <;> linarith
    | low w d a t =>
      simp only [plainWords,groupedWords,putGuard_eq,HallGuard.atValue,wEval]
      by_cases ht : wordGet x d ≤ t <;> simp only [ht,if_true,if_false,zero_mul] <;> linarith
end PentagonGeneral

-- GuardTable

namespace PentagonGeneral

/-- A finite table of signed integers packed into equal-width base-two digits. -/
structure GuardTable where
  width : ℕ
  packed : ℕ

private def guardEncode : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private def guardDecode (n : ℕ) : ℤ :=
  if n%2=0 then .ofNat (n/2) else .negSucc (n/2)

private theorem guard_decode_encode (z : ℤ) : guardDecode (guardEncode z)=z := by
  cases z <;> simp [guardEncode,guardDecode, Nat.mul_comm] <;> omega

private def guardMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (guardMax f n) (f (n+1))

private theorem guard_le_max (f : ℕ → ℕ) {n i : ℕ} (h : i≤n) : f i ≤ guardMax f n := by
  induction n with
  | zero =>
    have hi : i=0 := by omega
    subst i
    exact le_rfl
  | succ n ih =>
    by_cases hi : i=n+1
    · subst i; exact Nat.le_max_right _ _
    · exact (ih (by omega)).trans (Nat.le_max_left _ _)

private def guardPack (w : ℕ) (f : ℕ → ℕ) (offset : ℕ) : ℕ → ℕ
  | 0 => f offset
  | n+1 => f offset + ((guardPack w f (offset+1) n) <<< w)

private theorem guard_lookup (w : ℕ) (f : ℕ → ℕ) (n offset i : ℕ)
    (hi : i≤n) (small : ∀ j≤n, f (offset+j)<2^w) :
    ((guardPack w f offset n >>> (w*i)) % (1<<<w)) = f (offset+i) := by
  induction n generalizing offset i with
  | zero =>
    have he : i=0 := by omega
    subst i
    simpa [guardPack,Nat.shiftLeft_eq] using Nat.mod_eq_of_lt (small 0 (by omega))
  | succ n ih =>
    have h0 : f offset < 2^w := by simpa using small 0 (by omega)
    cases i with
    | zero => simp [guardPack,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (w*i) w, Nat.shiftRight_add]
      have drop : guardPack w f offset (n+1) >>> w = guardPack w f (offset+1) n := by
        simp only [guardPack,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h0,zero_add]
      rw [drop]
      have hs (j : ℕ) (hj : j≤n) : f (offset+1+j)<2^w := by
        simpa only [show offset+1+j=offset+(j+1) by omega] using small (j+1) (by omega)
      simpa only [show offset+1+i=offset+(i+1) by omega] using ih (offset+1) i (by omega) hs

def guardTable (n : ℕ) (f : ℕ→ℤ) : GuardTable :=
  let g := fun i => guardEncode (f i)
  let w := Nat.log2 (guardMax g n)+1
  ⟨w,guardPack w g 0 n⟩

def GuardTable.read (t : GuardTable) (i : ℕ) : ℤ :=
  guardDecode ((t.packed >>> (t.width*i)) % (1<<<t.width))

theorem guardTable_read {n : ℕ} {f : ℕ→ℤ} {i : ℕ} (hi : i≤n) :
    (guardTable n f).read i = f i := by
  let g := fun j => guardEncode (f j)
  have hb : guardMax g n < 2^(Nat.log2 (guardMax g n)+1) := by
    exact Nat.lt_log2_self
  have h (j : ℕ) (hj : j≤n) : g (0+j)<2^(Nat.log2 (guardMax g n)+1) := by
    simpa using (guard_le_max g hj).trans_lt hb
  unfold GuardTable.read guardTable
  dsimp only
  rw [guard_lookup _ _ _ _ _ hi h,zero_add,guard_decode_encode]

end PentagonGeneral

-- GroupedStar

namespace PentagonGeneral
open Finset

structure SmallGroup where
  d : Cell
  a : Cell
  table : GuardTable

def makeGroups (s : Cell → ℕ) : List GuardGroup → List SmallGroup
  | [] => []
  | g::gs => ⟨g.d,g.a,guardTable (s g.d) (fun i => guardedSum i g.guards)⟩ :: makeGroups s gs

def readGroups (x : ℕ) : List SmallGroup → ℤ
  | [] => 0
  | g::gs => g.table.read (wordGet x g.d) * (wordGet x g.a : ℤ) + readGroups x gs

theorem readGroups_eq {x} {s : Cell → ℕ} (bounded : ∀ d, wordGet x d ≤ s d) (gs : List GuardGroup) :
    readGroups x (makeGroups s gs)=evalGroups x gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [makeGroups,readGroups,evalGroups,guardTable_read (bounded g.d),ih]

def groupedLocal (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) : Bool :=
  (List.finRange 15).all fun c => decide (s c=0) ||
    let prog := wCompile s c L
    let simple := plainWords s c prog
    let grouped := makeGroups s (groupedWords prog)
    let base := wordSeed (fun d => if quickFixed c d then s d else 0) (List.finRange 15)
    wordWalk s (fun x => decide (lo c ≤ wEval x (wordSum x) simple + readGroups x grouped))
      ((List.finRange 15).filter fun d => quickVar c d && decide (0<s d)) base

theorem groupedLocal_sound {s L lo} (bounds : (∑ d, s d)<31) (h : groupedLocal s L lo=true)
    {c n} (active : s c≠0) (hn : allowedN s c n) : lo c ≤ vWeight L s c n := by
  have small (c' : Cell) : s c'<32 := by
    have hs : s c' ≤ ∑ d, s d := single_le_sum (fun d _ => Nat.zero_le (s d)) (mem_univ c'); omega
  have row := List.all_eq_true.mp h c (by simp)
  simp only [active,decide_false,Bool.false_or,quickFixed_eq,quickVar_eq] at row
  have seed (d : Cell) : (if fixedEdge c d then s d else 0)<32 := by split <;> first | exact small _ | decide
  obtain ⟨z,hz,good⟩ := wordWalk_sound small (variableAxes s c) _ _ hn.1 (fun b outside => by
    rw [wordSeed_eq seed _ (by simp)]
    exact wordOutside hn outside) row
  have eq : wordGet z=n := funext hz
  have cap : (∑ d, wordGet z d)<31 := by rw [eq]; exact lt_of_le_of_lt (sum_le_sum (fun d _ => hn.1 d)) bounds
  have valid : allowedN s c (wordGet z) := by rwa [eq]
  have chk := of_decide_eq_true good
  simpa only [readGroups_eq valid.1,groupWords_eq valid,wCompile_eq cap,eq] using chk

def liveEdge (s : Cell → ℕ) (L : Certificate) (e : EIx) : ℤ :=
  let p := fastPair e
  let cap := s p.1 * s p.2
  if cap=0 then 0 else
    let coeff := wsum L fun r => qec r s e
    if 30 ≤ e.val ∨ coeff<0 then coeff*(cap:ℤ) else 0

theorem liveEdge_eq (s L e) : liveEdge s L e=edgeLower s L e := by
  rw [←qEdge_eq]
  unfold liveEdge qEdge
  dsimp only
  split <;> rename_i h
  · simp [h]
  · rfl

def groupedStrong (s : Cell → ℕ) (L : Certificate) (lo : Cell → ℤ) :=
  decide (sumC s<31) && decide (budget L s < sumE (liveEdge s L) + sumC (fun c => (s c : ℤ)*lo c)) && groupedLocal s L lo

theorem groupedStrong_sound {s} (M : MassData s) (L : Certificate) (lo : Cell → ℤ)
    (ok : admissible L=true) (verified : groupedStrong s L lo=true) : False := by
  simp only [groupedStrong,Bool.and_eq_true,decide_eq_true_eq,sumC_spec,sumE_spec,liveEdge_eq] at verified
  exact reject_local M L lo ok (fun x => groupedLocal_sound verified.1.1 verified.2 (M.active x) (M.possible x)) verified.1.2
end PentagonGeneral

-- AdjDigits

namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical
private def digit (p k : ℕ) : ℕ := p / 32^k % 32

private theorem digit_succ (p x k : ℕ) (hx : x < 32) :
    digit (p*32+x) (k+1) = digit p k := by
  change ((p*32+x)/32^(k+1))%32 = (p/32^k)%32
  rw [pow_succ',←Nat.div_div_eq_div_mul,show (p*32+x)/32=p by omega]

private theorem digit_zero (p x : ℕ) (hx : x < 32) : digit (p*32+x) 0 = x := by
  change ((p*32+x)/32^0)%32=x
  rw [pow_zero,Nat.div_one,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod_of_dvd _ (dvd_refl _),Nat.mod_eq_of_lt hx]

private theorem digit_single (p : ℕ) (hp : p < 32) : digit p 0 = p := by
  simp [digit,Nat.mod_eq_of_lt hp]

def adjacentCode (t0 t1 c0 c1 c2 c3 c4 : ℕ) := ((((((t0*32+t1)*32+c0)*32+c1)*32+c2)*32+c3)*32+c4)
theorem read_adjacent_code {g : Vertex → Cell} {G v} (h : Cellulation G v g)
    (hz : ∀ i : Phase, i ≠ 0 → i ≠ 1 → cellSize g (excCell i) = 0) :
    cellSize g = packedSize (adjacentCode (cellSize g (excCell 0)) (cellSize g (excCell 1)) (cellSize g (coreCell 0)) (cellSize g (coreCell 1)) (cellSize g (coreCell 2)) (cellSize g (coreCell 3)) (cellSize g (coreCell 4))) := by
  have bound (a : Cell) : cellSize g a < 32 := by
    have h := Finset.card_le_univ (fiber g a)
    change (fiber g a).card < 32
    simp only [Fintype.card_fin] at h
    omega
  let t0 := (cellSize g (excCell 0))
  have ht0 : t0 < 32 := bound _
  let t1 := (cellSize g (excCell 1))
  have ht1 : t1 < 32 := bound _
  let c0 := (cellSize g (coreCell 0))
  have hc0 : c0 < 32 := bound _
  let c1 := (cellSize g (coreCell 1))
  have hc1 : c1 < 32 := bound _
  let c2 := (cellSize g (coreCell 2))
  have hc2 : c2 < 32 := bound _
  let c3 := (cellSize g (coreCell 3))
  have hc3 : c3 < 32 := bound _
  let c4 := (cellSize g (coreCell 4))
  have hc4 : c4 < 32 := bound _
  funext a
  fin_cases a
  · exact root_size h 0
  · exact root_size h 1
  · exact root_size h 2
  · exact root_size h 3
  · exact root_size h 4
  · change c0 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 4
    rw [adjacentCode, digit_succ _ _ 3 hc4, digit_succ _ _ 2 hc3, digit_succ _ _ 1 hc2, digit_succ _ _ 0 hc1, digit_zero _ _ hc0]
  · change c1 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 3
    rw [adjacentCode, digit_succ _ _ 2 hc4, digit_succ _ _ 1 hc3, digit_succ _ _ 0 hc2, digit_zero _ _ hc1]
  · change c2 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 2
    rw [adjacentCode, digit_succ _ _ 1 hc4, digit_succ _ _ 0 hc3, digit_zero _ _ hc2]
  · change c3 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 1
    rw [adjacentCode, digit_succ _ _ 0 hc4, digit_zero _ _ hc3]
  · change c4 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 0
    rw [adjacentCode, digit_zero _ _ hc4]
  · change t0 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 6
    rw [adjacentCode, digit_succ _ _ 5 hc4, digit_succ _ _ 4 hc3, digit_succ _ _ 3 hc2, digit_succ _ _ 2 hc1, digit_succ _ _ 1 hc0, digit_succ _ _ 0 ht1, digit_single _ ht0]
  · change t1 = digit (adjacentCode t0 t1 c0 c1 c2 c3 c4) 5
    rw [adjacentCode, digit_succ _ _ 4 hc4, digit_succ _ _ 3 hc3, digit_succ _ _ 2 hc2, digit_succ _ _ 1 hc1, digit_succ _ _ 0 hc0, digit_zero _ _ ht1]
  · exact hz 2 (by decide) (by decide)
  · exact hz 3 (by decide) (by decide)
  · exact hz 4 (by decide) (by decide)
end PentagonGeneral

-- AdjCount

namespace PentagonGeneral
open SimpleGraph Finset
open scoped Classical

theorem captured_pair {G v g} (h : Cellulation G v g)
    (hs : ∀ x, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1))
    (hb : (univ.filter fun x => ∃! i, G.Adj x (v i)).card ≤ 8) :
    (cellSize g (excCell 0)+cellSize g (excCell 1) ≤ 8) ∧
    ∀ i : Phase, i ≠ 0 → i ≠ 1 → cellSize g (excCell i) = 0 := by
  classical
  have u {x i} (hx : g x = excCell i) : ∃! j, G.Adj x (v j) := by
    apply unique_exc h x
    rw [hx]
    change 10 ≤ 10+i.val
    omega
  constructor
  · have hd : Disjoint (fiber g (excCell 0)) (fiber g (excCell 1)) := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      have e := (mem_fiber.mp h0).symm.trans (mem_fiber.mp h1)
      exact (by decide : excCell 0 ≠ excCell 1) e
    have sub : fiber g (excCell 0) ∪ fiber g (excCell 1) ⊆
        univ.filter (fun x => ∃! i, G.Adj x (v i)) := by
      intro x hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hx | hx <;> exact u (mem_fiber.mp hx)
    have bound := (card_le_card sub).trans hb
    rwa [card_union_of_disjoint hd] at bound
  · intro i h0 h1
    apply Finset.card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he := mem_fiber.mp hx
    have mask : ∀ j : Phase, cellMask (excCell j) = {j} := by decide +kernel
    rcases hs x (u he) with ha | ha
    · have x0 := (h.neighbors x 0).mp ha
      rw [he,mask,mem_singleton] at x0
      exact h0 x0.symm
    · have x1 := (h.neighbors x 1).mp ha
      rw [he,mask,mem_singleton] at x1
      exact h1 x1.symm

theorem pair_total {G v g} (h : Cellulation G v g)
    (hz : ∀ i : Phase, i ≠ 0 → i ≠ 1 → cellSize g (excCell i) = 0) :
    cellSize g (excCell 0)+cellSize g (excCell 1)+cellSize g (coreCell 0)+cellSize g (coreCell 1)+cellSize g (coreCell 2)+cellSize g (coreCell 3)+cellSize g (coreCell 4) = 20 := by
  have H := total_size g
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at H
  change cellSize g (rootCell 0) + (cellSize g (rootCell 1) + (cellSize g (rootCell 2) + (cellSize g (rootCell 3) + (cellSize g (rootCell 4) + (cellSize g (coreCell 0) + (cellSize g (coreCell 1) + (cellSize g (coreCell 2) + (cellSize g (coreCell 3) + (cellSize g (coreCell 4) + (cellSize g (excCell 0) + (cellSize g (excCell 1) + (cellSize g (excCell 2) + (cellSize g (excCell 3) + (cellSize g (excCell 4))))))))))))))) = 25 at H
  simp only [root_size h,hz 2 (by decide) (by decide), hz 3 (by decide) (by decide), hz 4 (by decide) (by decide)] at H
  omega

end PentagonGeneral

-- RangeOrient

namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical
/-- Index the five rotations first, then the five reflections. This map sends
a new phase index to its old index. -/
def dihedralIndex (d : Fin 10) (i : Phase) : Phase :=
  (⟨d.val % 5, by omega⟩ : Phase) + (if d.val < 5 then i else -i)

private def indexBack (d : Fin 10) (i : Phase) : Phase :=
  if d.val < 5 then i - (⟨d.val % 5, by omega⟩ : Phase) else (⟨d.val % 5, by omega⟩ : Phase) - i

private def relabel (d : Fin 10) (a : Cell) : Cell :=
  let i := indexBack d (anchor a)
  if a.val < 5 then rootCell i else if a.val < 10 then coreCell i else excCell i

private theorem relabel_facts : ∀ (d : Fin 10) (a : Cell) (i : Phase),
    (relabel d a = rootCell i ↔ a = rootCell (dihedralIndex d i)) ∧
    (relabel d a = coreCell i ↔ a = coreCell (dihedralIndex d i)) ∧
    (relabel d a = excCell i ↔ a = excCell (dihedralIndex d i)) ∧
    (i ∈ cellMask (relabel d a) ↔ dihedralIndex d i ∈ cellMask a) := by
  decide +kernel

private theorem recell {G v g} (h : Cellulation G v g) (d : Fin 10) :
    Cellulation G (v ∘ dihedralIndex d) (relabel d ∘ g) := by
  constructor
  · intro i x
    exact (relabel_facts d (g x) i).1.trans (h.root _ _)
  · intro x i
    exact (h.neighbors x _).trans (relabel_facts d (g x) i).2.2.2.symm

private theorem recell_size (g : Vertex → Cell) (d : Fin 10) (i : Phase) :
    cellSize (relabel d ∘ g) (coreCell i) = cellSize g (coreCell (dihedralIndex d i)) ∧
    cellSize (relabel d ∘ g) (excCell i) = cellSize g (excCell (dihedralIndex d i)) := by
  constructor
  · apply congrArg Finset.card; ext x
    simpa only [mem_fiber,Function.comp_apply] using (relabel_facts d (g x) i).2.1
  · apply congrArg Finset.card; ext x
    simpa only [mem_fiber,Function.comp_apply] using (relabel_facts d (g x) i).2.2.1


def coreScore (g : Vertex → Cell) :=
  cellSize g (coreCell 0)*32^4+cellSize g (coreCell 1)*32^3+
  cellSize g (coreCell 2)*32^2+cellSize g (coreCell 3)*32+cellSize g (coreCell 4)
def flippedScore (g : Vertex → Cell) :=
  cellSize g (coreCell 1)*32^4+cellSize g (coreCell 0)*32^3+
  cellSize g (coreCell 4)*32^2+cellSize g (coreCell 3)*32+cellSize g (coreCell 2)

theorem orient_pair_same {G v g} (h : Cellulation G v g)
    (ht : cellSize g (excCell 0) + cellSize g (excCell 1) ≤ 8)
    (hz : ∀ i : Phase, i ≠ 0 → i ≠ 1 → cellSize g (excCell i) = 0) :
    ∃ (v' : Phase → Vertex) (g' : Vertex → Cell), Cellulation G v' g' ∧
    cellSize g' (excCell 0)+cellSize g' (excCell 1) ≤ 8 ∧
    cellSize g' (excCell 0)+cellSize g' (excCell 1) = cellSize g (excCell 0)+cellSize g (excCell 1) ∧
    (∀ i : Phase, i ≠ 0 → i ≠ 1 → cellSize g' (excCell i) = 0) ∧
    cellSize g' (excCell 1) ≤ cellSize g' (excCell 0) ∧
    (cellSize g' (excCell 0) = cellSize g' (excCell 1) → coreScore g' ≤ flippedScore g') := by
  by_cases a : cellSize g (excCell 1) ≤ cellSize g (excCell 0) ∧
      (cellSize g (excCell 0) = cellSize g (excCell 1) → coreScore g ≤ flippedScore g)
  · exact ⟨v,g,h,ht,rfl,hz,a⟩
  · refine ⟨v ∘ dihedralIndex 6, relabel 6 ∘ g, recell h 6, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(recell_size _ _ _).2, (recell_size _ _ _).2]
      change cellSize g (excCell 1)+cellSize g (excCell 0) ≤ 8
      omega
    · rw [(recell_size _ _ _).2, (recell_size _ _ _).2]
      change cellSize g (excCell 1)+cellSize g (excCell 0) = cellSize g (excCell 0)+cellSize g (excCell 1)
      omega
    · intro i h0 h1
      rw [(recell_size _ _ _).2]
      apply hz
      · exact fun he => h1 ((by decide +kernel : ∀ j : Phase, dihedralIndex 6 j = 0 → j=1) i he)
      · exact fun he => h0 ((by decide +kernel : ∀ j : Phase, dihedralIndex 6 j = 1 → j=0) i he)
    · rw [(recell_size _ _ _).2,(recell_size _ _ _).2]
      change cellSize g (excCell 0) ≤ cellSize g (excCell 1)
      omega
    · simp only [coreScore,flippedScore,(recell_size _ _ _).1,(recell_size _ _ _).2]
      change cellSize g (excCell 1) = cellSize g (excCell 0) → flippedScore g ≤ coreScore g
      omega

end PentagonGeneral

-- RangeEasy

namespace PentagonGeneral
def eCount (key : ℕ) := packedSize key 10 + packedSize key 11
theorem noAdjacentMass_in
    (R : ℕ → Prop)
    (hard : ∀ i < 2945, R (eCount (hardKey i)) → MassData (packedSize (hardKey i)) → False)
    (t0 t1 c0 c1 c2 c3 c4 : ℕ) (hs : t0+t1+c0+c1+c2+c3+c4=20)
    (he : t0+t1≤8) (ho : t1≤t0)
    (hc : t0=t1 → c0*32^4+c1*32^3+c2*32^2+c3*32+c4 ≤ c1*32^4+c0*32^3+c4*32^2+c3*32+c2)
    (inside : R (eCount (adjacentCode t0 t1 c0 c1 c2 c3 c4))) :
    MassData (packedSize ((((((t0*32+t1)*32+c0)*32+c1)*32+c2)*32+c3)*32+c4)) → False := by
  intro M
  let v : AShape := ⟨t0,t1,c0,c1,c2,c3,c4⟩
  have total : v.t+v.u+v.a+v.b+v.c+v.d+v.e=20 := hs
  obtain ⟨w,hw⟩ := adjRun_sound _ v _ (adj_mem v total) (allAdjChecked t0 t1 c0 he ho (by omega))
  unfold adjCheck at hw
  split at hw
  · rename_i small
    exact adjCheapImpossible v total ⟨w,small⟩ (of_decide_eq_true hw) M
  · split at hw
    · exact (of_decide_eq_true hw) hc
    · obtain ⟨i,key⟩ := of_decide_eq_true hw
      apply hard (w-69) i
      · rw [key]; exact inside
      · rw [key]; exact M
end PentagonGeneral

-- RangeGraph

namespace PentagonGeneral
open Finset SimpleGraph
open scoped Classical

def AdjacentRange (R : ℕ → Prop) : Prop := ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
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
    (∀ x : Fin 25, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)) → R (univ.filter fun x : Fin 25 => ∃! i, G.Adj x (v i)).card →
    (∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then 1 else 0) ≤ (50:ℕ))



theorem twoCellCount {G v g} (h : Cellulation G v g)
    (hs : ∀ x, (∃! i, G.Adj x (v i)) → G.Adj x (v 0) ∨ G.Adj x (v 1)) :
    (univ.filter fun x : Vertex => ∃! i, G.Adj x (v i)).card =
      cellSize g (excCell 0)+cellSize g (excCell 1) := by
  classical
  have ids : ∀ (a : Cell) (i : Phase), i∈cellMask a → (∀ j, j∈cellMask a → j=i) →
      (0∈cellMask a ∨ 1∈cellMask a) → a=excCell 0 ∨ a=excCell 1 := by decide +kernel
  have dis : Disjoint (fiber g (excCell 0)) (fiber g (excCell 1)) := by
    apply Finset.disjoint_left.mpr
    intro x h0 h1
    exact (by decide : excCell 0 ≠ excCell 1) ((mem_fiber.mp h0).symm.trans (mem_fiber.mp h1))
  have eq : (univ.filter fun x : Vertex => ∃! i, G.Adj x (v i)) =
      fiber g (excCell 0) ∪ fiber g (excCell 1) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_fiber]
    constructor
    · intro unique
      have attached := hs x unique
      rcases unique with ⟨i,hi,only⟩
      apply ids _ i ((h.neighbors _ _).mp hi)
      · exact fun j hj => only j ((h.neighbors _ _).mpr hj)
      · exact attached.imp ((h.neighbors _ _).mp) ((h.neighbors _ _).mp)
    · intro he
      apply unique_exc h x
      rcases he with h0|h1
      · rw [h0]; decide
      · rw [h1]; decide
  rw [eq,card_union_of_disjoint dis]; rfl

theorem rangeCut (R : ℕ → Prop) (rb : ∀ n, R n → n≤8)
    (excluded : ∀ i < 2945, R (eCount (hardKey i)) → MassData (packedSize (hardKey i)) → False) :
    AdjacentRange R := by
  classical
  intro G tri
  dsimp only
  intro low high rooted bip _ v cyc dom supp inside
  obtain ⟨g,cells⟩ := classify G tri v cyc dom
  have inside0 := inside
  rw [twoCellCount cells supp] at inside0
  obtain ⟨sumT,zeros⟩ := captured_pair cells supp (rb _ inside)
  obtain ⟨v',g',cells',sumT',sumEq,zeros',order,tie⟩ := orient_pair_same cells sumT zeros
  by_contra hnocut
  have nocut (b : Vertex → Bool) : 50 < ∑ x, ∑ y, monoAt G b x y := by
    exact Nat.lt_of_not_ge fun h => hnocut ⟨b,h⟩
  let M := graphMassData (show RowAssumptions G v' g' from ⟨cells',tri,low,high,rooted,bip,nocut⟩)
  apply noAdjacentMass_in R excluded _ _ _ _ _ _ _ (pair_total cells' zeros') sumT' order tie
  · unfold eCount
    rw [← read_adjacent_code cells' zeros']
    change R (cellSize g' (excCell 0)+cellSize g' (excCell 1))
    rwa [sumEq]
  · rw [read_adjacent_code cells' zeros'] at M
    exact M
end PentagonGeneral

-- RangeCore

namespace PentagonGeneral
def bucket (b n : ℕ) : Bool := if b=0 then decide (n ≤ 6) else if b=1 then decide (n=7) else decide (n=8)

def hardBand (f : ℕ → Bool) (w b : ℕ) := (List.range w).all fun j => f (b*w+j)
theorem hardBand_at {f : ℕ → Bool} {w b j : ℕ} (h : hardBand f w b = true) (hj : j < w) : f (b*w+j)=true :=
  (List.all_eq_true.mp h) j (List.mem_range.mpr hj)

def hardRowCheck (j : ℕ) := decide (hardRow j).OK
def hardCoarseCheck (k : ℕ) := decide (coarseCount ≤ k) || ((hardCert k).all (fun w => coarseRow w.2) && freezeOK (frozenAt k) (hardCert k))
def hardResidual (i : ℕ) :=
  let k := hardRuleAt i
  let s := packedSize (hardKey i)
  if k<coarseCount then frozenTest (frozenAt k) s (hardCert k) else groupedStrong s (hardCert k) (hardFloor k)
def hardResidualStep (b i : ℕ) := decide (2945 ≤ i) || !(bucket b (eCount (hardKey i))) || hardResidual i

private theorem decode_good (rows : ∀ j <1024, (hardRow j).OK) (fuel x : ℕ) :
    admissible (hardDecode fuel x)=true := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    simp only [hardDecode]
    split
    · rfl
    · simp only [admissible,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨rows _ (Nat.mod_lt _ (by decide)),ih _⟩

theorem noHard_of_bands (bucketId : ℕ)
    (rowChecks : ∀ b < 64, hardBand hardRowCheck 16 b = true)
    (coarseChecks : ∀ b < 13, hardBand hardCoarseCheck 16 b = true)
    (caseChecks : ∀ b < 369, hardBand (hardResidualStep bucketId) 8 b = true)
    (i : ℕ) (hi : i<2945) (live : bucket bucketId (eCount (hardKey i))=true) (M : MassData (packedSize (hardKey i))) : False := by
  have hrows (j : ℕ) (hj : j<1024) : (hardRow j).OK := by
    have h := hardBand_at (rowChecks (j/16) (by omega)) (j:=j%16) (by omega)
    rw [show j/16*16+j%16=j by omega] at h
    exact of_decide_eq_true h
  have hcase := hardBand_at (caseChecks (i/8) (by omega)) (j:=i%8) (by omega)
  rw [show i/8*8+i%8=i by omega] at hcase
  have good : hardResidual i=true := by simpa [hardResidualStep,live,show ¬2945 ≤ i by omega] using hcase
  have adm : admissible (hardCert (hardRuleAt i))=true := decode_good hrows _ _
  unfold hardResidual at good
  dsimp only at good
  split at good
  next small =>
    have bound : hardRuleAt i <193 := small
    have hs := hardBand_at (coarseChecks ((hardRuleAt i)/16) (by omega)) (j:=(hardRuleAt i)%16) (by omega)
    rw [show hardRuleAt i/16*16+hardRuleAt i%16=hardRuleAt i by omega] at hs
    have hh : ¬coarseCount ≤ hardRuleAt i := by omega
    simp only [hardCoarseCheck,decide_eq_false_iff_not.mpr hh,Bool.false_or] at hs
    simp only [Bool.and_eq_true] at hs
    apply testCoarse_sound M _ adm hs.1
    simpa only [frozenTest_eq _ _ _ hs.2 hs.1] using good
  next _ => exact groupedStrong_sound M _ _ adm good
end PentagonGeneral

-- RangeCases0

namespace PentagonGeneral
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem hardFormats (b : ℕ) (h : b < 64) : hardBand hardRowCheck 16 b = true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem hardFormatsCoarse (b : ℕ) (h : b < 13) : hardBand hardCoarseCheck 16 b = true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand0 (b : ℕ) (lo : 0≤ b) (hi : b < 31) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand1 (b : ℕ) (lo : 31≤ b) (hi : b < 62) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand2 (b : ℕ) (lo : 62≤ b) (hi : b < 93) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand3 (b : ℕ) (lo : 93≤ b) (hi : b < 124) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand4 (b : ℕ) (lo : 124≤ b) (hi : b < 155) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand5 (b : ℕ) (lo : 155≤ b) (hi : b < 186) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand6 (b : ℕ) (lo : 186≤ b) (hi : b < 217) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand7 (b : ℕ) (lo : 217≤ b) (hi : b < 248) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand8 (b : ℕ) (lo : 248≤ b) (hi : b < 279) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand9 (b : ℕ) (lo : 279≤ b) (hi : b < 310) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand10 (b : ℕ) (lo : 310≤ b) (hi : b < 341) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hardResidualBand11 (b : ℕ) (lo : 341≤ b) (hi : b < 369) : hardBand (hardResidualStep 0) 8 b = true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem noHard (i : ℕ) (hi : i<2945) (live : bucket 0 (eCount (hardKey i))=true) (M : MassData (packedSize (hardKey i))) : False := by
  apply noHard_of_bands 0 hardFormats hardFormatsCoarse _ i hi live M
  intro b hb
  by_cases h0 : b < 31
  · exact hardResidualBand0 b (by omega) h0
  by_cases h1 : b < 62
  · exact hardResidualBand1 b (by omega) h1
  by_cases h2 : b < 93
  · exact hardResidualBand2 b (by omega) h2
  by_cases h3 : b < 124
  · exact hardResidualBand3 b (by omega) h3
  by_cases h4 : b < 155
  · exact hardResidualBand4 b (by omega) h4
  by_cases h5 : b < 186
  · exact hardResidualBand5 b (by omega) h5
  by_cases h6 : b < 217
  · exact hardResidualBand6 b (by omega) h6
  by_cases h7 : b < 248
  · exact hardResidualBand7 b (by omega) h7
  by_cases h8 : b < 279
  · exact hardResidualBand8 b (by omega) h8
  by_cases h9 : b < 310
  · exact hardResidualBand9 b (by omega) h9
  by_cases h10 : b < 341
  · exact hardResidualBand10 b (by omega) h10
  exact hardResidualBand11 b (by omega) hb
end PentagonGeneral

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  apply PentagonGeneral.rangeCut (fun n => n ≤ 6) (by intro n h; omega)
  intro i hi h M
  apply PentagonGeneral.noHard i hi _ M
  simpa [PentagonGeneral.bucket] using h
