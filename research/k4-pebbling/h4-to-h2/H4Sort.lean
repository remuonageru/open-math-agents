import H4Core

namespace PebbleH4

lemma Reordered.refl {R : Type*} (z : Board R) : Reordered z z := ⟨.refl _,rfl⟩
lemma Reordered.symm {R : Type*} {z w : Board R} (h : Reordered z w) : Reordered w z := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e.symm,by funext i; simp⟩
lemma Reordered.trans {R : Type*} {z w u : Board R} (h : Reordered z w) (g : Reordered w u) : Reordered z u := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  exact ⟨e.trans f,by rw [he,hf]; rfl⟩

def step (z : Board ℤ) (i j : Fin 4) : Board ℤ :=
  if z i ≤ z j then z else z ∘ Equiv.swap i j

def zsort (z : Board ℤ) : Board ℤ :=
  step (step (step (step (step z 0 1) 2 3) 0 2) 1 3) 1 2

def Sorted (c : Board ℤ) : Prop := c 0≤c 1 ∧ c 1≤c 2 ∧ c 2≤c 3

lemma reordered_step (z : Board ℤ) (i j : Fin 4) : Reordered (step z i j) z := by
  unfold step
  split
  · exact .refl _
  · exact ⟨_,rfl⟩

lemma reordered_sort (z : Board ℤ) : Reordered z (zsort z) := by
  apply Reordered.symm
  unfold zsort
  exact (reordered_step ..).trans ((reordered_step ..).trans ((reordered_step ..).trans ((reordered_step ..).trans (reordered_step ..))))

lemma step_left (z : Board ℤ) (i j : Fin 4) : step z i j i = min (z i) (z j) := by
  unfold step
  split <;> rename_i h
  · simp [min_eq_left h]
  · simp [min_eq_right (le_of_not_ge h)]
lemma step_right (z : Board ℤ) (i j : Fin 4) : step z i j j = max (z i) (z j) := by
  unfold step
  split <;> rename_i h
  · simp [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h)]
lemma step_ne (z : Board ℤ) (i j v : Fin 4) (hi : v≠i) (hj : v≠j) : step z i j v = z v := by
  unfold step
  split <;> simp [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma sorted_zsort (z : Board ℤ) : Sorted (zsort z) := by
  simp (disch := decide) only [Sorted,zsort,step_left,step_right,step_ne]
  omega

lemma reordered_lists {R : Type*} {z w : Board R} (h : Reordered z w) :
    ([z 0,z 1,z 2,z 3] : List R).Perm [w 0,w 1,w 2,w 3] := by
  obtain ⟨e,rfl⟩ := h
  have he : (List.ofFn fun i => w (e i)).Perm (List.ofFn w) := by
    exact Equiv.Perm.ofFn_comp_perm e w
  simpa [List.ofFn_succ] using he

lemma sorted_unique {s z : Board ℤ} (hs : Sorted s) (hz : Sorted z) (p : Reordered s z) : s=z := by
  have s' : ([s 0,s 1,s 2,s 3] : List ℤ).Pairwise (·≤·) := by
    simp [Sorted] at hs; simp; omega
  have z' : ([z 0,z 1,z 2,z 3] : List ℤ).Pairwise (·≤·) := by
    simp [Sorted] at hz; simp; omega
  have he := (reordered_lists p).eq_of_pairwise' s' z'
  simp only [List.cons.injEq] at he
  funext i; fin_cases i <;> simp_all

lemma allowed_iff_sorted (k : ℤ) (z : Board ℤ) :
    Allowed k z ↔ sortedCases k (zsort z 0) (zsort z 1) (zsort z 2) (zsort z 3) := by
  constructor
  · rintro ⟨a,b,c,d,ab,bc,cd,p,f⟩
    have h : zsort z = ![a,b,c,d] := sorted_unique (sorted_zsort _) (by simpa [Sorted] using And.intro ab (And.intro bc cd)) ((reordered_sort _).symm.trans p)
    simpa [h] using f
  · intro h
    let s := zsort z
    have he : s = ![s 0,s 1,s 2,s 3] := by ext i; fin_cases i <;> rfl
    obtain ⟨ab,bc,cd⟩ := sorted_zsort z
    exact ⟨s 0,s 1,s 2,s 3,ab,bc,cd,he ▸ reordered_sort z,h⟩

end PebbleH4
