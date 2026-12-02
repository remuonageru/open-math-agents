import H4Sort

namespace PebbleH4

lemma allowed_reordered {k : ℤ} {z w : Board ℤ} (h : Reordered z w) (ha : Allowed k w) : Allowed k z := by
  obtain ⟨a,b,c,d,ab,bc,cd,hs,ok⟩ := ha
  exact ⟨a,b,c,d,ab,bc,cd,h.trans hs,ok⟩

lemma zmove_comp (k : ℤ) (w : Board ℤ) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    zmove k (w ∘ e) i j = zmove k w (e i) (e j) ∘ e := by
  ext v; simp [zmove,Equiv.apply_eq_iff_eq]

lemma zsafe_reordered {k : ℤ} {z w : Board ℤ} (h : Reordered z w) (hw : ZSafe k w) : ZSafe k z := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨i,j,ij,legal,safe⟩ := hw
  refine ⟨e.symm i,e.symm j,fun he => ij (e.symm.injective he),by simpa,?_⟩
  intro u v uv leg allow
  rw [zmove_comp] at leg allow
  simp only [Equiv.apply_symm_apply,Function.comp_apply] at leg allow
  rw [zmove_comp] at allow
  exact safe (e u) (e v) (fun g => uv (e.injective g)) leg (allowed_reordered (Reordered.symm ⟨e,rfl⟩) allow)

end PebbleH4
