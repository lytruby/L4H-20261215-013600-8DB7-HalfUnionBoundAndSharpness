import Target

theorem e8db7_bound (n : ℕ) (F : Family n) (hF : unionDeficitAtLeast F 2 1) :
    2 * F.card ≤ 2 ^ n := by
  have hdisj : Disjoint F (F.image compl) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp hA'
    subst hBA
    have h := hF ![Bᶜ, B] (by rw [Fin.forall_fin_two]; exact ⟨hA, hB⟩)
    have hU : Finset.univ.biUnion ![Bᶜ, B] = Finset.univ := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_compl, iff_true]
      exact (em' (y ∈ B))
    rw [hU, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hcard : (F.image compl).card = F.card :=
    Finset.card_image_of_injective _ compl_injective
  have h := Finset.card_le_univ (F ∪ F.image compl)
  rw [Finset.card_union_of_disjoint hdisj, hcard, Fintype.card_finset, Fintype.card_fin] at h
  omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n _ F hF => e8db7_bound n F hF, ?_⟩
  intro n r hn hr x
  dsimp only
  refine ⟨?_, ?_⟩
  · intro A hA
    have hsub : Finset.univ.biUnion A ⊆ Finset.univ.erase x :=
      Finset.biUnion_subset.mpr (fun i _ => Finset.mem_powerset.mp (hA i))
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin] at h
    omega
  · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
