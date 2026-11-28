import Statement

/-!
# Known-answer probes for `Statement.lean`

Each probe checks that a definition in `Statement.lean` gives the expected answer on a small case.
No `sorry`: every probe is proved.
-/

open MvPolynomial Statement

namespace Probes

/-! ### P1: `Computes` accepts an honest circuit -/

/-- The circuit `x₀, x₁, x₀·x₁, 3, x₀·x₁ + 3`. -/
noncomputable def circ1 : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => X 0
  | 1 => X 1
  | 2 => X 0 * X 1
  | 3 => C 3
  | _ => X 0 * X 1 + C 3

theorem P1 : Computes (X 0 * X 1 + C 3 : MvPolynomial (Fin 2) ℚ) 5 := by
  refine ⟨circ1, fun k hk => ?_, 4, by norm_num, rfl⟩
  interval_cases k
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨0, by norm_num, 1, by norm_num, rfl⟩))
  · exact Or.inr (Or.inl ⟨3, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨2, by norm_num, 3, by norm_num, rfl⟩))

/-! ### P2: zero gates compute nothing -/

theorem P2 : ¬ Computes (X 0 : MvPolynomial (Fin 1) ℚ) 0 := by
  rintro ⟨_, _, k, hk, _⟩
  exact Nat.not_lt_zero k hk

/-! ### P3: the 2 × 2 permanent -/

theorem P3 : perm ℚ 2 = X (0,0) * X (1,1) + X (1,0) * X (0,1) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [perm, hu, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]

/-! ### P4: the 2 × 2 Hamiltonian cycle polynomial -/

theorem P4 : hc ℚ 2 = X (0,1) * X (1,0) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : ¬ (1 : Equiv.Perm (Fin 2)).IsCycleOn Set.univ := by
    intro h
    have h01 := h.2 (Set.mem_univ (0 : Fin 2)) (Set.mem_univ 1)
    rw [Equiv.Perm.sameCycle_one] at h01
    exact absurd h01 (by decide)
  have h2 : (Equiv.swap (0 : Fin 2) 1).IsCycleOn Set.univ := by
    have hs : (Set.univ : Set (Fin 2)) = {0, 1} := by
      ext x; fin_cases x <;> simp
    rw [hs]
    exact Equiv.Perm.isCycleOn_swap (by decide)
  unfold hc
  rw [hu, Finset.filter_insert, if_neg h1, Finset.filter_singleton, if_pos h2, Finset.sum_singleton]
  simp [Fin.prod_univ_two]

/-! ### P5: the 3 × 3 Hamiltonian cycle polynomial is the two 3-cycles -/

/-- On a finite type, being one cycle through every point is a bounded search over powers. -/
lemma isCycleOn_univ_iff {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (N : ℕ)
    (hN : Fintype.card (Equiv.Perm α) ≤ N) :
    σ.IsCycleOn Set.univ ↔ ∀ x y : α, ∃ i : Fin N, (σ ^ (i : ℕ)) x = y := by
  constructor
  · intro h x y
    obtain ⟨i, hi, hxy⟩ := (h.2 (Set.mem_univ x) (Set.mem_univ y)).exists_pow_eq'
    have := orderOf_le_card_univ (x := σ)
    exact ⟨⟨i, by omega⟩, hxy⟩
  · intro h
    refine ⟨σ.bijective.bijOn_univ, fun x _ y _ => ?_⟩
    obtain ⟨i, hi⟩ := h x y
    exact ⟨i, by simpa [zpow_natCast] using hi⟩

theorem P5 : hc ℚ 3 = X (0,1) * X (1,2) * X (2,0) + X (0,2) * X (2,1) * X (1,0) := by
  classical
  have hN : Fintype.card (Equiv.Perm (Fin 3)) ≤ 6 := by
    simp [Fintype.card_perm, Nat.factorial]
  have hf : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ.IsCycleOn Set.univ)
      = {finRotate 3, (finRotate 3)⁻¹} := by
    ext σ
    rw [Finset.mem_filter, isCycleOn_univ_iff σ 6 hN]
    simp only [Finset.mem_univ, true_and]
    revert σ
    decide
  unfold hc
  rw [hf, Finset.sum_pair (by decide), Fin.prod_univ_three, Fin.prod_univ_three]
  rw [show finRotate 3 0 = 1 from by decide, show finRotate 3 1 = 2 from by decide,
    show finRotate 3 2 = 0 from by decide, show (finRotate 3)⁻¹ 0 = 2 from by decide,
    show (finRotate 3)⁻¹ 1 = 0 from by decide, show (finRotate 3)⁻¹ 2 = 1 from by decide]
  ring

/-! ### P6: `Beyond` is neither vacuous nor always true -/

/-- At `c = 1`, `m = 2` the bound `2 ^ (1 · (log₂ 2) ^ (1/3))` is exactly `2`. -/
lemma bound_two : ((2 : ℕ) : ℝ) ^ ((1 : ℝ) * Real.logb 2 (2 : ℕ) ^ (1 / 3 : ℝ)) = 2 := by
  simp [Real.logb_self_eq_one]

theorem P6a : ¬ Beyond 1 2 1 := by
  unfold Beyond
  rw [bound_two]
  norm_num

theorem P6b : Beyond 1 2 3 := by
  unfold Beyond
  rw [bound_two]
  norm_num

/-! ### P6c: the threshold is strict at a larger `m`: at `c = 1`, `m = 256` the bound is `256 ^ (8 ^ (1/3)) = 256 ^ 2 = 65536` -/

lemma logb_256 : Real.logb 2 ((256 : ℕ) : ℝ) = 8 := by
  rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ ((8 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
    Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num

lemma cuberoot_8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

lemma bound_256 :
    ((256 : ℕ) : ℝ) ^ ((1 : ℝ) * Real.logb 2 ((256 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = 65536 := by
  rw [logb_256, cuberoot_8, one_mul, Real.rpow_two]
  norm_num

theorem P6c : ¬ Beyond 1 256 65536 ∧ Beyond 1 256 65537 := by
  unfold Beyond
  rw [bound_256]
  norm_num

/-! ### P7: `Approximates` accepts an exact circuit -/

theorem P7 : Approximates (X 0 : MvPolynomial (Fin 1) ℚ) 1 := by
  refine ⟨X 0, ⟨fun _ => X 0, fun _ _ => Or.inl ⟨0, rfl⟩, 0, by norm_num, rfl⟩, fun d i _ => ?_⟩
  rw [coeff_X, coeff_X]
  split_ifs <;> simp_all

/-! ### P8: VP contains an easy family -/

theorem P8 : ({ vars := fun _ => Fin 1, poly := fun _ => X 0 } : Family ℚ) ∈ VP ℚ := by
  refine ⟨1, fun n => ⟨by simp, by simp [totalDegree_X], ?_⟩⟩
  exact ⟨fun _ => X 0, fun _ _ => Or.inl ⟨0, rfl⟩, 0, by omega, rfl⟩

end Probes

/-! ### Axiom audit of the probes themselves (no `sorryAx` may appear) -/
#print axioms Probes.P1
#print axioms Probes.P2
#print axioms Probes.P3
#print axioms Probes.P4
#print axioms Probes.P5
#print axioms Probes.P6a
#print axioms Probes.P6b
#print axioms Probes.P6c
#print axioms Probes.P7
#print axioms Probes.P8
