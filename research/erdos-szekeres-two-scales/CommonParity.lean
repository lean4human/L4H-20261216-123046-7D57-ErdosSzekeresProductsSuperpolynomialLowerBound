import Target

open scoped BigOperators

namespace ErdosSzekeresProducts

theorem upper_on_circle {n : ℕ} (a : Fin n → ℕ) (z : ℂ) (unit : ‖z‖ = 1) :
    ‖∏ i : Fin n, (1 - z ^ (a i))‖ ≤ (2 : ℝ) ^ n := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : Fin n, (2 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖z ^ (a i)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow, unit, one_add_one_eq_two]
    _ = _ := by simp

theorem exact_common_odd_ratio {n : ℕ} (a b : Fin n → ℕ) (q : ℕ) (positive : 0 < q)
    (scale : ∀ i, a i = q * b i) (odd : ∀ i, Odd (b i)) :
    erdosSzekeresProductMax a = (2 : ℝ) ^ n := by
  obtain ⟨z, root⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) positive
  have unit : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one positive.ne').mp
    rw [← norm_pow, root, norm_neg, norm_one, one_pow]
  have power (i : Fin n) : z ^ a i = -1 := by
    rw [scale i, pow_mul, root, (odd i).neg_one_pow]
  have exactValue : ‖∏ i : Fin n, (1 - z ^ (a i))‖ = (2 : ℝ) ^ n := by
    simp only [power, norm_prod]
    have twoNorm : ‖(1 : ℂ) - -1‖ = (2 : ℝ) := by norm_num [sub_neg_eq_add, ← Nat.cast_ofNat]
    simp only [twoNorm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold erdosSzekeresProductMax
  have entry : (2 : ℝ) ^ n ∈ {r : ℝ | ∃ w : ℂ, ‖w‖ = 1 ∧
      r = ‖∏ i : Fin n, (1 - w ^ (a i))‖} := ⟨z, unit, exactValue.symm⟩
  have upper : ∀ r ∈ {r : ℝ | ∃ w : ℂ, ‖w‖ = 1 ∧
      r = ‖∏ i : Fin n, (1 - w ^ (a i))‖}, r ≤ (2 : ℝ) ^ n := by
    rintro r ⟨w, isUnit, rfl⟩
    exact upper_on_circle a w isUnit
  exact le_antisymm (csSup_le ⟨_, entry⟩ upper) (le_csSup ⟨_, upper⟩ entry)

end ErdosSzekeresProducts

#print axioms ErdosSzekeresProducts.exact_common_odd_ratio
