import TwoScaleMaximum

namespace ErdosSzekeresProducts

open scoped BigOperators

def twoScaleExponents (r s q : ℕ) (i : Fin (r+s)) : ℕ :=
  if i.val < r then q else 2 * q

theorem twoScale_product (r s q : ℕ) (z : ℂ) :
    (∏ i, (1-z ^ twoScaleExponents r s q i)) =
      (1-z^q)^r * (1-(z^q)^2)^s := by
  rw [Fin.prod_univ_add]
  have first (i : Fin r) : twoScaleExponents r s q (Fin.castAdd s i) = q :=
    ite_eq_left i.isLt
  have second (i : Fin s) : twoScaleExponents r s q (Fin.natAdd r i) = q * 2 := by
    unfold twoScaleExponents
    have bound : ¬ (Fin.natAdd r i).val < r := by simp
    rw [ite_eq_right bound, Nat.mul_comm]
  simp [first, second, pow_mul]

theorem circle_pair_squares (w : ℂ) (unit : ‖w‖ = 1) :
    ‖1-w‖^2 + ‖1+w‖^2 = 4 := by
  have coords : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, unit, one_pow]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, zero_add, zero_sub]
  nlinarith only [coords]

theorem twoScale_norm_squared {w : ℂ} (unit : ‖w‖=1) (r s : ℕ) :
    let x := ‖1-w‖^2 / 4
    ‖(1-w)^r * (1-w^2)^s‖^2 =
      (4 : ℝ)^r * 16^s * (x^(r+s) * (1-x)^s) := by
  let x := ‖1-w‖^2 / 4
  change ‖(1-w)^r * (1-w^2)^s‖^2 =
      (4 : ℝ)^r * 16^s * (x^(r+s) * (1-x)^s)
  have a : ‖1-w‖^2 = 4*x := by dsimp [x]; ring
  have b : ‖1+w‖^2 = 4*(1-x) := by
    nlinarith only [circle_pair_squares w unit, a]
  have split : (1-w^2 : ℂ) = (1-w)*(1+w) := by ring
  have cc : ‖1-w^2‖^2 = 16*(x*(1-x)) := by
    rw [split, norm_mul, mul_pow, a, b]
    ring
  calc
    _ = (‖1-w‖^2)^r * (‖1-w^2‖^2)^s := by
      simp only [norm_mul, norm_pow, mul_pow, ← pow_mul]
      rw [Nat.mul_comm r 2, Nat.mul_comm s 2]
    _ = _ := by rw [a, cc, mul_pow, mul_pow, mul_pow, pow_add]; ring

theorem circle_coordinate_attains (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ w : ℂ, ‖w‖=1 ∧ ‖1-w‖^2/4=x := by
  let w : ℂ := ⟨1-2*x,2*Real.sqrt (x*(1-x))⟩
  have sq : Real.sqrt (x*(1-x))^2 = x*(1-x) :=
    Real.sq_sqrt (mul_nonneg hx (sub_nonneg.mpr hx'))
  have n : Complex.normSq w = 1 := by
    change (1-2*x)*(1-2*x)+(2*Real.sqrt (x*(1-x)))*(2*Real.sqrt (x*(1-x)))=1
    nlinarith only [sq]
  have d : Complex.normSq (1-w) = 4*x := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub, w]
    nlinarith only [sq]
  rw [Complex.normSq_eq_norm_sq] at n d
  exact ⟨w, (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by simpa using n), by linarith⟩

/-- Exact circle maximum for repeated copies of one exponent and its double. -/
theorem exact_two_scale (r s q : ℕ) (hs : 0 < s) (hq : 0 < q) :
    let u : ℝ := ((r+s : ℕ) : ℝ) / (r + 2*s)
    let v : ℝ := (s : ℝ) / (r + 2*s)
    erdosSzekeresProductMax (twoScaleExponents r s q) =
      Real.sqrt ((4 : ℝ)^r * 16^s * (u^(r+s) * v^s)) := by
  let u : ℝ := ((r+s : ℕ) : ℝ) / (r + 2*s)
  let v : ℝ := (s : ℝ) / (r + 2*s)
  let optimum := (4 : ℝ)^r * 16^s * (u^(r+s) * v^s)
  have denominator : 0 < (r : ℝ) + 2*s := by positivity
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have uv : 1-u = v := by
    dsimp [u, v]
    push_cast
    field_simp
    ring
  have hopt : 0 ≤ optimum := by positivity
  have optimumSq : Real.sqrt optimum ^ 2 = optimum := Real.sq_sqrt hopt
  obtain ⟨w, wUnit, coordinate⟩ := circle_coordinate_attains u hu (by linarith)
  obtain ⟨z, zPower⟩ := IsAlgClosed.exists_pow_nat_eq w hq
  have zUnit : ‖z‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hq.ne').mp
    rw [← norm_pow, zPower, wUnit, one_pow]
  have witnessValue : ‖∏ i, (1-z ^ twoScaleExponents r s q i)‖ = Real.sqrt optimum := by
    rw [twoScale_product, zPower]
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [twoScale_norm_squared wUnit, coordinate, uv, optimumSq]
  have upper (zz : ℂ) (unit : ‖zz‖=1) :
      ‖∏ i, (1-zz ^ twoScaleExponents r s q i)‖ ≤ Real.sqrt optimum := by
    rw [twoScale_product]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    have wunit : ‖zz^q‖=1 := by simp [norm_pow, unit]
    rw [twoScale_norm_squared wunit, optimumSq]
    let x := ‖1-zz^q‖^2/4
    have hx : 0 ≤ x := by positivity
    have hx' : x ≤ 1 := by
      have sum := circle_pair_squares (zz^q) wunit
      have sq : 0 ≤ ‖1+zz^q‖^2 := by positivity
      dsimp [x]
      linarith only [sum,sq]
    have h := power_product_max (p := r+s) (q := s) (by omega) hs hx hx'
    push_cast at h
    have denominatorEq : (r : ℝ) + s + s = (r : ℝ) + 2*s := by ring
    have maximizes : x^(r+s) * (1-x)^s ≤ u^(r+s) * v^s := by
      simpa only [u, v, Nat.cast_add, denominatorEq] using h
    exact mul_le_mul_of_nonneg_left maximizes (by positivity)
  let S := {value : ℝ | ∃ zz : ℂ, ‖zz‖=1 ∧
    value=‖∏ i, (1-zz ^ twoScaleExponents r s q i)‖}
  have mem : Real.sqrt optimum ∈ S := ⟨z,zUnit,witnessValue.symm⟩
  have all : ∀ x ∈ S, x ≤ Real.sqrt optimum := by
    rintro _ ⟨zz, unit, rfl⟩
    exact upper zz unit
  change sSup S = Real.sqrt optimum
  exact le_antisymm (csSup_le ⟨_,mem⟩ all) (le_csSup ⟨_,all⟩ mem)

end ErdosSzekeresProducts

#print axioms ErdosSzekeresProducts.exact_two_scale
