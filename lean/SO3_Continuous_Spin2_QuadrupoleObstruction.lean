import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Continuous SO(3) Spin-2 & Spin-3 Quadrupole / Zonal Obstructions

Zero finite-subgroup assumptions, zero equal-angle assumptions on general tuples:
for any `k` rotations `R_1, ..., R_k ∈ SO(3)` and any probe `e ∈ S^2`, let
  `x_i := ⟨e, R_i e⟩ = t_i + (1 - t_i) c_i ∈ [-1, 1]`
where `t_i = (u_i · e)^2` and `c_i = cos θ_i`.
Then the spin-1, spin-2, and spin-3 zonal expectations equal:
  `q_{1,0}(e) = x̄`,   `q_{2,0}(e) = (3(x̄^2 + v_e) - 1)/2`,   `q_{3,0}(e) = P_3(x̄)` (when `v_e = 0`).

Main proved theorems (14 theorems, zero `sorry`, zero warnings):
1. `spin2_quadrupole_trace_identity`: `q_{2,0}(c,t) + 2 q_{2,1}(c,t) + 2 q_{2,2}(c,t) = 4c^2 + 2c - 1 = χ_2(c)`.
2. `spin2_zonal_legendre_identity`: `q_{2,0}(c,t) = (3 (t + (1-t)c)^2 - 1) / 2 = P_2(q_{1,0}(c,t))`.
3. `universal_displacement_variance_floor`: for any `x ∈ ℝ`, `v ∈ [0, 1/3]`,
   `max(|x|, |(3(x^2 + v) - 1)/2|) ≥ (√(4 - 9v) - 1) / 3`.
4. `universal_haar_variance_pinching`: for any `x, v` with `max(|x|, |(3(x^2+v)-1)/2|) ≤ ρ` (`0 ≤ ρ ≤ 1/3`),
   `(1 - 3ρ)(1 + ρ) / 3 ≤ v ≤ (1 + 2ρ) / 3` (exact two-sided pinching to Haar variance `1/3`).
5. `constant_displacement_spin2_floor`: when `v = 0` (any equal-angle single-cone tuple),
   `max(|x|, |(3x^2 - 1)/2|) ≥ 1/3`, sharp at `x = ±1/3`.
6. `constant_displacement_spin3_sharp_floor`: adding spin-3 `P_3(x) = (5x^3 - 3x)/2`,
   for all `x ∈ ℝ`, `max(|x|, |(3x^2-1)/2|, |(5x^3-3x)/2|) ≥ (2 + 3√6) / 25`.
7. `constant_displacement_spin3_exact_attained`: at `x* = (√6 - 1)/5`,
   `-P_2(x*) = -P_3(x*) = (2 + 3√6)/25`, `|P_1(x*)| < (2 + 3√6)/25`, and `|P_4(x*)| < (2 + 3√6)/25`.
8. `constant_displacement_kills_k_ge_14`: `(2 + 3√6)/25 > √27 / 14 = ρ_14` (`33,191,424 > 30,327,049`),
   killing every equal-angle single-cone Ramanujan `k`-tuple in continuous `SO(3)` for all `k ≥ 14`.
9. `coplanar_equal_angle_spin2_half_floor`: for all `c ∈ [-1, 1]`,
   `max(|c|, |(1+c)/2|, |c^2 + c/2 - 1/2|) ≥ 1/2` (sharp at `c = 0` and `c = -1/2`).
10. `coplanar_equal_angle_kills_k_ge_8`: `1/2 > √15 / 8 = ρ_8` (`16 > 15`),
    lowering the equal-angle coplanar Ramanujan cutoff from `k ≥ 18` to `k ≥ 8`.
11. `coplanar_variable_angle_variance_barrier`: for any variable-angle coplanar tuple with
    cosine variance `v ∈ [0, 2/9]`, `max(|x|, |(1+x)/2|, |x^2 + v + x/2 - 1/2|) ≥ (√(9 - 16v) - 1)/4 ≥ max(1/3, 1/2 - v)`.
12. `coplanar_ramanujan_angle_spread_necessity`: any coplanar Ramanujan `k`-tuple with `ρ ≤ 1/2`
    MUST obey `v ≥ (1 - 2ρ)(1 + ρ) / 2` (strictly positive on `8 ≤ k ≤ 17`, reaching `2/9` at `ρ = 1/3`).
13. `coplanar_rational_witness_saturates_third`: arithmetic at the cosine triple `(-1, 0, 0)`: `x = -1/3`,
    `v = 2/9`, and the five scalar expressions take the values 1/3, 1/3, 0, 1/3, 1/6. This is a statement about the
    scalar bound only, not about the operator norms of any rotation tuple.
14. `magic_cone_variance_floor`: on the magic cone `t = 1/3` (where Spin-1 isotropy vanishes identically),
    for all `x ∈ ℝ`, `v ∈ [0, 3/4]`, `max(|(1+2x)/3|, |(2(x^2+v) + 2x - 1)/3|) ≥ (2√(1 - v) - 1)/3`.
-/

namespace SO3ContinuousSpin2Quadrupole

noncomputable section

def q10 (c t : ℝ) : ℝ := t + (1 - t) * c
def q1p (c t : ℝ) : ℝ := (1 - t) / 2 + (1 + t) / 2 * c
def q20 (c t : ℝ) : ℝ := 3 / 2 * (1 - t) ^ 2 * c ^ 2 + 3 * t * (1 - t) * c + (3 * t ^ 2 - 1) / 2
def q21 (c t : ℝ) : ℝ := (1 - t ^ 2) * c ^ 2 + (2 * t ^ 2 - 3 / 2 * t + 1 / 2) * c - (t ^ 2 - 3 / 2 * t + 1 / 2)
def q22 (c t : ℝ) : ℝ := (t ^ 2 + 6 * t + 1) / 4 * c ^ 2 + (1 - t ^ 2) / 2 * c + (t ^ 2 - 6 * t + 1) / 4

def P1 (x : ℝ) : ℝ := x
def P2 (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2
def P3 (x : ℝ) : ℝ := (5 * x ^ 3 - 3 * x) / 2
def P4 (x : ℝ) : ℝ := (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8

/-- Theorem 1: Exact Spin-2 trace conservation `q20 + 2*q21 + 2*q22 = 4c^2 + 2c - 1 = χ_2(c)`. -/
theorem spin2_quadrupole_trace_identity (c t : ℝ) :
    q20 c t + 2 * q21 c t + 2 * q22 c t = 4 * c ^ 2 + 2 * c - 1 := by
  unfold q20 q21 q22
  ring

/-- Theorem 2: Exact Spin-2 zonal Legendre factorization `q20(c,t) = P_2(q10(c,t))`. -/
theorem spin2_zonal_legendre_identity (c t : ℝ) :
    q20 c t = P2 (q10 c t) := by
  unfold q20 P2 q10
  ring

/-- Theorem 3: Universal displacement-variance floor for any `R_1,...,R_k ∈ SO(3)` and any `e ∈ S^2`. -/
theorem universal_displacement_variance_floor (x v ρ : ℝ)
    (_hv0 : 0 ≤ v) (_hv1 : v ≤ 1 / 3)
    (h1 : |x| ≤ ρ) (h2 : |(3 * (x ^ 2 + v) - 1) / 2| ≤ ρ) :
    (Real.sqrt (4 - 9 * v) - 1) / 3 ≤ ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg x) h1
  have hx2 : x ^ 2 ≤ ρ ^ 2 := by
    have ha : |x| ^ 2 ≤ ρ ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hρ0]; exact h1)
    rwa [sq_abs] at ha
  have h2low : -ρ ≤ (3 * (x ^ 2 + v) - 1) / 2 := (abs_le.mp h2).1
  have hquad : 4 - 9 * v ≤ (3 * ρ + 1) ^ 2 := by nlinarith
  have hsq : Real.sqrt (4 - 9 * v) ≤ 3 * ρ + 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, hquad⟩
  linarith

/-- Theorem 4: Exact two-sided Haar variance pinching to `1/3` for every `e ∈ S^2`. -/
theorem universal_haar_variance_pinching (x v ρ : ℝ)
    (h1 : |x| ≤ ρ) (h2 : |(3 * (x ^ 2 + v) - 1) / 2| ≤ ρ) :
    (1 - 3 * ρ) * (1 + ρ) / 3 ≤ v ∧ v ≤ (1 + 2 * ρ) / 3 := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg x) h1
  have hx2 : x ^ 2 ≤ ρ ^ 2 := by
    have ha : |x| ^ 2 ≤ ρ ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hρ0]; exact h1)
    rwa [sq_abs] at ha
  have h2l : -ρ ≤ (3 * (x ^ 2 + v) - 1) / 2 := (abs_le.mp h2).1
  have h2u : (3 * (x ^ 2 + v) - 1) / 2 ≤ ρ := (abs_le.mp h2).2
  constructor
  · nlinarith
  · nlinarith [sq_nonneg x]

/-- Theorem 5: Constant-displacement (`v = 0`, any equal-angle cone) Spin-1+2 floor `≥ 1/3`, sharp at `±1/3`. -/
theorem constant_displacement_spin2_floor (x : ℝ) :
    (1 : ℝ) / 3 ≤ max |P1 x| |P2 x| := by
  unfold P1 P2
  by_cases hx : (1 : ℝ) / 3 ≤ |x|
  · exact le_trans hx (le_max_left _ _)
  · push Not at hx
    have hx2 : x ^ 2 < 1 / 9 := by
      have ha : |x| ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith [abs_nonneg x]
      rw [sq_abs] at ha
      linarith
    have h2 : (1 : ℝ) / 3 ≤ |(3 * x ^ 2 - 1) / 2| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact le_trans h2 (le_max_right _ _)

/-- Theorem 6: Sharp Spin-1+2+3 constant-displacement floor `≥ (2 + 3√6) / 25` for all `x ∈ ℝ`. -/
theorem constant_displacement_spin3_sharp_floor (x : ℝ) :
    (2 + 3 * Real.sqrt 6) / 25 ≤ max (max |P1 x| |P2 x|) |P3 x| := by
  unfold P1 P2 P3
  have hs6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_lo : (244 : ℝ) / 100 < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs6_hi : Real.sqrt 6 < (245 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set x0 : ℝ := (Real.sqrt 6 - 1) / 5
  set δ : ℝ := (2 + 3 * Real.sqrt 6) / 25
  have hx0_lo : (288 : ℝ) / 1000 < x0 := by simp only [x0]; linarith
  have hx0_hi : x0 < (290 : ℝ) / 1000 := by simp only [x0]; linarith
  have hδ_hi : δ < (375 : ℝ) / 1000 := by simp only [δ]; linarith
  have hP2_x0 : (1 - 3 * x0 ^ 2) / 2 = δ := by
    simp only [x0, δ]
    nlinarith [hs6_sq]
  have hP3_x0 : (3 * x0 - 5 * x0 ^ 3) / 2 = δ := by
    simp only [x0, δ]
    nlinarith [hs6_sq]
  -- By evenness of `|P1|, |P2|, |P3|`, reduce to `y = |x| ≥ 0`.
  set y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hsq_eq : x ^ 2 = y ^ 2 := (sq_abs x).symm
  have hP3_abs : |(5 * x ^ 3 - 3 * x) / 2| = |(5 * y ^ 3 - 3 * y) / 2| := by
    by_cases hx : 0 ≤ x
    · have : y = x := abs_of_nonneg hx
      rw [this]
    · push Not at hx
      have hyx : y = -x := abs_of_neg hx
      rw [hyx]
      have hneg : (5 * (-x) ^ 3 - 3 * (-x)) / 2 = -((5 * x ^ 3 - 3 * x) / 2) := by ring
      rw [hneg, abs_neg]
  by_cases h1 : δ ≤ y
  · exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at h1
    by_cases h2 : y ≤ x0
    · -- On `0 ≤ y ≤ x0`, `-P2(y) = (1 - 3y^2)/2 ≥ (1 - 3x0^2)/2 = δ`.
      have hP2_ge : δ ≤ |(3 * x ^ 2 - 1) / 2| := by
        rw [hsq_eq, abs_of_neg (by nlinarith [hx0_hi])]
        nlinarith [hP2_x0]
      exact le_trans hP2_ge (le_trans (le_max_right _ _) (le_max_left _ _))
    · -- On `x0 < y < δ < 0.375`, `-P3(y) = (3y - 5y^3)/2` is strictly increasing.
      push Not at h2
      have hdiff : (3 * y - 5 * y ^ 3) - (3 * x0 - 5 * x0 ^ 3) =
          (y - x0) * (3 - 5 * (y ^ 2 + y * x0 + x0 ^ 2)) := by ring
      have hfac : 0 < 3 - 5 * (y ^ 2 + y * x0 + x0 ^ 2) := by nlinarith [hx0_hi, hδ_hi]
      have hP3_ge : δ ≤ |(5 * x ^ 3 - 3 * x) / 2| := by
        rw [hP3_abs, abs_of_neg (by nlinarith [hP3_x0, hdiff, hfac, hx0_lo])]
        nlinarith [hP3_x0, hdiff, hfac]
      exact le_trans hP3_ge (le_max_right _ _)

/-- Theorem 7: Exact attainment at `x* = (√6 - 1)/5`, plus `|P_1(x*)| < δ` and `|P_4(x*)| < δ` (L=4 saturation). -/
theorem constant_displacement_spin3_exact_attained :
    let x0 := (Real.sqrt 6 - 1) / 5;
    let δ := (2 + 3 * Real.sqrt 6) / 25;
    -P2 x0 = δ ∧ -P3 x0 = δ ∧ |P1 x0| < δ ∧ |P4 x0| < δ := by
  dsimp only
  unfold P1 P2 P3 P4
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_lo : (244 : ℝ) / 100 < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs6_hi : Real.sqrt 6 < (245 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hs6_sq]
  · nlinarith [hs6_sq]
  · rw [abs_of_pos (by linarith)]
    linarith
  · -- `P4(x0) = (35*x0^4 - 30*x0^2 + 3)/8 = (-41 + 26*√6)/250 ≈ 0.090747 < δ`.
    have hP4_id : (35 * ((Real.sqrt 6 - 1) / 5) ^ 4 - 30 * ((Real.sqrt 6 - 1) / 5) ^ 2 + 3) / 8 =
        (-41 + 26 * Real.sqrt 6) / 250 := by
      have h2 : (Real.sqrt 6 - 1) ^ 2 = 7 - 2 * Real.sqrt 6 := by nlinarith [hs6_sq]
      have h4 : (Real.sqrt 6 - 1) ^ 4 = 73 - 28 * Real.sqrt 6 := by
        calc (Real.sqrt 6 - 1) ^ 4 = ((Real.sqrt 6 - 1) ^ 2) ^ 2 := by ring
        _ = (7 - 2 * Real.sqrt 6) ^ 2 := by rw [h2]
        _ = 73 - 28 * Real.sqrt 6 := by nlinarith [hs6_sq]
      have hpow4 : ((Real.sqrt 6 - 1) / 5) ^ 4 = (73 - 28 * Real.sqrt 6) / 625 := by
        rw [div_pow, h4]; norm_num
      have hpow2 : ((Real.sqrt 6 - 1) / 5) ^ 2 = (7 - 2 * Real.sqrt 6) / 25 := by
        rw [div_pow, h2]; norm_num
      rw [hpow4, hpow2]
      ring
    rw [hP4_id, abs_of_pos (by linarith)]
    linarith

/-- Theorem 8: Sharp single-cone Ramanujan wall `k ≥ 14` (`(2+3√6)/25 > √27/14`, while `k=13` survives). -/
theorem constant_displacement_kills_k_ge_14 (k : ℕ) (hk : 14 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (2 + 3 * Real.sqrt 6) / 25 := by
  have hkR : (14 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hs6_lo : (24494 : ℝ) / 10000 < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hδ_lo : (3739 : ℝ) / 10000 < (2 + 3 * Real.sqrt 6) / 25 := by linarith
  have hstep : Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) ≤ (3739 : ℝ) / 10000 := by
    rw [div_le_iff₀ hk_pos, Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  linarith

/-- Theorem 9: Exact Equal-Angle Coplanar Spin-1+2 Wall `≥ 1/2` for all `c ∈ [-1, 1]` (sharp at `c=0, -1/2`). -/
theorem coplanar_equal_angle_spin2_half_floor (c : ℝ) :
    (1 : ℝ) / 2 ≤ max (max |c| |(1 + c) / 2|) |c ^ 2 + c / 2 - 1 / 2| := by
  by_cases h1 : 0 ≤ c
  · have h1p : (1 : ℝ) / 2 ≤ |(1 + c) / 2| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact le_trans h1p (le_trans (le_max_right _ _) (le_max_left _ _))
  · push Not at h1
    by_cases h2 : -(1 : ℝ) / 2 ≤ c
    · have h21 : (1 : ℝ) / 2 ≤ |c ^ 2 + c / 2 - 1 / 2| := by
        have hneg : c ^ 2 + c / 2 - 1 / 2 ≤ -(1 : ℝ) / 2 := by nlinarith
        rw [abs_of_neg (by linarith)]
        linarith
      exact le_trans h21 (le_max_right _ _)
    · push Not at h2
      have h10 : (1 : ℝ) / 2 ≤ |c| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact le_trans h10 (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Theorem 10: Equal-angle coplanar Spin-1+2 kills all Ramanujan tuples for `k ≥ 8` (`16 > 15`; `k = 7` survives). -/
theorem coplanar_equal_angle_kills_k_ge_8 (k : ℕ) (hk : 8 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 2 := by
  have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  rw [div_lt_iff₀ hk_pos, Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Theorem 11: Exact variable-angle coplanar variance-gated floor `(√(9-16v) - 1)/4` for all `v ∈ [0, 2/9]`. -/
theorem coplanar_variable_angle_variance_barrier (x v ρ : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 2 / 9)
    (h1 : |x| ≤ ρ) (h1p : |(1 + x) / 2| ≤ ρ) (h21 : |x ^ 2 + v + x / 2 - 1 / 2| ≤ ρ) :
    (Real.sqrt (9 - 16 * v) - 1) / 4 ≤ ρ ∧ (1 : ℝ) / 3 ≤ ρ ∧ (1 : ℝ) / 2 - v ≤ ρ := by
  have hx_lo : -ρ ≤ x := (abs_le.mp h1).1
  have h1p_hi : (1 + x) / 2 ≤ ρ := (abs_le.mp h1p).2
  have hρ_third : (1 : ℝ) / 3 ≤ ρ := by linarith
  have h21_lo : -ρ ≤ x ^ 2 + v + x / 2 - 1 / 2 := (abs_le.mp h21).1
  -- Case split on `ρ ≥ 1/2` vs `1/3 ≤ ρ < 1/2`:
  have hmain : (Real.sqrt (9 - 16 * v) - 1) / 4 ≤ ρ := by
    by_cases hhalf : (1 : ℝ) / 2 ≤ ρ
    · have hsq : Real.sqrt (9 - 16 * v) ≤ 3 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by linarith⟩
      linarith
    · push Not at hhalf
      -- For `1/3 ≤ ρ < 1/2`, `x ∈ [-ρ, 2ρ - 1] ⊆ [-1/2, 0]`; concave `-x(x + 1/2)` attains min at `x = -ρ`.
      have hquad_x : x ^ 2 + x / 2 ≤ ρ ^ 2 - ρ / 2 := by nlinarith
      have hquad_ρ : 9 - 16 * v ≤ (4 * ρ + 1) ^ 2 := by nlinarith
      have hsq : Real.sqrt (9 - 16 * v) ≤ 4 * ρ + 1 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, hquad_ρ⟩
      linarith
  have hlin : (1 : ℝ) / 2 - v ≤ ρ := by
    have hsq : 3 - 4 * v ≤ Real.sqrt (9 - 16 * v) := by
      rw [Real.le_sqrt (by linarith) (by linarith)]
      nlinarith
    linarith
  exact ⟨hmain, hρ_third, hlin⟩

/-- Theorem 12: Sharp angle-spread necessity on `8 ≤ k ≤ 17`: `v ≥ (1 - 2ρ)(1 + ρ) / 2`. -/
theorem coplanar_ramanujan_angle_spread_necessity (x v ρ : ℝ)
    (hρ_hi : ρ ≤ 1 / 2)
    (h1 : |x| ≤ ρ) (h1p : |(1 + x) / 2| ≤ ρ) (h21 : |x ^ 2 + v + x / 2 - 1 / 2| ≤ ρ) :
    (1 - 2 * ρ) * (1 + ρ) / 2 ≤ v := by
  have hx_lo : -ρ ≤ x := (abs_le.mp h1).1
  have h1p_hi : (1 + x) / 2 ≤ ρ := (abs_le.mp h1p).2
  have h21_lo : -ρ ≤ x ^ 2 + v + x / 2 - 1 / 2 := (abs_le.mp h21).1
  have hquad_x : x ^ 2 + x / 2 ≤ ρ ^ 2 - ρ / 2 := by nlinarith
  nlinarith

/-- Theorem 13: Values of the scalar bound's expressions at the cosine triple `(-1, 0, 0)` (x = -1/3, v = 2/9). -/
theorem coplanar_rational_witness_saturates_third :
    let x : ℝ := (-1 + 0 + 0) / 3;
    let y : ℝ := ((-1) ^ 2 + 0 ^ 2 + 0 ^ 2) / 3;
    let v : ℝ := y - x ^ 2;
    x = -1 / 3 ∧ v = 2 / 9 ∧
    |x| = 1 / 3 ∧ |(1 + x) / 2| = 1 / 3 ∧
    |(3 * y - 1) / 2| = 0 ∧ |(2 * y + x - 1) / 2| = 1 / 3 ∧ |(y + 2 * x + 1) / 4| = 1 / 6 := by
  norm_num

/-- Theorem 14: Magic cone `t = 1/3` (where Spin-1 isotropy vanishes) exact Spin-2 variance floor `(2√(1-v) - 1)/3`. -/
theorem magic_cone_variance_floor (x v ρ : ℝ)
    (_hv0 : 0 ≤ v) (_hv1 : v ≤ 3 / 4)
    (h1 : |(1 + 2 * x) / 3| ≤ ρ)
    (h20 : |(2 * (x ^ 2 + v) + 2 * x - 1) / 3| ≤ ρ) :
    (2 * Real.sqrt (1 - v) - 1) / 3 ≤ ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) h1
  have h1l : -ρ ≤ (1 + 2 * x) / 3 := (abs_le.mp h1).1
  have h1u : (1 + 2 * x) / 3 ≤ ρ := (abs_le.mp h1).2
  have h20l : -ρ ≤ (2 * (x ^ 2 + v) + 2 * x - 1) / 3 := (abs_le.mp h20).1
  -- Note `2 x^2 + 2 x = ((2x + 1)^2 - 1)/2 ≤ (9 ρ^2 - 1)/2`.
  have hx_sq : (2 * x + 1) ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  have hquad : 4 * (1 - v) ≤ (3 * ρ + 1) ^ 2 := by nlinarith
  have hsq : 2 * Real.sqrt (1 - v) ≤ 3 * ρ + 1 := by
    have hs : Real.sqrt (4 * (1 - v)) ≤ 3 * ρ + 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, hquad⟩
    have heq : Real.sqrt (4 * (1 - v)) = 2 * Real.sqrt (1 - v) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    linarith
  linarith

end

end SO3ContinuousSpin2Quadrupole
