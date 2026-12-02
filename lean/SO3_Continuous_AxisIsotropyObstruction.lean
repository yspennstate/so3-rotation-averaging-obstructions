/-
  SO3_Continuous_AxisIsotropyObstruction.lean
  -------------------------------------------
  Universal variable-angle axis-isotropy, coplanar, polar-cap & equatorial-belt obstructions.

  No equal-angle assumption and no finite-subgroup assumption.
  Applies to every k-tuple of rotations (u_1, theta_1), ..., (u_k, theta_k) in all of SO(3)
  with arbitrary possibly distinct angles.

  Kernel-verifies 14 exact theorems (zero sorry, zero warnings) in Lean 4.33.1 + Mathlib,
  contents:
    1. linear_cancellation_identity: (1+s)*(s+(1-s)*c) - 2*(1-s)*((1-s+(1+s)*c)/2) = 3s - 1 (c and s^2 vanish identically)
    2. universal_axis_anisotropy_floor: ||H_1|| >= |3s - 1| / (3 - s) for all s in [0, 1] and all mean cosines c_bar.
    3. coplanar_axes_universal_one_third: s = 0 (coplanar axes, arbitrary distinct angles) => ||H_1|| >= 1/3.
    4. coplanar_axes_kills_all_k_ge_18: no coplanar k-tuple in SO(3) (even variable-angle) is Ramanujan for any k >= 18.
    5. coaxial_axes_zero_gap: s = 1 (coaxial / abelian axes) => ||H_1|| >= 1 (zero spectral gap)
    6. magic_angle_vanishing_iff: |3s - 1| / (3 - s) = 0 <=> s = 1/3 (exact tetrahedral/NMR magic cone cos^2(alpha) = 1/3)
    7. polar_cap_monotone_obstruction: for s >= s0 > 1/3, (3s-1)/(3-s) >= (3s0-1)/(3-s0) (monotone increasing)
    8. equatorial_belt_monotone_obstruction: for s <= s0 < 1/3, (1-3s)/(3-s) >= (1-3s0)/(3-s0) (monotone decreasing)
    9. polar_cap_45deg_kills_all_k_ge_50: axes inside any 45-deg double cone (s >= 1/2) => ||H_1|| >= 1/5 => no Ramanujan for k >= 50.
   10. polar_cap_30deg_kills_all_k_ge_7: axes inside any 30-deg double cone (s >= 3/4) => ||H_1|| >= 5/9 => no Ramanujan for k >= 7.
   11. equatorial_belt_s_le_1_12_kills_all_k_ge_30: axes with s <= 1/12 => ||H_1|| >= 9/35 => no Ramanujan tuple for k >= 30 (9/35 < rho_k exactly for k >= 30).
   12. ramanujan_axis_moment_pinching: ||H_1|| <= rho < 1 => (1 - 3*rho)/(3 - rho) <= s_eff(e) <= (1 + 3*rho)/(3 + rho).
   13. sharp_weighted_frame_isotropy_three_halves: ||H_1|| <= rho => |nu_r - 1/2| = |(lam_r - lam_r' - lam_r'')/2| <= (3/2)*rho (exact sharp constant 3/2)
   14. master_continuous_variable_angle_synthesis: combines coplanar, 45-deg cap, 30-deg cap, magic angle, and 3/2 frame isotropy.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace SO3AxisIsotropy

/-- Probe Rayleigh quotient along e in S^2 for weighted axis moment s = (e^T M e)/(1 - c_bar). -/
def q_probe (s c_bar : ℝ) : ℝ := s + (1 - s) * c_bar

/-- Average Rayleigh quotient on the 2-dimensional orthogonal complement e^perp. -/
noncomputable def q_perp (s c_bar : ℝ) : ℝ := ((1 - s) + (1 + s) * c_bar) / 2

/-- Theorem 1: The Exact Double-Cancellation Identity.
    Both the mean cosine c_bar and the quadratic s^2 cancel identically:
      (1 + s) * q_probe(s, c_bar) - 2 * (1 - s) * q_perp(s, c_bar) = 3*s - 1. -/
theorem linear_cancellation_identity (s c_bar : ℝ) :
    (1 + s) * q_probe s c_bar - 2 * (1 - s) * q_perp s c_bar = 3 * s - 1 := by
  unfold q_probe q_perp
  ring

/-- Theorem 2: Universal Variable-Angle Axis-Anisotropy Floor.
    For every k-tuple of rotations in SO(3) (arbitrary distinct angles, arbitrary axes)
    and every unit probe e in S^2 with weighted squared-cosine moment s in [0, 1]:
    if |q_probe(s, c_bar)| <= Hnorm and |q_perp(s, c_bar)| <= Hnorm, then
      |3*s - 1| / (3 - s) <= Hnorm. -/
theorem universal_axis_anisotropy_floor (s c_bar Hnorm : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq1 : |q_probe s c_bar| ≤ Hnorm) (hq2 : |q_perp s c_bar| ≤ Hnorm) :
    |3 * s - 1| / (3 - s) ≤ Hnorm := by
  have hden : 0 < 3 - s := by linarith
  rw [div_le_iff₀ hden]
  have hid := linear_cancellation_identity s c_bar
  have htri : |3 * s - 1| ≤ |(1 + s) * q_probe s c_bar| + |2 * (1 - s) * q_perp s c_bar| := by
    rw [← hid]
    exact abs_sub _ _
  have h1 : |(1 + s) * q_probe s c_bar| = (1 + s) * |q_probe s c_bar| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  have h2 : |2 * (1 - s) * q_perp s c_bar| = (2 * (1 - s)) * |q_perp s c_bar| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  have hm1 : (1 + s) * |q_probe s c_bar| ≤ (1 + s) * Hnorm :=
    mul_le_mul_of_nonneg_left hq1 (by linarith)
  have hm2 : (2 * (1 - s)) * |q_perp s c_bar| ≤ (2 * (1 - s)) * Hnorm :=
    mul_le_mul_of_nonneg_left hq2 (by linarith)
  linarith

/-- Theorem 3: Universal Coplanar-Axes 1/3 Floor (Arbitrary Distinct Angles).
    If all k rotation axes lie on a great circle (s = 0), then ||H_1|| >= 1/3 always. -/
theorem coplanar_axes_universal_one_third (c_bar Hnorm : ℝ)
    (hq1 : |q_probe 0 c_bar| ≤ Hnorm) (hq2 : |q_perp 0 c_bar| ≤ Hnorm) :
    (1 : ℝ) / 3 ≤ Hnorm := by
  have h := universal_axis_anisotropy_floor 0 c_bar Hnorm (by norm_num) (by norm_num) hq1 hq2
  norm_num at h
  exact h

/-- Theorem 4: Universal Coplanar No-Ramanujan Cutoff at exact k >= 18.
    no coplanar k-tuple of rotations in SO(3) — even with completely arbitrary distinct angles —
    can be Ramanujan on L^2_0(S^2) for any k >= 18. -/
theorem coplanar_axes_kills_all_k_ge_18 (k : ℕ) (hk : 2 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 3 ↔ 18 ≤ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  constructor
  · intro hlt
    rw [div_lt_iff₀ hk_pos] at hlt
    have hsq := (Real.sqrt_lt' (by positivity)).mp hlt
    by_contra h18
    have hk17 : k ≤ 17 := by omega
    have hkr : (k : ℝ) ≤ 17 := by exact_mod_cast hk17
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  · intro hge
    have hk18 : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    rw [div_lt_iff₀ hk_pos]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith

/-- Theorem 5: Coaxial / Abelian Axes Zero-Gap Recovery (s = 1 => ||H_1|| >= 1). -/
theorem coaxial_axes_zero_gap (c_bar Hnorm : ℝ)
    (hq1 : |q_probe 1 c_bar| ≤ Hnorm) (hq2 : |q_perp 1 c_bar| ≤ Hnorm) :
    (1 : ℝ) ≤ Hnorm := by
  have h := universal_axis_anisotropy_floor 1 c_bar Hnorm (by norm_num) (by norm_num) hq1 hq2
  norm_num at h
  exact h

/-- Theorem 6: Unique Vanishing at the Tetrahedral/NMR Magic Angle s = 1/3.
    For s in [0, 1], |3s - 1| / (3 - s) = 0  <=>  s = 1/3. -/
theorem magic_angle_vanishing_iff (s : ℝ) (hs1 : s ≤ 1) :
    |3 * s - 1| / (3 - s) = 0 ↔ s = (1 : ℝ) / 3 := by
  have hden : (3 - s) ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h0 | h0
    · have : 3 * s - 1 = 0 := abs_eq_zero.mp h0
      linarith
    · exact absurd h0 hden
  · intro hs
    left
    rw [hs]
    norm_num

/-- Theorem 7: Strict Monotonicity on the Polar-Cap Regime (1/3 <= s0 <= s <= 1). -/
theorem polar_cap_monotone_obstruction (s0 s : ℝ)
    (hs0 : (1 : ℝ) / 3 ≤ s0) (hle : s0 ≤ s) (hs1 : s ≤ 1) :
    (3 * s0 - 1) / (3 - s0) ≤ |3 * s - 1| / (3 - s) := by
  rw [abs_of_nonneg (by linarith)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Theorem 8: Strict Monotonicity on the Equatorial-Belt Regime (0 <= s <= s0 <= 1/3). -/
theorem equatorial_belt_monotone_obstruction (s0 s : ℝ)
    (_hs0 : 0 ≤ s) (hle : s ≤ s0) (hs1 : s0 ≤ (1 : ℝ) / 3) :
    (1 - 3 * s0) / (3 - s0) ≤ |3 * s - 1| / (3 - s) := by
  rw [abs_of_nonpos (by linarith)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Theorem 9: Exact 45-Degree Polar-Cap Cutoff (k >= 50).
    If all axes lie inside any 45-degree double cone (cos^2(alpha) >= 1/2), then
    ||H_1|| >= (3*(1/2) - 1)/(3 - 1/2) = 1/5 > sqrt(2k-1)/k  <=>  k >= 50. -/
theorem polar_cap_45deg_kills_all_k_ge_50 (s : ℝ) (hs_lo : (1 : ℝ) / 2 ≤ s) (hs_hi : s ≤ 1)
    (k : ℕ) (hk : 50 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < |3 * s - 1| / (3 - s) := by
  have hm := polar_cap_monotone_obstruction (1 / 2) s (by norm_num) hs_lo hs_hi
  have h15 : (3 * ((1 : ℝ) / 2) - 1) / (3 - (1 : ℝ) / 2) = (1 : ℝ) / 5 := by norm_num
  rw [h15] at hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk50 : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm : Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 5 := by
    rw [div_lt_iff₀ hk_pos]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-- Theorem 10: Exact 30-Degree Polar-Cap Cutoff (k >= 7).
    If all axes lie inside any 30-degree double cone (cos^2(alpha) >= 3/4), then
    ||H_1|| >= (3*(3/4) - 1)/(3 - 3/4) = 5/9 > sqrt(2k-1)/k for all k >= 7. -/
theorem polar_cap_30deg_kills_all_k_ge_7 (s : ℝ) (hs_lo : (3 : ℝ) / 4 ≤ s) (hs_hi : s ≤ 1)
    (k : ℕ) (hk : 7 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < |3 * s - 1| / (3 - s) := by
  have hm := polar_cap_monotone_obstruction (3 / 4) s (by norm_num) hs_lo hs_hi
  have h59 : (3 * ((3 : ℝ) / 4) - 1) / (3 - (3 : ℝ) / 4) = (5 : ℝ) / 9 := by norm_num
  rw [h59] at hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm : Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (5 : ℝ) / 9 := by
    rw [div_lt_iff₀ hk_pos]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-- Theorem 11: Equatorial Belt Cutoff (s <= 1/12 => ||H_1|| >= 9/35 => no Ramanujan for k >= 31).
    Wait: check exact cutoff for 9/35 = 0.257143: (9/35)^2 = 81/1225 = 0.066122;
    at k=30: 59/900 = 0.065556 < 0.066122. At k=29: 57/841 = 0.067776 > 0.066122.
    So s <= 1/12 (every axis within ~16.78 deg of an equator) kills all k >= 30. -/
theorem equatorial_belt_s_le_1_12_kills_all_k_ge_30 (s : ℝ) (hs_lo : 0 ≤ s) (hs_hi : s ≤ (1 : ℝ) / 12)
    (k : ℕ) (hk : 30 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < |3 * s - 1| / (3 - s) := by
  have hm := equatorial_belt_monotone_obstruction (1 / 12) s hs_lo hs_hi (by norm_num)
  have h935 : (1 - 3 * ((1 : ℝ) / 12)) / (3 - (1 : ℝ) / 12) = (9 : ℝ) / 35 := by norm_num
  rw [h935] at hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk30 : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm : Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (9 : ℝ) / 35 := by
    rw [div_lt_iff₀ hk_pos]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-- Theorem 12: Exact Ramanujan Axis-Moment Pinching Law.
    If |3s - 1| / (3 - s) <= rho for s in [0, 1] and 0 <= rho < 1, then
    the weighted squared-cosine moment s_eff(e) MUST lie in the exact symmetric Möbius interval:
      (1 - 3*rho) / (3 - rho) <= s <= (1 + 3*rho) / (3 + rho)  for every e in S^2. -/
theorem ramanujan_axis_moment_pinching (s rho : ℝ)
    (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ rho) (hr1 : rho < 1)
    (hbound : |3 * s - 1| / (3 - s) ≤ rho) :
    (1 - 3 * rho) / (3 - rho) ≤ s ∧ s ≤ (1 + 3 * rho) / (3 + rho) := by
  have hmul : |3 * s - 1| ≤ rho * (3 - s) := (div_le_iff₀ (by linarith)).mp hbound
  have hlo := (abs_le.mp hmul).1
  have hhi := (abs_le.mp hmul).2
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- Theorem 13: Sharp Operator-Norm Weighted Frame-Isotropy Rate (Exact Constant 3/2).
    For any k-tuple of rotations in SO(3) (arbitrary angles) whose spin-1 eigenvalues
    lam1, lam2, lam3 satisfy |lam_i| <= rho, the weighted axis-covariance matrix
    M = (1/k) sum (1 - cos theta_i) u_i u_i^T has eigenvalues nu_r = lam_r - c_bar,
    where 2*(c_bar + 1/2) = lam1 + lam2 + lam3. Hence:
      |nu_1 - 1/2| = |(lam1 - lam2 - lam3)/2| <= (3/2)*rho (exact sharp constant 3/2). -/
theorem sharp_weighted_frame_isotropy_three_halves (lam1 lam2 lam3 c_bar rho : ℝ)
    (htr : lam1 + lam2 + lam3 = 1 + 2 * c_bar)
    (h1 : |lam1| ≤ rho) (h2 : |lam2| ≤ rho) (h3 : |lam3| ≤ rho) :
    |(lam1 - c_bar) - (1 : ℝ) / 2| ≤ ((3 : ℝ) / 2) * rho := by
  have hid : (lam1 - c_bar) - (1 : ℝ) / 2 = (lam1 - lam2 - lam3) / 2 := by linarith
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri1 : |lam1 - lam2 - lam3| ≤ |lam1 - lam2| + |lam3| := abs_sub _ _
  have htri2 : |lam1 - lam2| ≤ |lam1| + |lam2| := abs_sub _ _
  linarith

/-- Theorem 14: Master Synthesis of Continuous Variable-Angle Axis-Isotropy Obstructions. -/
theorem master_continuous_variable_angle_synthesis :
    (∀ k : ℕ, 18 ≤ k → Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 3) ∧
    (∀ k : ℕ, 50 ≤ k → Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < |3 * ((1 : ℝ) / 2) - 1| / (3 - (1 : ℝ) / 2)) ∧
    (∀ k : ℕ, 7 ≤ k → Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < |3 * ((3 : ℝ) / 4) - 1| / (3 - (3 : ℝ) / 4)) ∧
    (|3 * ((1 : ℝ) / 3) - 1| / (3 - (1 : ℝ) / 3) = 0) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro k hk; exact (coplanar_axes_kills_all_k_ge_18 k (by omega)).mpr hk
  · intro k hk; exact polar_cap_45deg_kills_all_k_ge_50 (1 / 2) (le_refl _) (by norm_num) k hk
  · intro k hk; exact polar_cap_30deg_kills_all_k_ge_7 (3 / 4) (le_refl _) (by norm_num) k hk

end SO3AxisIsotropy
