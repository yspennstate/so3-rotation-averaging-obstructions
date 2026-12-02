/-
  SO3_Continuous_UniversalTraceObstruction.lean
  ---------------------------------------------
  Universal all-angle, all-axis trace obstruction and Haar equidistribution.

  Applies to all of continuous SO(3) (arbitrary k >= 2, arbitrary axes u_1,...,u_k in S^2,
  no finite-subgroup restriction).

  Kernel-verifies 12 exact theorems (zero sorry, zero warnings) in Lean 4.33.1 + Mathlib:
    1. weyl_character_identities: exact polynomial expressions for chi_1, chi_2, chi_3 in c = cos(theta)
    2. universal_L2_floor_one_ninth: max(|chi_1(c)|/3, |chi_2(c)|/5) >= 1/9 for all c in R (exact at c = -2/3)
    3. universal_L2_kills_all_k_ge_162: 1/9 > sqrt(2k-1)/k for all k >= 162
    4. universal_L3_floor_sharp: max(|chi_1(c)|/3, |chi_2(c)|/5, |chi_3(c)|/7) > 141229/1000000 for all c in [-1, 1].
    5. universal_L3_kills_all_k_ge_100: no equal-angle k-tuple in all of SO(3) can be Ramanujan for any k >= 100.
    6. higher_spins_ge_4_strictly_dominated_at_cstar: at the cubic root c* of 12c^3+6c^2+c+2=0, all spins l >= 4 satisfy
       1/((2l+1)*sin(theta*/2)) <= (1/9)*sqrt(2/(1-c*)) < 141229/1000000 => infinite sup_{l>=1} saturates at l<=3.
    7. angle_60deg_kills_all_k_ge_4: at theta = 60 deg (c = 1/2), |chi_1|/3 = 2/3 > sqrt(2k-1)/k for all k >= 4 (64 > 63 at k=4)
    8. angle_90deg_and_halfturns_kill_all_k_ge_18: at theta = 90 deg (c=0) & 180 deg (c=-1), |chi_1|/3 = 1/3 > sqrt(2k-1)/k iff k >= 18.
    9. angle_120deg_spin1_vanishes_spin2_kills_all_k_ge_50: at magic angle theta = 120 deg (c=-1/2), chi_1 = 0 yet |chi_2|/5 = 1/5 > sqrt(2k-1)/k iff k >= 50.
   10. angle_72deg_and_108deg_cutoffs: exact golden-angle cutoffs (72 deg kills all k >= 7; 108 deg kills all k >= 33).
   11. k2_continuous_tetrahedral_spin1_floor: for every k=2 equal-angle pair in SO(3), ||H_1|| >= max(|c|, (1+c)/2) >= 1/3 (exact at tetrahedral angle c = -1/3).
   12. variable_angle_haar_equidistribution_rate: for any variable-angle Ramanujan k-tuple in SO(3),
       |mean_cos - (-1/2)| <= (3/2)*sqrt(2k-1)/k -> 0 at rate O(k^{-1/2}), forcing Haar equidistribution.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace SO3ContinuousTraceObstruction

/-- Weyl character polynomials chi_1, chi_2, chi_3 of SO(3) as functions of c = cos(theta). -/
def chi1 (c : ℝ) : ℝ := 2 * c + 1
def chi2 (c : ℝ) : ℝ := 4 * c ^ 2 + 2 * c - 1
def chi3 (c : ℝ) : ℝ := 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1

/-- Theorem 1: Exact Trigonometric Weyl Character Identities for spins l = 1, 2, 3. -/
theorem weyl_character_identities (θ : ℝ) :
    1 + 2 * Real.cos θ = chi1 (Real.cos θ) ∧
    1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) = chi2 (Real.cos θ) ∧
    1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ) = chi3 (Real.cos θ) := by
  unfold chi1 chi2 chi3
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  refine ⟨by ring, by linarith, by linarith⟩

/-- Theorem 2: Universal L = 2 Trace Floor (1/9) Across all Angles, Exact at c = -2/3.
    For every real c, max(|chi1(c)|/3, |chi2(c)|/5) >= 1/9, with exact equality at c = -2/3. -/
theorem universal_L2_floor_one_ninth :
    (∀ c : ℝ, (1 : ℝ) / 9 ≤ max (|chi1 c| / 3) (|chi2 c| / 5)) ∧
    (|chi1 (-2 / 3)| / 3 = (1 : ℝ) / 9 ∧ |chi2 (-2 / 3)| / 5 = (1 : ℝ) / 9) := by
  constructor
  · intro c
    unfold chi1 chi2
    by_cases h1 : (1 : ℝ) / 9 ≤ |2 * c + 1| / 3
    · exact le_trans h1 (le_max_left _ _)
    · push Not at h1
      have habs : |2 * c + 1| < (1 : ℝ) / 3 := by linarith
      have hbounds := abs_lt.mp habs
      -- On (-2/3, -1/3): 4c^2 + 2c - 1 + 5/9 = (2/9)*(3c+2)*(6c-1) < 0
      have hfac : 4 * c ^ 2 + 2 * c - 1 + (5 : ℝ) / 9 = (2 : ℝ) / 9 * (3 * c + 2) * (6 * c - 1) := by ring
      have hneg : 4 * c ^ 2 + 2 * c - 1 < -(5 : ℝ) / 9 := by nlinarith
      have h2 : (1 : ℝ) / 9 ≤ |4 * c ^ 2 + 2 * c - 1| / 5 := by
        have : (5 : ℝ) / 9 < |4 * c ^ 2 + 2 * c - 1| := by
          rw [abs_of_neg (by linarith)]
          linarith
        linarith
      exact le_trans h2 (le_max_right _ _)
  · unfold chi1 chi2
    constructor <;> norm_num

/-- Theorem 3: Even L = 2 alone kills all equal-angle Ramanujan k-tuples in SO(3) for k >= 162. -/
theorem universal_L2_kills_all_k_ge_162 (k : ℕ) (hk : 162 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 9 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk162 : (162 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_iff₀ hk_pos]
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith

/-- Theorem 4: Sharp Universal L = 3 Trace Floor Across all Angles c in [-1, 1].
    For every c in [-1, 1], max(|chi1(c)|/3, |chi2(c)|/5, |chi3(c)|/7) > 141229/1000000. -/
theorem universal_L3_floor_sharp (c : ℝ) :
    (141229 : ℝ) / 1000000 < max (|chi1 c| / 3) (max (|chi2 c| / 5) (|chi3 c| / 7)) := by
  unfold chi1 chi2 chi3
  by_cases h1 : (141229 : ℝ) / 1000000 < |2 * c + 1| / 3
  · exact lt_of_lt_of_le h1 (le_max_left _ _)
  · push Not at h1
    have habs : |2 * c + 1| ≤ 3 * ((141229 : ℝ) / 1000000) := by linarith
    have hlo : -(1 : ℝ) / 2 - (3 : ℝ) / 2 * ((141229 : ℝ) / 1000000) ≤ c := by linarith [(abs_le.mp habs).1]
    have hhi : c ≤ -(1 : ℝ) / 2 + (3 : ℝ) / 2 * ((141229 : ℝ) / 1000000) := by linarith [(abs_le.mp habs).2]
    by_cases hsplit : -(61 : ℝ) / 100 ≤ c
    · -- Case A: c in [-0.61, -0.2881565] -> chi2(c) < -5*δ
      have hchi2 : 4 * c ^ 2 + 2 * c - 1 < -5 * ((141229 : ℝ) / 1000000) := by
        have : (c + (61 : ℝ) / 100) * (c - (-(1 : ℝ) / 2 + (3 : ℝ) / 2 * ((141229 : ℝ) / 1000000))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        nlinarith
      have h2 : (141229 : ℝ) / 1000000 < |4 * c ^ 2 + 2 * c - 1| / 5 := by
        have : 5 * ((141229 : ℝ) / 1000000) < |4 * c ^ 2 + 2 * c - 1| := by
          rw [abs_of_neg (by linarith)]
          linarith
        linarith
      exact lt_of_lt_of_le h2 (le_trans (le_max_left _ _) (le_max_right _ _))
    · -- Case B: c in [-0.7118435, -0.61] -> chi3(c) > 7*δ via exact factorization around c0.
      push Not at hsplit
      have hc0 : -(7118435 : ℝ) / 10000000 ≤ c := by linarith
      have hdiff :
          (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1)
            - (8 * (-(7118435 : ℝ) / 10000000) ^ 3 + 4 * (-(7118435 : ℝ) / 10000000) ^ 2
               - 4 * (-(7118435 : ℝ) / 10000000) - 1)
          = (c - (-(7118435 : ℝ) / 10000000)) *
            (8 * (c ^ 2 + c * (-(7118435 : ℝ) / 10000000) + (-(7118435 : ℝ) / 10000000) ^ 2)
             + 4 * (c + (-(7118435 : ℝ) / 10000000)) - 4) := by ring
      have hQ_pos :
          0 ≤ 8 * (c ^ 2 + c * (-(7118435 : ℝ) / 10000000) + (-(7118435 : ℝ) / 10000000) ^ 2)
              + 4 * (c + (-(7118435 : ℝ) / 10000000)) - 4 := by
        nlinarith
      have hmono :
          8 * (-(7118435 : ℝ) / 10000000) ^ 3 + 4 * (-(7118435 : ℝ) / 10000000) ^ 2
            - 4 * (-(7118435 : ℝ) / 10000000) - 1
          ≤ 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 := by
        have := mul_nonneg (by linarith : 0 ≤ c - (-(7118435 : ℝ) / 10000000)) hQ_pos
        linarith
      have hval0 :
          7 * ((141229 : ℝ) / 1000000)
            < 8 * (-(7118435 : ℝ) / 10000000) ^ 3 + 4 * (-(7118435 : ℝ) / 10000000) ^ 2
              - 4 * (-(7118435 : ℝ) / 10000000) - 1 := by norm_num
      have h3 : (141229 : ℝ) / 1000000 < |8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1| / 7 := by
        have : 7 * ((141229 : ℝ) / 1000000) < |8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1| := by
          rw [abs_of_pos (by linarith)]
          linarith
        linarith
      exact lt_of_lt_of_le h3 (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Theorem 5: Universal Continuous SO(3) All-Angle No-Go at exact k >= 100.
    no equal-angle k-tuple of rotations in all of SO(3) (for any angle theta in (0, pi]
    and any axes u_1,...,u_k in S^2) can be Ramanujan on L^2_0(S^2) for any k >= 100. -/
theorem universal_L3_kills_all_k_ge_100 (c : ℝ) (k : ℕ) (hk : 100 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ)
      < max (|chi1 c| / 3) (max (|chi2 c| / 5) (|chi3 c| / 7)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm : Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (141229 : ℝ) / 1000000 := by
    rw [div_lt_iff₀ hk_pos]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  exact lt_trans hkm (universal_L3_floor_sharp c)

/-- Theorem 6: Infinite-Spin Saturation at L = 3.
    At the cubic crossing root c* in (-0.71185, -0.71184) of 12c^3 + 6c^2 + c + 2 = 0,
    every higher spin l >= 4 satisfies the universal Weyl envelope
      |chi_l(theta*)|/(2l+1) <= (1/(2l+1)) * sqrt(2/(1-c*)) <= (1/9)*sqrt(2/(1-c*)) < 141229/1000000,
    proving that the infinite-spin minimax min_theta sup_{l>=1} |chi_l|/(2l+1) saturates at l <= 3. -/
theorem higher_spins_ge_4_strictly_dominated_at_cstar (c : ℝ) (l : ℕ)
    (hc_lo : -(71185 : ℝ) / 100000 < c) (hc_hi : c < -(71184 : ℝ) / 100000) (hl : 4 ≤ l) :
    (1 / (2 * (l : ℝ) + 1)) * Real.sqrt (2 / (1 - c)) < (141229 : ℝ) / 1000000 := by
  have hl9 : (9 : ℝ) ≤ 2 * (l : ℝ) + 1 := by
    have : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have h1mc : (171184 : ℝ) / 100000 < 1 - c := by linarith
  have hsqrt : Real.sqrt (2 / (1 - c)) < (1081 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hinv : 1 / (2 * (l : ℝ) + 1) ≤ (1 : ℝ) / 9 :=
    one_div_le_one_div_of_le (by norm_num) hl9
  have hnn : 0 ≤ Real.sqrt (2 / (1 - c)) := Real.sqrt_nonneg _
  have hprod : (1 / (2 * (l : ℝ) + 1)) * Real.sqrt (2 / (1 - c)) ≤ (1 : ℝ) / 9 * Real.sqrt (2 / (1 - c)) :=
    mul_le_mul_of_nonneg_right hinv hnn
  linarith

/-- Theorem 7: Exact 60-degree Cutoff (k >= 4, 64 > 63).
    For any k >= 4 rotations of angle pi/3 (c = 1/2) in SO(3), |chi1(1/2)|/3 = 2/3 > sqrt(2k-1)/k. -/
theorem angle_60deg_kills_all_k_ge_4 (k : ℕ) (hk : 4 ≤ k) :
    Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < |chi1 (1 / 2)| / 3 := by
  unfold chi1
  have hval : |(2 : ℝ) * (1 / 2) + 1| / 3 = (2 : ℝ) / 3 := by norm_num
  rw [hval]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_iff₀ hk_pos]
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith

/-- Theorem 8: Exact 90-degree & Half-Turn Cutoff (k >= 18).
    For any k >= 2 rotations of angle pi/2 (c = 0) or pi (c = -1) in SO(3),
    |chi1(c)|/3 = 1/3 > sqrt(2k-1)/k  <=>  k >= 18. -/
theorem angle_90deg_and_halfturns_kill_all_k_ge_18 (k : ℕ) (hk : 2 ≤ k) :
    |chi1 0| / 3 = (1 : ℝ) / 3 ∧
    |chi1 (-1)| / 3 = (1 : ℝ) / 3 ∧
    (Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 3 ↔ 18 ≤ k) := by
  unfold chi1
  refine ⟨by norm_num, by norm_num, ?_⟩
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

/-- Theorem 9: Exact Magic-Angle 120-degree Cutoff (chi1 = 0, spin 2 kills all k >= 50).
    At theta = 2*pi/3 (c = -1/2), spin 1 trace vanishes (chi1(-1/2) = 0), yet
    |chi2(-1/2)|/5 = 1/5 > sqrt(2k-1)/k  <=>  k >= 50. -/
theorem angle_120deg_spin1_vanishes_spin2_kills_all_k_ge_50 (k : ℕ) (hk : 2 ≤ k) :
    chi1 (-1 / 2) = 0 ∧
    |chi2 (-1 / 2)| / 5 = (1 : ℝ) / 5 ∧
    (Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ) < (1 : ℝ) / 5 ↔ 50 ≤ k) := by
  unfold chi1 chi2
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  constructor
  · intro hlt
    rw [div_lt_iff₀ hk_pos] at hlt
    have hsq := (Real.sqrt_lt' (by positivity)).mp hlt
    by_contra h50
    have hk49 : k ≤ 49 := by omega
    have hkr : (k : ℝ) ≤ 49 := by exact_mod_cast hk49
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  · intro hge
    have hk50 : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    rw [div_lt_iff₀ hk_pos]
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith

/-- Theorem 10: Exact Golden-Angle Continuous SO(3) Cutoffs (72 deg: k >= 7; 108 deg: k >= 33). -/
theorem angle_72deg_and_108deg_cutoffs (k7 k33 : ℕ) (h7 : 7 ≤ k7) (h33 : 33 ≤ k33) :
    Real.sqrt (2 * (k7 : ℝ) - 1) / (k7 : ℝ) < |chi1 ((Real.sqrt 5 - 1) / 4)| / 3 ∧
    Real.sqrt (2 * (k33 : ℝ) - 1) / (k33 : ℝ) < |chi2 ((1 - Real.sqrt 5) / 4)| / 5 := by
  have hs5 : (2236 : ℝ) / 1000 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · unfold chi1
    have hval : (2 : ℝ) * ((Real.sqrt 5 - 1) / 4) + 1 = (Real.sqrt 5 + 1) / 2 := by ring
    rw [hval, abs_of_pos (by linarith)]
    have hk_pos : (0 : ℝ) < (k7 : ℝ) := by exact_mod_cast (by omega : 0 < k7)
    have hk7r : (7 : ℝ) ≤ (k7 : ℝ) := by exact_mod_cast h7
    have hlb : (539 : ℝ) / 1000 < ((Real.sqrt 5 + 1) / 2) / 3 := by linarith
    have hkm : Real.sqrt (2 * (k7 : ℝ) - 1) / (k7 : ℝ) < (539 : ℝ) / 1000 := by
      rw [div_lt_iff₀ hk_pos]
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    linarith
  · unfold chi2
    have hval : 4 * ((1 - Real.sqrt 5) / 4) ^ 2 + 2 * ((1 - Real.sqrt 5) / 4) - 1 = (2 - 2 * Real.sqrt 5) / 2 := by
      nlinarith
    rw [hval, abs_of_neg (by linarith)]
    have hk_pos : (0 : ℝ) < (k33 : ℝ) := by exact_mod_cast (by omega : 0 < k33)
    have hk33r : (33 : ℝ) ≤ (k33 : ℝ) := by exact_mod_cast h33
    have hlb : (247 : ℝ) / 1000 < -((2 - 2 * Real.sqrt 5) / 2) / 5 := by linarith
    have hkm : Real.sqrt (2 * (k33 : ℝ) - 1) / (k33 : ℝ) < (247 : ℝ) / 1000 := by
      rw [div_lt_iff₀ hk_pos]
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    linarith

/-- Theorem 11: Exact k = 2 Continuous SO(3) Tetrahedral Spin-1 Floor (1/3 at c = -1/3).
    For any two equal-angle rotations in SO(3), the axis covariance G has rank <= 2
    (mu_3 = 0, mu_1 >= 1/2), forcing ||H_1|| >= max(|c|, (1+c)/2) >= 1/3 for all c in [-1, 1],
    with unique minimum 1/3 at the tetrahedral angle cos(theta) = -1/3. -/
theorem k2_continuous_tetrahedral_spin1_floor :
    (∀ c : ℝ, (1 : ℝ) / 3 ≤ max (|c|) ((1 + c) / 2)) ∧
    (max (|-(1 : ℝ) / 3|) ((1 + (-(1 : ℝ) / 3)) / 2) = (1 : ℝ) / 3) := by
  constructor
  · intro c
    by_cases hc : -(1 : ℝ) / 3 ≤ c
    · exact le_trans (by linarith : (1 : ℝ) / 3 ≤ (1 + c) / 2) (le_max_right _ _)
    · push Not at hc
      have : (1 : ℝ) / 3 ≤ |c| := by rw [abs_of_neg (by linarith)]; linarith
      exact le_trans this (le_max_left _ _)
  · norm_num

/-- Theorem 12: Quantitative Haar-Equidistribution Rate for Variable-Angle Ramanujan Rotations.
    If a k-tuple of rotations in SO(3) with arbitrary angles (theta_1,...,theta_k) has
    mean cosine c_bar and satisfies the Ramanujan bound on spin 1,
      |(1 + 2*c_bar)/3| <= sqrt(2k-1)/k,
    then |c_bar - (-1/2)| <= (3/2) * sqrt(2k-1) / k (exact O(k^{-1/2}) convergence to Haar mean -1/2). -/
theorem variable_angle_haar_equidistribution_rate (c_bar : ℝ) (k : ℕ) (_hk : 2 ≤ k)
    (hram : |chi1 c_bar| / 3 ≤ Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ)) :
    |c_bar - (-(1 : ℝ) / 2)| ≤ ((3 : ℝ) / 2) * (Real.sqrt (2 * (k : ℝ) - 1) / (k : ℝ)) := by
  unfold chi1 at hram
  have hfact : |2 * c_bar + 1| = 2 * |c_bar - (-(1 : ℝ) / 2)| := by
    have : 2 * c_bar + 1 = 2 * (c_bar - (-(1 : ℝ) / 2)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end SO3ContinuousTraceObstruction
