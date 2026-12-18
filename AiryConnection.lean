import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum

open scoped Real Complex BigOperators Topology
open Filter

noncomputable section

namespace Complex

/-- Cube root of unity. -/
def ω : ℂ := Complex.exp (2 * π * Complex.I / 3)

lemma ω_cube : ω ^ 3 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℂ) * (2 * π * Complex.I / 3) = 2 * π * Complex.I := by ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- Maclaurin coefficients of Ai. -/
def airyCoeff : ℕ → ℂ
  | 0 => 1 / ((3 : ℂ) ^ (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ))
  | 1 => -1 / ((3 : ℂ) ^ (1 / 3 : ℂ) * Gamma (1 / 3 : ℂ))
  | 2 => 0
  | n + 3 => airyCoeff n / (((n + 2 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ))

lemma airyCoeff_two_mod_three (k : ℕ) : airyCoeff (3 * k + 2) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 3 * (k + 1) + 2 = (3 * k + 2) + 3 := by ring
    rw [this, airyCoeff, ih, zero_div]

lemma norm_airyCoeff_le (n : ℕ) :
    ‖airyCoeff n‖ ≤ max ‖airyCoeff 0‖ (max ‖airyCoeff 1‖ ‖airyCoeff 2‖) / (n.factorial : ℝ) := by
  set M := max ‖airyCoeff 0‖ (max ‖airyCoeff 1‖ ‖airyCoeff 2‖)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · simp [M, le_max_left]
    · simp [M, le_max_right, le_max_left]
    · simp [M, le_max_right]
    · rw [airyCoeff, norm_div, norm_mul]
      have h1 : ‖((n + 2 : ℕ) : ℂ)‖ = (n + 2 : ℝ) := by simp [Nat.cast_add]
      have h2 : ‖((n + 3 : ℕ) : ℂ)‖ = (n + 3 : ℝ) := by simp [Nat.cast_add]
      rw [h1, h2]
      have hrec := ih n (by omega)
      calc
        ‖airyCoeff n‖ / ((n + 2 : ℝ) * (n + 3 : ℝ))
          ≤ (M / (n.factorial : ℝ)) / ((n + 2 : ℝ) * (n + 3 : ℝ)) := by gcongr
        _ ≤ M / (((n + 3).factorial : ℕ) : ℝ) := by
          rw [div_div]
          gcongr
          have hfac : (n + 3).factorial = (n + 3) * ((n + 2) * ((n + 1) * n.factorial)) := by
            simp [Nat.factorial_succ, mul_assoc]
          rw [hfac]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.factorial_pos n]

lemma summable_airy (z : ℂ) : Summable (fun n : ℕ => airyCoeff n * z ^ n) := by
  set M := max ‖airyCoeff 0‖ (max ‖airyCoeff 1‖ ‖airyCoeff 2‖)
  refine Summable.of_norm_bounded (g := fun n => M * (‖z‖ ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ‖z‖).mul_left M) fun n => ?_
  rw [norm_mul, norm_pow]
  calc
    ‖airyCoeff n‖ * ‖z‖ ^ n
      ≤ (M / (n.factorial : ℝ)) * ‖z‖ ^ n := by gcongr; exact norm_airyCoeff_le n
    _ = M * (‖z‖ ^ n / (n.factorial : ℝ)) := by ring

/-- Ai(z) = ∑ aₙ zⁿ. -/
def airyAi (z : ℂ) : ℂ := ∑' n : ℕ, airyCoeff n * z ^ n

/-- Connection identity for Ai itself. -/
theorem airyAi_connection (z : ℂ) :
    airyAi z + ω * airyAi (ω * z) + ω ^ 2 * airyAi (ω ^ 2 * z) = 0 := by
  unfold airyAi
  have hs1 := summable_airy z
  have hs2 := (summable_airy (ω * z)).mul_left ω
  have hs3 := (summable_airy (ω ^ 2 * z)).mul_left (ω ^ 2)
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
  refine tsum_eq_zero fun n => ?_
  have hfactor : airyCoeff n * z ^ n +
      ω * (airyCoeff n * (ω * z) ^ n) +
      ω ^ 2 * (airyCoeff n * (ω ^ 2 * z) ^ n) =
      airyCoeff n * z ^ n * (1 + ω ^ (n + 1) + ω ^ (2 * n + 2)) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    have hp1 : ω * ω ^ n = ω ^ (n + 1) := by rw [← pow_add]; ring_nf
    have hp2 : ω ^ 2 * ω ^ (2 * n) = ω ^ (2 * n + 2) := by
      nth_rw 1 [← pow_two ω]; rw [← pow_add]; ring_nf
    calc
      airyCoeff n * z ^ n +
        ω * (airyCoeff n * (ω ^ n * z ^ n)) +
        ω ^ 2 * (airyCoeff n * (ω ^ (2 * n) * z ^ n))
      = airyCoeff n * z ^ n * (1 + ω * ω ^ n + ω ^ 2 * ω ^ (2 * n)) := by ring
      _ = airyCoeff n * z ^ n * (1 + ω ^ (n + 1) + ω ^ (2 * n + 2)) := by rw [hp1, hp2]
  rw [hfactor]
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · -- n = 3k
    have h1 : ω ^ (3 * k + 1) = ω := by
      rw [pow_add, pow_mul, ω_cube, one_pow, one_mul, pow_one]
    have h2 : ω ^ (2 * (3 * k) + 2) = ω ^ 2 := by
      have : 2 * (3 * k) + 2 = 3 * (2 * k) + 2 := by ring
      rw [this, pow_add, pow_mul, ω_cube, one_pow, one_mul]
    rw [h1, h2]
    have hω : 1 + ω + ω ^ 2 = 0 := by
      have hdiff : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
        calc
          (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
          _ = 1 - 1 := by rw [ω_cube]
          _ = 0 := sub_self 1
      have hne : ω - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact Complex.exp_ne_one_of_ne_zero (by norm_num)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    rw [hω, mul_zero]
  · -- n = 3k+1
    have h1 : ω ^ (3 * k + 1 + 1) = ω ^ 2 := by
      have : 3 * k + 1 + 1 = 3 * k + 2 := by ring
      rw [this, pow_add, pow_mul, ω_cube, one_pow, one_mul]
    have h2 : ω ^ (2 * (3 * k + 1) + 2) = ω := by
      have : 2 * (3 * k + 1) + 2 = 3 * (2 * k + 1) + 1 := by ring
      rw [this, pow_add, pow_mul, ω_cube, one_pow, one_mul, pow_one]
    rw [h1, h2]
    have hω : 1 + ω ^ 2 + ω = 0 := by
      have hdiff : (ω - 1) * (1 + ω ^ 2 + ω) = 0 := by
        calc
          (ω - 1) * (1 + ω ^ 2 + ω) = ω ^ 3 - 1 := by ring
          _ = 1 - 1 := by rw [ω_cube]
          _ = 0 := sub_self 1
      have hne : ω - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact Complex.exp_ne_one_of_ne_zero (by norm_num)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    rw [hω, mul_zero]
  · -- n = 3k+2 : coefficient vanishes
    unfold airyCoeff
    rw [airyCoeff_two_mod_three, zero_mul, zero_mul, zero_mul]

end Complex

/-- Airy layer. -/
def I (α : ℂ) (ħ : ℝ) : ℂ :=
  2 * π * (ħ ^ (1 / 3 : ℝ) : ℝ) * Complex.airyAi (-α / (ħ ^ (2 / 3 : ℝ) : ℝ))

/-- Connection identity for the Airy layer. -/
theorem airy_connection (α : ℂ) (ħ : ℝ) (_hħ : 0 < ħ) :
    I α ħ + Complex.ω * I (Complex.ω * α) ħ + Complex.ω ^ 2 * I (Complex.ω ^ 2 * α) ħ = 0 := by
  unfold I
  set c : ℂ := 2 * π * (ħ ^ (1 / 3 : ℝ) : ℝ)
  set d : ℂ := (ħ ^ (2 / 3 : ℝ) : ℝ)
  set z : ℂ := -α / d
  have h1 : -(Complex.ω * α) / d = Complex.ω * z := by simp only [z]; ring
  have h2 : -(Complex.ω ^ 2 * α) / d = Complex.ω ^ 2 * z := by simp only [z]; ring
  rw [h1, h2]
  have hconn := Complex.airyAi_connection z
  calc
    c * Complex.airyAi z + Complex.ω * (c * Complex.airyAi (Complex.ω * z)) +
      Complex.ω ^ 2 * (c * Complex.airyAi (Complex.ω ^ 2 * z))
    = c * (Complex.airyAi z + Complex.ω * Complex.airyAi (Complex.ω * z) +
      Complex.ω ^ 2 * Complex.airyAi (Complex.ω ^ 2 * z)) := by ring
    _ = c * 0 := by rw [hconn]
    _ = 0 := mul_zero c
