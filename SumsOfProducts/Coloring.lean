import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# An Explicit 2-Coloring of `ℕ` Avoiding Monochromatic Infinite `FS ∪ FP`

We define a completely explicit, computable 2-coloring `coloring : ℕ → Fin 2` based purely on
the binary representation and 2-adic valuation of `n`:

- Let `e n := Nat.log 2 n` so `2 ^ e n ≤ n < 2 ^ (e n + 1)`.
- Let `nearestExp n` be `e n` if `2 * n < 3 * 2 ^ e n`, else `e n + 1`, and let
  `distPow2 n := |n - 2 ^ nearestExp n|`.
- **Middle zone** (`32 * distPow2 n ≥ 2 ^ nearestExp n`, i.e., `n` is bounded away from
  powers of `2`, roughly `[33/32 · 2^k, 31/16 · 2^k]`): color `n` by `e n % 2`.
- **Near-power-of-2 zone** (`32 * distPow2 n < 2 ^ nearestExp n`):
  - If `distPow2 n = 0` (exact power of `2`) or `n` is odd (`padicValNat 2 n = 0`), color `0`.
  - Otherwise, compare the relative proximity gap `gap n := nearestExp n - Nat.log 2 (distPow2 n)`
    with `padicValNat 2 n`: color `1` if `padicValNat 2 n < gap n`, and `0` otherwise.
-/

namespace SumsOfProducts

/-- Exponent of the power of `2` nearest to `n` (breaking ties upward at `3/2 · 2^k`). -/
def nearestExp (n : ℕ) : ℕ :=
  let e := Nat.log 2 n
  if 2 * n < 3 * 2 ^ e then e else e + 1

/-- Unsigned distance from `n` to `2 ^ nearestExp n`. -/
def distPow2 (n : ℕ) : ℕ :=
  let e := Nat.log 2 n
  if 2 * n < 3 * 2 ^ e then n - 2 ^ e else 2 ^ (e + 1) - n

/-- Explicit computable 2-coloring of `ℕ` witnessing the negation of Erdős Problem #1198. -/
def coloring (n : ℕ) : Fin 2 :=
  if 32 * distPow2 n ≥ 2 ^ nearestExp n then
    ⟨(Nat.log 2 n) % 2, Nat.mod_lt _ (by decide)⟩
  else if distPow2 n = 0 ∨ padicValNat 2 n = 0 then
    0
  else if padicValNat 2 n < nearestExp n - Nat.log 2 (distPow2 n) then
    1
  else
    0

/-! ### Basic Properties of `nearestExp`, `distPow2`, and `coloring` -/

lemma natLog2_eq {n k : ℕ} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log 2 n = k := by
  have hn : n ≠ 0 := by
    have : 0 < 2 ^ k := by positivity
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hn⟩)).mpr ⟨hlo, hhi⟩

lemma coloring_pow_two (k : ℕ) : coloring (2 ^ k) = 0 := by
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
  have hlt : 2 * 2 ^ k < 3 * 2 ^ k := by
    have : 0 < 2 ^ k := by positivity
    omega
  have hE : nearestExp (2 ^ k) = k := by
    unfold nearestExp; rw [hlog]; exact if_pos hlt
  have hD : distPow2 (2 ^ k) = 0 := by
    unfold distPow2; rw [hlog]; rw [if_pos hlt]; exact Nat.sub_self _
  unfold coloring
  rw [hE, hD]
  have hnot : ¬ (32 * 0 ≥ 2 ^ k) := by
    have : 0 < 2 ^ k := by positivity
    omega
  rw [if_neg hnot]
  simp

/-- Exact characterization of `nearestExp` and `distPow2` when `n` is within `2^E / 32` of `2^E`. -/
lemma nearestExp_distPow2_of_near {n E : ℕ}
    (hnear : |(n : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / 32) :
    nearestExp n = E ∧
    (distPow2 n : ℝ) = |(n : ℝ) - (2 : ℝ) ^ E| ∧
    32 * distPow2 n < 2 ^ E := by
  have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have hloR : (31 : ℝ) / 32 * (2 : ℝ) ^ E < (n : ℝ) := by
    linarith [(abs_lt.mp hnear).1]
  have hhiR : (n : ℝ) < (33 : ℝ) / 32 * (2 : ℝ) ^ E := by
    linarith [(abs_lt.mp hnear).2]
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := by linarith [mul_pos (by norm_num : (0 : ℝ) < 31 / 32) h2E_pos]
    exact_mod_cast this
  by_cases hge : 2 ^ E ≤ n
  · have hlt2 : n < 2 ^ (E + 1) := by
      have hR : (n : ℝ) < (2 : ℝ) ^ (E + 1) := by
        rw [pow_succ]; linarith
      exact_mod_cast hR
    have hlog : Nat.log 2 n = E := natLog2_eq hge hlt2
    have h32 : 2 * n < 3 * 2 ^ E := by
      have hR : (2 : ℝ) * (n : ℝ) < 3 * (2 : ℝ) ^ E := by linarith
      exact_mod_cast hR
    have hE : nearestExp n = E := by
      unfold nearestExp; rw [hlog]; exact if_pos h32
    have hD : distPow2 n = n - 2 ^ E := by
      unfold distPow2; rw [hlog]; exact if_pos h32
    have hDR : (distPow2 n : ℝ) = |(n : ℝ) - (2 : ℝ) ^ E| := by
      rw [hD, Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
      have hsub : (0 : ℝ) ≤ (n : ℝ) - (2 : ℝ) ^ E := by
        have : ((2 ^ E : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        push_cast at this; linarith
      rw [abs_of_nonneg hsub]
    have h32D : 32 * distPow2 n < 2 ^ E := by
      have hR : (32 : ℝ) * (distPow2 n : ℝ) < (2 : ℝ) ^ E := by rw [hDR]; linarith
      exact_mod_cast hR
    exact ⟨hE, hDR, h32D⟩
  · push Not at hge
    have hE_pos : 1 ≤ E := by
      by_contra hE0
      have hEq : E = 0 := by omega
      rw [hEq, pow_zero] at hge
      omega
    obtain ⟨k, rfl⟩ : ∃ k, E = k + 1 := ⟨E - 1, by omega⟩
    have h2k_le : 2 ^ k ≤ n := by
      have hR : (2 : ℝ) ^ k ≤ (n : ℝ) := by
        rw [pow_succ] at hloR; linarith
      exact_mod_cast hR
    have hlog : Nat.log 2 n = k := natLog2_eq h2k_le hge
    have h32 : ¬ (2 * n < 3 * 2 ^ k) := by
      have hR : (3 : ℝ) * (2 : ℝ) ^ k ≤ 2 * (n : ℝ) := by
        rw [pow_succ] at hloR; linarith
      have hN : 3 * 2 ^ k ≤ 2 * n := by exact_mod_cast hR
      omega
    have hE : nearestExp n = k + 1 := by
      unfold nearestExp; rw [hlog]; exact if_neg h32
    have hD : distPow2 n = 2 ^ (k + 1) - n := by
      unfold distPow2; rw [hlog]; exact if_neg h32
    have hDR : (distPow2 n : ℝ) = |(n : ℝ) - (2 : ℝ) ^ (k + 1)| := by
      rw [hD, Nat.cast_sub (le_of_lt hge), Nat.cast_pow, Nat.cast_ofNat]
      have hsub : (n : ℝ) - (2 : ℝ) ^ (k + 1) ≤ 0 := by
        have : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hge
        push_cast at this; linarith
      rw [abs_of_nonpos hsub]; ring
    have h32D : 32 * distPow2 n < 2 ^ (k + 1) := by
      have hR : (32 : ℝ) * (distPow2 n : ℝ) < (2 : ℝ) ^ (k + 1) := by rw [hDR]; linarith
      exact_mod_cast hR
    exact ⟨hE, hDR, h32D⟩

lemma coloring_near_odd {n E : ℕ}
    (hnear : |(n : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / 32)
    (hodd : n % 2 = 1) : coloring n = 0 := by
  obtain ⟨hE, _, h32D⟩ := nearestExp_distPow2_of_near hnear
  have hv : padicValNat 2 n = 0 := by
    rw [padicValNat.eq_zero_iff]
    right; right
    omega
  unfold coloring
  rw [hE]
  have hnot : ¬ (32 * distPow2 n ≥ 2 ^ E) := by omega
  simp [hnot, hv]

lemma coloring_near_zero_of_le {n E : ℕ}
    (hnear : |(n : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / 32)
    (_ : n ≠ 2 ^ E)
    (hle : E - Nat.log 2 (distPow2 n) ≤ padicValNat 2 n) :
    coloring n = 0 := by
  obtain ⟨hE, hDR, h32D⟩ := nearestExp_distPow2_of_near hnear
  unfold coloring
  rw [hE]
  have hnot : ¬ (32 * distPow2 n ≥ 2 ^ E) := by omega
  rw [if_neg hnot]
  split_ifs with h0 hlt
  · rfl
  · omega
  · rfl

lemma coloring_near_one_of_lt {n E : ℕ}
    (hnear : |(n : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / 32)
    (hne : n ≠ 2 ^ E)
    (hv_pos : 0 < padicValNat 2 n)
    (hlt : padicValNat 2 n < E - Nat.log 2 (distPow2 n)) :
    coloring n = 1 := by
  obtain ⟨hE, hDR, h32D⟩ := nearestExp_distPow2_of_near hnear
  have hD_pos : distPow2 n ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hDR
    have habs : (n : ℝ) - (2 : ℝ) ^ E = 0 := abs_eq_zero.mp hDR.symm
    have heqR : (n : ℝ) = (2 : ℝ) ^ E := by linarith
    have heqN : n = 2 ^ E := by exact_mod_cast heqR
    exact hne heqN
  unfold coloring
  rw [hE]
  have hnot : ¬ (32 * distPow2 n ≥ 2 ^ E) := by omega
  have hv_ne : padicValNat 2 n ≠ 0 := by omega
  simp [hnot, hD_pos, hv_ne, hlt]

/-! ### Middle-Zone Characterization -/

lemma rat_lt_rpow_two_inv16 : (33 : ℝ) / 32 < (2 : ℝ) ^ ((1 : ℝ) / 16) := by
  have hr : ((2 : ℝ) ^ ((1 : ℝ) / 16)) ^ (16 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1 : ((33 : ℝ) / 32) ^ (16 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 16)) ^ (16 : ℕ) := by
    rw [hr]; norm_num
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (by positivity) hle 16
  linarith

lemma rpow_two_15_16_lt_rat : (2 : ℝ) ^ ((15 : ℝ) / 16) < (31 : ℝ) / 16 := by
  have hr : ((2 : ℝ) ^ ((15 : ℝ) / 16)) ^ (16 : ℕ) = (2 : ℝ) ^ (15 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1 : ((2 : ℝ) ^ ((15 : ℝ) / 16)) ^ (16 : ℕ) < ((31 : ℝ) / 16) ^ (16 : ℕ) := by
    rw [hr]; norm_num
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (by positivity) hle 16
  linarith

lemma coloring_middle_of_rpow {n k : ℕ}
    (hlo : (2 : ℝ) ^ k * (2 : ℝ) ^ ((1 : ℝ) / 16) < (n : ℝ))
    (hhi : (n : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ ((15 : ℝ) / 16)) :
    coloring n = ⟨k % 2, Nat.mod_lt _ (by decide)⟩ := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlo_rat : (33 : ℝ) / 32 * (2 : ℝ) ^ k < (n : ℝ) := by
    have := mul_lt_mul_of_pos_left rat_lt_rpow_two_inv16 h2k_pos
    linarith
  have hhi_rat : (n : ℝ) < (31 : ℝ) / 16 * (2 : ℝ) ^ k := by
    have := mul_lt_mul_of_pos_left rpow_two_15_16_lt_rat h2k_pos
    linarith
  have h2k_le : 2 ^ k ≤ n := by
    have : (2 : ℝ) ^ k ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hlt_2k1 : n < 2 ^ (k + 1) := by
    have : (n : ℝ) < (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith
    exact_mod_cast this
  have hlog : Nat.log 2 n = k := natLog2_eq h2k_le hlt_2k1
  have hzone : 32 * distPow2 n ≥ 2 ^ nearestExp n := by
    unfold distPow2 nearestExp
    rw [hlog]
    dsimp only
    split_ifs with h32
    · have hR : (2 : ℝ) ^ k ≤ 32 * ((n : ℝ) - (2 : ℝ) ^ k) := by linarith
      have hN : 2 ^ k ≤ 32 * (n - 2 ^ k) := by
        have hsub : ((n - 2 ^ k : ℕ) : ℝ) = (n : ℝ) - (2 : ℝ) ^ k := by
          rw [Nat.cast_sub h2k_le, Nat.cast_pow, Nat.cast_ofNat]
        have hR' : ((2 ^ k : ℕ) : ℝ) ≤ ((32 * (n - 2 ^ k) : ℕ) : ℝ) := by
          push_cast; rw [hsub]; linarith
        exact_mod_cast hR'
      exact hN
    · have hR : (2 : ℝ) ^ (k + 1) ≤ 32 * ((2 : ℝ) ^ (k + 1) - (n : ℝ)) := by
        rw [pow_succ]; linarith
      have hN : 2 ^ (k + 1) ≤ 32 * (2 ^ (k + 1) - n) := by
        have hsub : ((2 ^ (k + 1) - n : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - (n : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt_2k1), Nat.cast_pow, Nat.cast_ofNat]
        have hR' : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((32 * (2 ^ (k + 1) - n) : ℕ) : ℝ) := by
          push_cast; rw [hsub]; linarith
        exact_mod_cast hR'
      exact hN
  unfold coloring
  rw [if_pos hzone]
  ext
  simp [hlog]

end SumsOfProducts
