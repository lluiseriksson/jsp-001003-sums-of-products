import SumsOfProducts.Coloring
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Disproof of Erdős Problem #1198 (JSP-001003)

We prove that the explicit computable 2-coloring `SumsOfProducts.coloring : ℕ → Fin 2` admits no
strictly increasing sequence `a : ℕ → ℕ` with `0 < a 0` whose finite sums of `≥ 2` terms and
finite products of `≥ 2` terms are all monochromatic (`no_monochromatic_FS_FP`).

As an immediate corollary, we obtain `erdos_1198`, matching the exact statement of
Erdős Problem #1198 (`JSP-001003`).
-/

open scoped BigOperators
open Filter Topology Finset

namespace SumsOfProducts

/-! ### 1. Elementary Arithmetic & Combinatorial Helpers -/

private lemma abs_div_sub_one_mul {x y : ℝ} (hy : 0 < y) :
    |x / y - 1| * y = |x - y| := by
  calc |x / y - 1| * y = |x / y - 1| * |y| := by rw [abs_of_pos hy]
    _ = |(x / y - 1) * y| := (abs_mul _ _).symm
    _ = |x - y| := by congr 1; field_simp

/-- For every `θ ∈ (0, 1)`, multiples `m * θ` (`m ≥ 2`) hit both `(2q + 1/16, 2q + 15/16)`
    and `(2q + 17/16, 2q + 31/16)`. -/
private lemma exists_mul_in_zones_unit {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ m q : ℕ, 2 ≤ m ∧
      2 * (q : ℝ) + 1 / 16 < (m : ℝ) * θ ∧ (m : ℝ) * θ < 2 * (q : ℝ) + 15 / 16) ∧
    (∃ m q : ℕ, 2 ≤ m ∧
      2 * (q : ℝ) + 17 / 16 < (m : ℝ) * θ ∧ (m : ℝ) * θ < 2 * (q : ℝ) + 31 / 16) := by
  by_cases hle : θ ≤ 1 / 2
  · constructor
    · refine ⟨⌊33 / (16 * θ)⌋₊ + 1, 1, ?_, ?_, ?_⟩
      · have hge : (4 : ℝ) ≤ 33 / (16 * θ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hfl : 4 ≤ ⌊33 / (16 * θ)⌋₊ := Nat.le_floor hge
        omega
      · have hlt := Nat.lt_floor_add_one (33 / (16 * θ))
        have hmul := mul_lt_mul_of_pos_right hlt h0
        have heq : 33 / (16 * θ) * θ = 33 / 16 := by field_simp
        push_cast at hmul ⊢
        linarith
      · have hle_fl : (⌊33 / (16 * θ)⌋₊ : ℝ) ≤ 33 / (16 * θ) := Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle_fl (le_of_lt h0)
        have heq : 33 / (16 * θ) * θ = 33 / 16 := by field_simp
        push_cast
        linarith
    · refine ⟨⌊17 / (16 * θ)⌋₊ + 1, 0, ?_, ?_, ?_⟩
      · have hge : (2 : ℝ) ≤ 17 / (16 * θ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hfl : 2 ≤ ⌊17 / (16 * θ)⌋₊ := Nat.le_floor hge
        omega
      · have hlt := Nat.lt_floor_add_one (17 / (16 * θ))
        have hmul := mul_lt_mul_of_pos_right hlt h0
        have heq : 17 / (16 * θ) * θ = 17 / 16 := by field_simp
        push_cast at hmul ⊢
        linarith
      · have hle_fl : (⌊17 / (16 * θ)⌋₊ : ℝ) ≤ 17 / (16 * θ) := Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle_fl (le_of_lt h0)
        have heq : 17 / (16 * θ) * θ = 17 / 16 := by field_simp
        push_cast
        linarith
  · push Not at hle
    by_cases hmid : θ ≤ 9 / 16
    · constructor
      · refine ⟨5, 1, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
      · refine ⟨3, 0, by omega, ?_, ?_⟩ <;> norm_num <;> linarith
    · push Not at hmid
      let γ : ℝ := 1 - θ
      have hγ0 : 0 < γ := by linarith
      have hγhi : γ < 7 / 16 := by linarith
      let m : ℕ := ⌊33 / (16 * γ)⌋₊ + 1
      have hm_ge5 : 5 ≤ m := by
        have hge : (4 : ℝ) ≤ 33 / (16 * γ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hfl : 4 ≤ ⌊33 / (16 * γ)⌋₊ := Nat.le_floor hge
        omega
      have hmγ_lo : 33 / 16 < (m : ℝ) * γ := by
        have hlt := Nat.lt_floor_add_one (33 / (16 * γ))
        have hmul := mul_lt_mul_of_pos_right hlt hγ0
        have heq : 33 / (16 * γ) * γ = 33 / 16 := by field_simp
        dsimp only [m]; push_cast at hmul ⊢; linarith
      have hm1γ_hi : ((m + 1 : ℕ) : ℝ) * γ < 47 / 16 := by
        have hle_fl : (⌊33 / (16 * γ)⌋₊ : ℝ) ≤ 33 / (16 * γ) := Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle_fl (le_of_lt hγ0)
        have heq : 33 / (16 * γ) * γ = 33 / 16 := by field_simp
        dsimp only [m]; push_cast; linarith
      have hm_bounds : ((m - 3 : ℕ) : ℝ) + 1 / 16 < (m : ℝ) * θ ∧
          (m : ℝ) * θ < ((m - 3 : ℕ) : ℝ) + 15 / 16 := by
        have hsub : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hθ : (m : ℝ) * θ = (m : ℝ) - (m : ℝ) * γ := by dsimp only [γ]; ring
        have hmγ_hi : (m : ℝ) * γ < 47 / 16 := by push_cast at hm1γ_hi; linarith
        rw [hsub, hθ]
        constructor <;> linarith
      have hm1_bounds : ((m - 2 : ℕ) : ℝ) + 1 / 16 < ((m + 1 : ℕ) : ℝ) * θ ∧
          ((m + 1 : ℕ) : ℝ) * θ < ((m - 2 : ℕ) : ℝ) + 15 / 16 := by
        have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hθ : ((m + 1 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * γ := by
          dsimp only [γ]; ring
        have hm1γ_lo : 33 / 16 < ((m + 1 : ℕ) : ℝ) * γ := by push_cast; linarith
        push_cast at hm1γ_hi hm1γ_lo
        rw [hsub, hθ]; push_cast
        constructor <;> linarith
      by_cases hpar : (m - 3) % 2 = 0
      · have hq0 : ((m - 3 : ℕ) : ℝ) = 2 * (((m - 3) / 2 : ℕ) : ℝ) := by
          have : m - 3 = 2 * ((m - 3) / 2) := by omega
          exact_mod_cast this
        have hq1 : ((m - 2 : ℕ) : ℝ) = 2 * (((m - 3) / 2 : ℕ) : ℝ) + 1 := by
          have : m - 2 = 2 * ((m - 3) / 2) + 1 := by omega
          exact_mod_cast this
        constructor
        · refine ⟨m, (m - 3) / 2, by omega, ?_, ?_⟩ <;> linarith [hm_bounds.1, hm_bounds.2, hq0]
        · refine ⟨m + 1, (m - 3) / 2, by omega, ?_, ?_⟩ <;> linarith [hm1_bounds.1, hm1_bounds.2, hq1]
      · have hq1 : ((m - 3 : ℕ) : ℝ) = 2 * (((m - 3) / 2 : ℕ) : ℝ) + 1 := by
          have : m - 3 = 2 * ((m - 3) / 2) + 1 := by omega
          exact_mod_cast this
        have hq0 : ((m - 2 : ℕ) : ℝ) = 2 * (((m - 2) / 2 : ℕ) : ℝ) := by
          have : m - 2 = 2 * ((m - 2) / 2) := by omega
          exact_mod_cast this
        constructor
        · refine ⟨m + 1, (m - 2) / 2, by omega, ?_, ?_⟩ <;> linarith [hm1_bounds.1, hm1_bounds.2, hq0]
        · refine ⟨m, (m - 3) / 2, by omega, ?_, ?_⟩ <;> linarith [hm_bounds.1, hm_bounds.2, hq1]

/-- For every `β ∈ (0, 2) \ {1}`, multiples `m * β` (`m ≥ 2`) hit both the even middle zone
    `(2q + 1/16, 2q + 15/16)` and the odd middle zone `(2q + 17/16, 2q + 31/16)`. -/
lemma exists_mul_in_even_and_odd_zone {β : ℝ} (h0 : 0 < β) (h2 : β < 2) (hne : β ≠ 1) :
    (∃ m q : ℕ, 2 ≤ m ∧
      2 * (q : ℝ) + 1 / 16 < (m : ℝ) * β ∧ (m : ℝ) * β < 2 * (q : ℝ) + 15 / 16) ∧
    (∃ m q : ℕ, 2 ≤ m ∧
      2 * (q : ℝ) + 17 / 16 < (m : ℝ) * β ∧ (m : ℝ) * β < 2 * (q : ℝ) + 31 / 16) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exists_mul_in_zones_unit h0 hlt
  · have ⟨⟨m0, q0, hm0, h0lo, h0hi⟩, ⟨m1, q1, hm1, h1lo, h1hi⟩⟩ :=
      exists_mul_in_zones_unit (θ := 2 - β) (by linarith) (by linarith)
    constructor
    · have hq1_le : q1 + 2 ≤ m1 := by
        have hlt : 2 * (q1 : ℝ) + 17 / 16 < (m1 : ℝ) := by nlinarith
        have hN : 2 * q1 + 1 < m1 := by
          by_contra h
          push Not at h
          have : (m1 : ℝ) ≤ 2 * (q1 : ℝ) + 1 := by exact_mod_cast h
          linarith
        omega
      refine ⟨m1, m1 - q1 - 1, hm1, ?_, ?_⟩
      · have hsub : ((m1 - q1 - 1 : ℕ) : ℝ) = (m1 : ℝ) - (q1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
        have hm1_exp : (m1 : ℝ) * (2 - β) = 2 * (m1 : ℝ) - (m1 : ℝ) * β := by ring
        rw [hsub]; linarith
      · have hsub : ((m1 - q1 - 1 : ℕ) : ℝ) = (m1 : ℝ) - (q1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
        have hm1_exp : (m1 : ℝ) * (2 - β) = 2 * (m1 : ℝ) - (m1 : ℝ) * β := by ring
        rw [hsub]; linarith
    · have hq0_le : q0 + 1 ≤ m0 := by
        have hlt : 2 * (q0 : ℝ) + 1 / 16 < (m0 : ℝ) := by nlinarith
        have hN : 2 * q0 < m0 := by
          by_contra h
          push Not at h
          have : (m0 : ℝ) ≤ 2 * (q0 : ℝ) := by exact_mod_cast h
          linarith
        omega
      refine ⟨m0, m0 - q0 - 1, hm0, ?_, ?_⟩
      · have hsub : ((m0 - q0 - 1 : ℕ) : ℝ) = (m0 : ℝ) - (q0 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
        have hm0_exp : (m0 : ℝ) * (2 - β) = 2 * (m0 : ℝ) - (m0 : ℝ) * β := by ring
        rw [hsub]; linarith
      · have hsub : ((m0 - q0 - 1 : ℕ) : ℝ) = (m0 : ℝ) - (q0 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
        have hm0_exp : (m0 : ℝ) * (2 - β) = 2 * (m0 : ℝ) - (m0 : ℝ) * β := by ring
        rw [hsub]; linarith

/-- Elementary perturbation bound for finite products `∏ i ∈ s, (1 + ε i)`. -/
lemma prod_one_add_bound (s : Finset ℕ) (ε : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hε : ∀ i ∈ s, |ε i| ≤ δ) (hsmall : 2 * (s.card : ℝ) * δ ≤ 1) :
    |(∏ i ∈ s, (1 + ε i)) - 1| ≤ 2 * (s.card : ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha] at hsmall ⊢
    push_cast at hsmall ⊢
    have hsmall_s : 2 * (s.card : ℝ) * δ ≤ 1 := by nlinarith
    have hP := ih (fun i hi => hε i (Finset.mem_insert_of_mem hi)) hsmall_s
    have ha_bd : |ε a| ≤ δ := hε a (Finset.mem_insert_self a s)
    let P : ℝ := ∏ i ∈ s, (1 + ε i)
    have hP_abs : |P| ≤ 1 + |P - 1| := by
      have := abs_add_le (P - 1) 1
      have h1 : P - 1 + 1 = P := by ring
      rw [h1, abs_one] at this
      linarith
    have h1 : |(1 + ε a) * P - 1| = |(P - 1) + ε a * P| := by congr 1; ring
    rw [h1]
    have h2 : |(P - 1) + ε a * P| ≤ |P - 1| + |ε a| * |P| := by
      calc |(P - 1) + ε a * P| ≤ |P - 1| + |ε a * P| := abs_add_le _ _
        _ = |P - 1| + |ε a| * |P| := by rw [abs_mul]
    have h3 : |ε a| * |P| ≤ δ * (1 + 2 * (s.card : ℝ) * δ) := by
      have hP1 : |P| ≤ 1 + 2 * (s.card : ℝ) * δ := by linarith
      exact mul_le_mul ha_bd hP1 (abs_nonneg P) hδ
    have h4 : 2 * (s.card : ℝ) * δ * δ ≤ δ := by nlinarith
    nlinarith

/-- Extract a strictly increasing subsequence from an infinitely-often predicate. -/
lemma exists_strictMono_subseq_of_frequently {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, P (φ r) := by
  choose next hnext_ge hnext_P using hP
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    change φ n < next (φ n + 1)
    have := hnext_ge (φ n + 1)
    omega
  have hprop : ∀ r, P (φ r) := fun r => by
    cases r with
    | zero => exact hnext_P 0
    | succ k => exact hnext_P (φ k + 1)
  exact ⟨φ, hmono, hprop⟩

/-! ### 2. 2-Adic Valuation Helpers -/

lemma padicValNat_two_eq_of_odd_mul {v u : ℕ} (hu : u % 2 = 1) :
    padicValNat 2 (2 ^ v * u) = v := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2v : 2 ^ v ≠ 0 := by positivity
  have hu0 : u ≠ 0 := by omega
  rw [padicValNat.mul h2v hu0, padicValNat.prime_pow]
  have hvu : padicValNat 2 u = 0 := by
    rw [padicValNat.eq_zero_iff]; right; right; omega
  omega

lemma exists_odd_part {n : ℕ} (hn : 0 < n) :
    ∃ u : ℕ, u % 2 = 1 ∧ n = 2 ^ padicValNat 2 n * u := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 n
  have hdvd : 2 ^ v ∣ n := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, ?_, hu⟩
  by_contra hnot
  have heven : 2 ∣ u := by omega
  obtain ⟨w, hw⟩ := heven
  have hdvd2 : 2 ^ (v + 1) ∣ n := by
    refine ⟨w, ?_⟩
    rw [hu, hw, pow_succ]; ring
  have hle := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp hdvd2
  omega

lemma padicValNat_add_of_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt : padicValNat 2 a < padicValNat 2 b) :
    padicValNat 2 (a + b) = padicValNat 2 a := by
  obtain ⟨u, hu, ha_eq⟩ := exists_odd_part ha
  obtain ⟨w, _, hb_eq⟩ := exists_odd_part hb
  set va := padicValNat 2 a
  set vb := padicValNat 2 b
  obtain ⟨d, hd⟩ : ∃ d, vb = va + d + 1 := ⟨vb - va - 1, by omega⟩
  have hsum : a + b = 2 ^ va * (u + 2 ^ (d + 1) * w) := by
    rw [ha_eq, hb_eq, hd, pow_add, pow_add]; ring
  have hodd : (u + 2 ^ (d + 1) * w) % 2 = 1 := by
    have hev : 2 ∣ 2 ^ (d + 1) * w := ⟨2 ^ d * w, by rw [pow_succ]; ring⟩
    obtain ⟨t, ht⟩ := hev
    rw [ht]; omega
  rw [hsum]
  exact padicValNat_two_eq_of_odd_mul hodd

lemma padicValNat_three_sum_eq {a b c v : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hva : padicValNat 2 a = v) (hvb : padicValNat 2 b = v) (hvc : padicValNat 2 c = v) :
    padicValNat 2 (a + b + c) = v := by
  obtain ⟨ua, hua, ha_eq⟩ := exists_odd_part ha
  obtain ⟨ub, hub, hb_eq⟩ := exists_odd_part hb
  obtain ⟨uc, huc, hc_eq⟩ := exists_odd_part hc
  rw [hva] at ha_eq; rw [hvb] at hb_eq; rw [hvc] at hc_eq
  have hsum : a + b + c = 2 ^ v * (ua + ub + uc) := by
    rw [ha_eq, hb_eq, hc_eq]; ring
  have hodd : (ua + ub + uc) % 2 = 1 := by omega
  rw [hsum]
  exact padicValNat_two_eq_of_odd_mul hodd

lemma padicValNat_sum_min_le_sub {a b c : ℕ} (hab : a < b) :
    min (padicValNat 2 (a + c)) (padicValNat 2 (b + c)) ≤ padicValNat 2 (b - a) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := min (padicValNat 2 (a + c)) (padicValNat 2 (b + c))
  have hka : 2 ^ k ∣ a + c :=
    dvd_trans (Nat.pow_dvd_pow 2 (min_le_left _ _)) pow_padicValNat_dvd
  have hkb : 2 ^ k ∣ b + c :=
    dvd_trans (Nat.pow_dvd_pow 2 (min_le_right _ _)) pow_padicValNat_dvd
  have hdvd : 2 ^ k ∣ b - a := by
    have heq : (b + c) - (a + c) = b - a := by omega
    rw [← heq]
    exact Nat.dvd_sub hkb hka
  exact (padicValNat_dvd_iff_le (by omega : b - a ≠ 0)).mp hdvd

lemma padicValNat_finset_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [padicValNat.mul hfa hprod_ne, ih hfs]

/-! ### 3. Near-Power-of-2 Sum & Product Lemmas -/

/-- If `d r / 2^(nearestExp (d r)) → 1` and `nearestExp (d r) → ∞`, then for fixed `K > 0`
    and `V`, any sufficiently late sum `K + d r` with `1 ≤ v₂(K + d r) ≤ V` has color `1`. -/
private lemma sum_color_one {d : ℕ → ℕ}
    (hd_rel : Tendsto (fun r => (d r : ℝ) / (2 : ℝ) ^ (nearestExp (d r)) - 1) atTop (𝓝 0))
    (hd_E : Tendsto (fun r => nearestExp (d r)) atTop atTop)
    (K V : ℕ) :
    ∀ᶠ r in atTop,
      1 ≤ padicValNat 2 (K + d r) → padicValNat 2 (K + d r) ≤ V →
      coloring (K + d r) = 1 := by
  have hev_rel := (Metric.tendsto_nhds.mp hd_rel) (1 / ((2 : ℝ) ^ (V + 6))) (by positivity)
  have hev_E := (tendsto_atTop.mp hd_E) (Nat.log 2 K + V + 8)
  filter_upwards [hev_rel, hev_E] with r hr_rel hr_E hv_lo hv_hi
  set E := nearestExp (d r)
  have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  rw [Real.dist_eq, sub_zero] at hr_rel
  have hdr_near : |(d r : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 6) := by
    have hmul := mul_lt_mul_of_pos_right hr_rel h2E_pos
    rw [abs_div_sub_one_mul h2E_pos, one_div_mul_eq_div] at hmul
    exact hmul
  have hK_lt : (K : ℝ) < (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 6) := by
    have hK1 : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hK1R : (K : ℝ) < (2 : ℝ) ^ (Nat.log 2 K + 1) := by exact_mod_cast hK1
    have hpow : (2 : ℝ) ^ (Nat.log 2 K + 1) * (2 : ℝ) ^ (V + 6) ≤ (2 : ℝ) ^ E := by
      rw [← pow_add]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : Nat.log 2 K + 1 + (V + 6) ≤ E)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (V + 6) by positivity]
  have hsum_near_tight : |((K + d r : ℕ) : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 5) := by
    have htri : |((K + d r : ℕ) : ℝ) - (2 : ℝ) ^ E| ≤ (K : ℝ) + |(d r : ℝ) - (2 : ℝ) ^ E| := by
      push_cast
      calc |(K : ℝ) + (d r : ℝ) - (2 : ℝ) ^ E| = |(K : ℝ) + ((d r : ℝ) - (2 : ℝ) ^ E)| := by ring_nf
        _ ≤ |(K : ℝ)| + |(d r : ℝ) - (2 : ℝ) ^ E| := abs_add_le _ _
        _ = (K : ℝ) + |(d r : ℝ) - (2 : ℝ) ^ E| := by rw [abs_of_nonneg (Nat.cast_nonneg K)]
    have hhalf : (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 6) + (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 6) =
        (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 5) := by rw [pow_succ]; ring
    linarith
  have hsum_near32 : |((K + d r : ℕ) : ℝ) - (2 : ℝ) ^ E| < (2 : ℝ) ^ E / 32 := by
    have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (V + 5) := by
      have : 2 ^ 5 ≤ 2 ^ (V + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hdiv := div_le_div_of_nonneg_left (le_of_lt h2E_pos) (by norm_num : (0 : ℝ) < 32) h32
    linarith
  have hne_pow : K + d r ≠ 2 ^ E := by
    intro heq
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hvE : padicValNat 2 (K + d r) = E := by rw [heq, padicValNat.prime_pow]
    omega
  obtain ⟨_, hDR, _⟩ := nearestExp_distPow2_of_near hsum_near32
  have hD_lt : distPow2 (K + d r) < 2 ^ (E - (V + 5)) := by
    have hR : (distPow2 (K + d r) : ℝ) < (2 : ℝ) ^ (E - (V + 5)) := by
      rw [hDR]
      have hpow : (2 : ℝ) ^ E / (2 : ℝ) ^ (V + 5) = (2 : ℝ) ^ (E - (V + 5)) := by
        rw [div_eq_iff (by positivity), ← pow_add]
        congr 1; omega
      linarith
    exact_mod_cast hR
  have hlogD : Nat.log 2 (distPow2 (K + d r)) < E - (V + 5) := by
    by_cases hD0 : distPow2 (K + d r) = 0
    · rw [hD0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow (by norm_num) hD0).mpr hD_lt
  exact coloring_near_one_of_lt hsum_near32 hne_pow hv_lo (by omega)

/-- Product proximity-gap upper bound: multiplying `u 0` (not an exact power of `2`) by `M`
    sufficiently late near-powers-of-2 `u j` freezes the proximity gap at `≤ gap(u 0) + 1`. -/
private lemma prod_gap_bound {u : ℕ → ℕ}
    (hu_rel : Tendsto (fun r => (u r : ℝ) / (2 : ℝ) ^ (nearestExp (u r)) - 1) atTop (𝓝 0))
    (hu_E : Tendsto (fun r => nearestExp (u r)) atTop atTop)
    (hu0_ne : u 0 ≠ 2 ^ nearestExp (u 0))
    (hu0_small : |(u 0 : ℝ) / (2 : ℝ) ^ (nearestExp (u 0)) - 1| < 1 / 128)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ r ≥ R,
      let S := Finset.Ico r (r + M)
      let P := u 0 * ∏ j ∈ S, u j
      let Etot := nearestExp (u 0) + ∑ j ∈ S, nearestExp (u j)
      |(P : ℝ) - (2 : ℝ) ^ Etot| < (2 : ℝ) ^ Etot / 32 ∧
      P ≠ 2 ^ Etot ∧
      Etot - Nat.log 2 (distPow2 P) ≤ nearestExp (u 0) - Nat.log 2 (distPow2 (u 0)) + 1 := by
  set E0 := nearestExp (u 0)
  have h2E0_pos : (0 : ℝ) < (2 : ℝ) ^ E0 := by positivity
  have hu0_near : |(u 0 : ℝ) - (2 : ℝ) ^ E0| < (2 : ℝ) ^ E0 / 32 := by
    have hmul := mul_lt_mul_of_pos_right hu0_small h2E0_pos
    rw [abs_div_sub_one_mul h2E0_pos] at hmul
    linarith
  obtain ⟨_, hD0R, _⟩ := nearestExp_distPow2_of_near hu0_near
  let ε₀ : ℝ := (u 0 : ℝ) / (2 : ℝ) ^ E0 - 1
  have hε₀_pos : 0 < |ε₀| := by
    rw [abs_pos]
    intro h0
    have heqR : (u 0 : ℝ) = (2 : ℝ) ^ E0 := by
      dsimp only [ε₀] at h0
      have h1 : (u 0 : ℝ) / (2 : ℝ) ^ E0 = 1 := by linarith
      exact (div_eq_one_iff_eq (ne_of_gt h2E0_pos)).mp h1
    exact hu0_ne (by exact_mod_cast heqR)
  let δ : ℝ := min (1 / (4 * (M : ℝ))) (|ε₀| / (16 * (M : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hu_rel) δ hδ_pos)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp hu_E) 1)
  refine ⟨max 1 (max R₁ R₂), le_max_left _ _, fun r hr => ?_⟩
  dsimp only
  set S := Finset.Ico r (r + M)
  set P := u 0 * ∏ j ∈ S, u j
  set Es := ∑ j ∈ S, nearestExp (u j)
  set Etot := E0 + Es
  have hS_card : S.card = M := by simp [S]
  have hEs_pos : 1 ≤ Es := by
    have hmem : r ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hr_ge1 : 1 ≤ nearestExp (u r) := hR₂ r (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr)
    calc 1 ≤ nearestExp (u r) := hr_ge1
      _ ≤ ∑ j ∈ S, nearestExp (u j) :=
        Finset.single_le_sum (f := fun j => nearestExp (u j)) (fun _ _ => Nat.zero_le _) hmem
  let ε : ℕ → ℝ := fun j => (u j : ℝ) / (2 : ℝ) ^ (nearestExp (u j)) - 1
  have hε_bd : ∀ j ∈ S, |ε j| ≤ δ := fun j hj => by
    have hjR1 : R₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hr (Finset.mem_Ico.mp hj).1)
    have h := hR₁ j hjR1
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt h
  have hsmall_M : 2 * (S.card : ℝ) * δ ≤ 1 := by
    rw [hS_card]
    have hδ1 : δ ≤ 1 / (4 * (M : ℝ)) := min_le_left _ _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have : 2 * (M : ℝ) * (1 / (4 * (M : ℝ))) = 1 / 2 := by field_simp; ring
    nlinarith
  set Pprod := ∏ j ∈ S, (1 + ε j)
  have hPprod_tight : |Pprod - 1| ≤ |ε₀| / 8 := by
    have hPprod := prod_one_add_bound S ε (le_of_lt hδ_pos) hε_bd hsmall_M
    rw [hS_card] at hPprod
    have hδ2 : δ ≤ |ε₀| / (16 * (M : ℝ)) := min_le_right _ _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have : 2 * (M : ℝ) * (|ε₀| / (16 * (M : ℝ))) = |ε₀| / 8 := by field_simp; ring
    nlinarith
  have hP_ratio : (P : ℝ) / (2 : ℝ) ^ Etot = (1 + ε₀) * Pprod := by
    dsimp only [Pprod]
    have h1 : ∀ j, (1 + ε j) = (u j : ℝ) / (2 : ℝ) ^ (nearestExp (u j)) := fun j => by
      dsimp only [ε]; ring
    have h0 : 1 + ε₀ = (u 0 : ℝ) / (2 : ℝ) ^ E0 := by dsimp only [ε₀]; ring
    simp_rw [h1, h0]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hP_cast : (P : ℝ) = (u 0 : ℝ) * ∏ j ∈ S, (u j : ℝ) := by simp [P]
    rw [hP_cast, pow_add]
    ring
  have h1e0_lt : |1 + ε₀| ≤ 3 / 2 := by
    have := abs_add_le (1 : ℝ) ε₀
    rw [abs_one] at this
    linarith [hu0_small]
  have hrem : |(1 + ε₀) * (Pprod - 1)| < |ε₀| / 4 := by
    rw [abs_mul]
    have hle : |1 + ε₀| * |Pprod - 1| ≤ (3 / 2 : ℝ) * (|ε₀| / 8) :=
      mul_le_mul h1e0_lt hPprod_tight (abs_nonneg _) (by norm_num)
    linarith
  have hdiff_eq : (P : ℝ) / (2 : ℝ) ^ Etot - 1 = ε₀ + (1 + ε₀) * (Pprod - 1) := by
    rw [hP_ratio]; ring
  have hratio_hi : |(P : ℝ) / (2 : ℝ) ^ Etot - 1| < 5 / 4 * |ε₀| := by
    rw [hdiff_eq]
    calc |ε₀ + (1 + ε₀) * (Pprod - 1)| ≤ |ε₀| + |(1 + ε₀) * (Pprod - 1)| := abs_add_le _ _
      _ < 5 / 4 * |ε₀| := by linarith
  have hratio_lo : 3 / 4 * |ε₀| < |(P : ℝ) / (2 : ℝ) ^ Etot - 1| := by
    have htri : |ε₀| ≤ |(P : ℝ) / (2 : ℝ) ^ Etot - 1| + |(1 + ε₀) * (Pprod - 1)| := by
      have heq : ε₀ = ((P : ℝ) / (2 : ℝ) ^ Etot - 1) - (1 + ε₀) * (Pprod - 1) := by linarith [hdiff_eq]
      calc |ε₀| = |((P : ℝ) / (2 : ℝ) ^ Etot - 1) - (1 + ε₀) * (Pprod - 1)| := congrArg abs heq
        _ ≤ |(P : ℝ) / (2 : ℝ) ^ Etot - 1| + |(1 + ε₀) * (Pprod - 1)| := abs_sub _ _
    linarith
  have h2Etot_pos : (0 : ℝ) < (2 : ℝ) ^ Etot := by positivity
  have hP_near : |(P : ℝ) - (2 : ℝ) ^ Etot| < (2 : ℝ) ^ Etot / 32 := by
    have hlt32 : |(P : ℝ) / (2 : ℝ) ^ Etot - 1| < 1 / 32 := by linarith [hratio_hi, hu0_small]
    have hmul := mul_lt_mul_of_pos_right hlt32 h2Etot_pos
    rw [abs_div_sub_one_mul h2Etot_pos] at hmul; linarith
  have hP_ne : P ≠ 2 ^ Etot := by
    intro heq
    have heqR : (P : ℝ) = (2 : ℝ) ^ Etot := by exact_mod_cast heq
    have h0 : |(P : ℝ) / (2 : ℝ) ^ Etot - 1| = 0 := by
      rw [heqR, div_self (ne_of_gt h2Etot_pos), sub_self, abs_zero]
    linarith [hratio_lo, hε₀_pos]
  obtain ⟨_, hDPR, _⟩ := nearestExp_distPow2_of_near hP_near
  have hD0_pos : distPow2 (u 0) ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hD0R
    have heqR : (u 0 : ℝ) = (2 : ℝ) ^ E0 := by linarith [abs_eq_zero.mp hD0R.symm]
    exact hu0_ne (by exact_mod_cast heqR)
  have hD0_ge : (2 : ℝ) ^ (Nat.log 2 (distPow2 (u 0))) ≤ (distPow2 (u 0) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hD0_pos
  have hDP_ge : 2 ^ (Es + Nat.log 2 (distPow2 (u 0)) - 1) ≤ distPow2 P := by
    have hR1 : (3 / 4 : ℝ) * (2 : ℝ) ^ Es * (distPow2 (u 0) : ℝ) < (distPow2 P : ℝ) := by
      rw [hDPR]
      have hmul := mul_lt_mul_of_pos_right hratio_lo h2Etot_pos
      rw [abs_div_sub_one_mul h2Etot_pos] at hmul
      have h2 : |ε₀| * (2 : ℝ) ^ E0 = |(u 0 : ℝ) - (2 : ℝ) ^ E0| := abs_div_sub_one_mul h2E0_pos
      have heq2 : |ε₀| * (2 : ℝ) ^ Etot = (2 : ℝ) ^ Es * (distPow2 (u 0) : ℝ) := by
        calc |ε₀| * (2 : ℝ) ^ Etot = (2 : ℝ) ^ Es * (|ε₀| * (2 : ℝ) ^ E0) := by
              dsimp only [Etot]; rw [pow_add]; ring
          _ = (2 : ℝ) ^ Es * (distPow2 (u 0) : ℝ) := by rw [h2, hD0R]
      linarith
    have hR2 : (2 : ℝ) ^ (Es + Nat.log 2 (distPow2 (u 0)) - 1) ≤ (distPow2 P : ℝ) := by
      have hpow : (2 : ℝ) ^ (Es + Nat.log 2 (distPow2 (u 0)) - 1) * 2 =
          (2 : ℝ) ^ Es * (2 : ℝ) ^ (Nat.log 2 (distPow2 (u 0))) := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      have h34 : (2 : ℝ) ^ (Es + Nat.log 2 (distPow2 (u 0)) - 1) ≤
          (3 / 4 : ℝ) * (2 : ℝ) ^ Es * (2 : ℝ) ^ (Nat.log 2 (distPow2 (u 0))) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ Es * (2 : ℝ) ^ (Nat.log 2 (distPow2 (u 0))) := by positivity
        have hassoc : (3 / 4 : ℝ) * (2 : ℝ) ^ Es * (2 : ℝ) ^ (Nat.log 2 (distPow2 (u 0))) =
            (3 / 4 : ℝ) * ((2 : ℝ) ^ Es * (2 : ℝ) ^ (Nat.log 2 (distPow2 (u 0)))) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hD0_ge (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ Es)
      linarith
    exact_mod_cast hR2
  have hlogDP : Es + Nat.log 2 (distPow2 (u 0)) - 1 ≤ Nat.log 2 (distPow2 P) :=
    Nat.le_log_of_pow_le (by norm_num) hDP_ge
  refine ⟨hP_near, hP_ne, ?_⟩
  dsimp only [Etot]
  omega

/-! ### 4. Main Theorem: No Monochromatic Infinite `FS ∪ FP` under `coloring` -/

/-- No strictly increasing sequence `0 < a 0 < a 1 < ...` has all its finite sums (of `≥ 2` terms)
    and finite products (of `≥ 2` terms) monochromatic under `SumsOfProducts.coloring`. -/
theorem no_monochromatic_FS_FP (a : ℕ → ℕ) (ha_mono : StrictMono a) (ha_pos : 0 < a 0)
    (col : Fin 2) :
    ¬ ((∀ T : Finset ℕ, 2 ≤ T.card → coloring (∑ i ∈ T, a i) = col) ∧
       (∀ S : Finset ℕ, 2 ≤ S.card → coloring (∏ i ∈ S, a i) = col)) := by
  rintro ⟨hsum, hprod⟩
  -- Helper: passing to any strictly increasing subsequence preserves all hypotheses.
  have pass_subseq : ∀ (b : ℕ → ℕ), StrictMono b → 0 < b 0 →
      (∀ T : Finset ℕ, 2 ≤ T.card → coloring (∑ i ∈ T, b i) = col) →
      (∀ S : Finset ℕ, 2 ≤ S.card → coloring (∏ i ∈ S, b i) = col) →
      ∀ (φ : ℕ → ℕ), StrictMono φ →
        StrictMono (b ∘ φ) ∧ 0 < (b ∘ φ) 0 ∧
        (∀ T : Finset ℕ, 2 ≤ T.card → coloring (∑ i ∈ T, (b ∘ φ) i) = col) ∧
        (∀ S : Finset ℕ, 2 ≤ S.card → coloring (∏ i ∈ S, (b ∘ φ) i) = col) := by
    intro b hb_m hb_p hbs hbp φ hφ
    refine ⟨hb_m.comp hφ, lt_of_lt_of_le hb_p (hb_m.monotone (Nat.zero_le _)), ?_, ?_⟩
    · intro T hT
      have hcard : (T.image φ).card = T.card := Finset.card_image_of_injective T hφ.injective
      have heq : ∑ i ∈ T.image φ, b i = ∑ i ∈ T, (b ∘ φ) i :=
        Finset.sum_image fun x _ y _ hxy => hφ.injective hxy
      rw [← heq]
      exact hbs (T.image φ) (by omega)
    · intro S hS
      have hcard : (S.image φ).card = S.card := Finset.card_image_of_injective S hφ.injective
      have heq : ∏ i ∈ S.image φ, b i = ∏ i ∈ S, (b ∘ φ) i :=
        Finset.prod_image fun x _ y _ hxy => hφ.injective hxy
      rw [← heq]
      exact hbp (S.image φ) (by omega)
  -- Step 1: Extract a subsequence with convergent binary mantissas `a r / 2^(Nat.log 2 (a r)) → α ∈ [1, 2]`.
  let mant : ℕ → ℝ := fun r => (a r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (a r))
  have hmant_mem : ∀ r : ℕ, mant r ∈ Set.Icc (1 : ℝ) 2 := by
    intro r
    have har : 0 < a r := lt_of_lt_of_le ha_pos (ha_mono.monotone (Nat.zero_le r))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (a r)) := by positivity
    have hlo : (2 : ℝ) ^ (Nat.log 2 (a r)) ≤ (a r : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : a r ≠ 0)
    have hhi : (a r : ℝ) < (2 : ℝ) ^ (Nat.log 2 (a r) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (a r)
    constructor
    · exact (one_le_div h2pos).mpr hlo
    · rw [div_le_iff₀ h2pos]; rw [pow_succ] at hhi; linarith
  obtain ⟨α, hα_mem, φ₁, hφ₁_mono, hmant_tend⟩ := isCompact_Icc.tendsto_subseq hmant_mem
  obtain ⟨ha1_mono, ha1_pos, ha1_sum, ha1_prod⟩ := pass_subseq a ha_mono ha_pos hsum hprod φ₁ hφ₁_mono
  set a₁ := a ∘ φ₁
  -- Step 2: Further pass to a subsequence with constant parity `p := Nat.log 2 (b r) % 2`.
  have hpar_ex : ∃ p : ℕ, p < 2 ∧ ∀ N : ℕ, ∃ r ≥ N, Nat.log 2 (a₁ r) % 2 = p := by
    by_contra hnone
    push Not at hnone
    obtain ⟨N₀, hN₀⟩ := hnone 0 (by omega)
    obtain ⟨N₁, hN₁⟩ := hnone 1 (by omega)
    have hmod := Nat.mod_lt (Nat.log 2 (a₁ (max N₀ N₁))) (by decide : 0 < 2)
    have h0 := hN₀ (max N₀ N₁) (le_max_left _ _)
    have h1 := hN₁ (max N₀ N₁) (le_max_right _ _)
    omega
  obtain ⟨p, hp_lt, hpar_freq⟩ := hpar_ex
  obtain ⟨φ₂, hφ₂_mono, hpar_eq⟩ := exists_strictMono_subseq_of_frequently hpar_freq
  obtain ⟨hb_mono, hb_pos, hb_sum, hb_prod⟩ := pass_subseq a₁ ha1_mono ha1_pos ha1_sum ha1_prod φ₂ hφ₂_mono
  set b := a₁ ∘ φ₂
  have hpar_b : ∀ r, Nat.log 2 (b r) % 2 = p := hpar_eq
  have hb_mant : Tendsto (fun r => (b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) atTop (𝓝 α) :=
    hmant_tend.comp hφ₂_mono.tendsto_atTop
  have hb_all_pos : ∀ r, 0 < b r := fun r => lt_of_lt_of_le hb_pos (hb_mono.monotone (Nat.zero_le r))
  -- Split into Case 1 (`1 < α < 2`) and Case 2 (`α = 1 ∨ α = 2`).
  by_cases hα_mid : 1 < α ∧ α < 2
  · -- CASE 1: `α ∈ (1, 2)` — pure products hit both even and odd middle zones!
    obtain ⟨hα1, hα2⟩ := hα_mid
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let θ : ℝ := Real.log α / Real.log 2
    have hθ0 : 0 < θ := div_pos (Real.log_pos hα1) hlog2_pos
    have hθ1 : θ < 1 := (div_lt_one hlog2_pos).mpr (Real.log_lt_log (by linarith) hα2)
    let β : ℝ := θ + (p : ℝ)
    have hβ0 : 0 < β := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    have hβ2 : β < 2 := by
      have : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
      linarith
    have hβ_ne1 : β ≠ 1 := by
      rcases (show p = 0 ∨ p = 1 by omega) with hp | hp <;> simp [β, hp] <;> linarith
    obtain ⟨⟨m0, q0, hm0, h0lo, h0hi⟩, ⟨m1, q1, hm1, h1lo, h1hi⟩⟩ :=
      exists_mul_in_even_and_odd_zone hβ0 hβ2 hβ_ne1
    -- Helper: given `(m, q, par)` with `2 * q + par + 1/16 < m * β < 2 * q + par + 15/16`,
    -- a late `m`-fold product of `b` has color `⟨par, ...⟩`.
    have hit_color : ∀ (m q par : ℕ) (hpar_lt : par < 2), 2 ≤ m →
        2 * (q : ℝ) + (par : ℝ) + 1 / 16 < (m : ℝ) * β →
        (m : ℝ) * β < 2 * (q : ℝ) + (par : ℝ) + 15 / 16 →
        (⟨par, hpar_lt⟩ : Fin 2) = col := by
      intro m q par hpar_lt hm hlo hhi
      let ε : ℝ := min ((m : ℝ) * β - (2 * (q : ℝ) + (par : ℝ) + 1 / 16))
        ((2 * (q : ℝ) + (par : ℝ) + 15 / 16) - (m : ℝ) * β)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      have hlog_tend : Tendsto (fun r => Real.log ((b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) / Real.log 2)
          atTop (𝓝 θ) :=
        ((Real.continuousAt_log (by linarith)).tendsto.comp hb_mant).div_const (Real.log 2)
      have hev := (Metric.tendsto_nhds.mp hlog_tend) (ε / (m : ℝ)) (div_pos hε_pos (by positivity))
      obtain ⟨R, hR⟩ := eventually_atTop.mp hev
      let S : Finset ℕ := Finset.Ico R (R + m)
      have hS_card : S.card = m := by simp [S]
      have hsum_ge : m * p ≤ ∑ r ∈ S, Nat.log 2 (b r) := by
        calc m * p = ∑ _r ∈ S, p := by simp [hS_card]
          _ ≤ ∑ r ∈ S, Nat.log 2 (b r) := Finset.sum_le_sum fun r _ => by
            have h1 := hpar_b r
            have h2 : Nat.log 2 (b r) % 2 ≤ Nat.log 2 (b r) := Nat.mod_le _ _
            omega
      have hsum_mod : (∑ r ∈ S, Nat.log 2 (b r)) % 2 = (m * p) % 2 := by
        have hcong : ∑ r ∈ S, Nat.log 2 (b r) ≡ ∑ _r ∈ S, p [MOD 2] := by
          clear hsum_ge
          induction S using Finset.induction_on with
          | empty => rfl
          | @insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            have hmx : Nat.log 2 (b x) ≡ p [MOD 2] := by
              change Nat.log 2 (b x) % 2 = p % 2
              rw [hpar_b x, Nat.mod_eq_of_lt hp_lt]
            exact hmx.add ih
        have hconst : ∑ _r ∈ S, p = m * p := by simp [hS_card]
        rw [hconst] at hcong
        exact hcong
      let E0 : ℕ := (∑ r ∈ S, Nat.log 2 (b r)) - m * p
      have hE0_even : E0 % 2 = 0 := by omega
      let K : ℕ := E0 + 2 * q + par
      have hK_mod : K % 2 = par := by omega
      have hK_real : (K : ℝ) = (∑ r ∈ S, (Nat.log 2 (b r) : ℝ)) - (m : ℝ) * (p : ℝ) + 2 * (q : ℝ) + (par : ℝ) := by
        dsimp only [K, E0]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hsum_ge, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      -- Compute `log2 (∏ r ∈ S, b r)`.
      let P : ℕ := ∏ r ∈ S, b r
      have hP_pos : (0 : ℝ) < (P : ℝ) := by
        have : 0 < P := Finset.prod_pos fun r _ => hb_all_pos r
        exact_mod_cast this
      have hlogP : Real.log (P : ℝ) / Real.log 2 =
          (∑ r ∈ S, (Nat.log 2 (b r) : ℝ)) +
          ∑ r ∈ S, Real.log ((b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) / Real.log 2 := by
        have hP_cast : (P : ℝ) = ∏ r ∈ S, (b r : ℝ) := by simp [P]
        rw [hP_cast, Real.log_prod (fun r _ => ne_of_gt (by exact_mod_cast hb_all_pos r)),
          Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hbr : (0 : ℝ) < (b r : ℝ) := by exact_mod_cast hb_all_pos r
        have h2r : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (b r)) := by positivity
        rw [Real.log_div (ne_of_gt hbr) (ne_of_gt h2r), Real.log_pow]
        field_simp
        ring
      have herr : |(∑ r ∈ S, Real.log ((b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) / Real.log 2) - (m : ℝ) * θ| < ε := by
        have hm_eq : (m : ℝ) * θ = ∑ _r ∈ S, θ := by simp [hS_card]
        rw [hm_eq, ← Finset.sum_sub_distrib]
        calc |∑ r ∈ S, (Real.log ((b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) / Real.log 2 - θ)|
            ≤ ∑ r ∈ S, |Real.log ((b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) / Real.log 2 - θ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _r ∈ S, (ε / (m : ℝ)) := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun r hr => ?_
              have hrR : R ≤ r := (Finset.mem_Ico.mp hr).1
              have hdist := hR r hrR
              rwa [Real.dist_eq] at hdist
          _ = ε := by
              rw [Finset.sum_const, hS_card, nsmul_eq_mul]
              have hm_ne : (m : ℝ) ≠ 0 := by positivity
              field_simp
      have hlogP_lo : (K : ℝ) + 1 / 16 < Real.log (P : ℝ) / Real.log 2 := by
        have h1 := (abs_lt.mp herr).1
        have h2 : ε ≤ (m : ℝ) * β - (2 * (q : ℝ) + (par : ℝ) + 1 / 16) := min_le_left _ _
        dsimp only [β] at h2
        linarith [hK_real, hlogP]
      have hlogP_hi : Real.log (P : ℝ) / Real.log 2 < (K : ℝ) + 15 / 16 := by
        have h1 := (abs_lt.mp herr).2
        have h2 : ε ≤ (2 * (q : ℝ) + (par : ℝ) + 15 / 16) - (m : ℝ) * β := min_le_right _ _
        dsimp only [β] at h2
        linarith [hK_real, hlogP]
      have hP_lo : (2 : ℝ) ^ K * (2 : ℝ) ^ ((1 : ℝ) / 16) < (P : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_log hP_pos]
        apply Real.exp_lt_exp.mpr
        have := (lt_div_iff₀ hlog2_pos).mp hlogP_lo
        linarith
      have hP_hi : (P : ℝ) < (2 : ℝ) ^ K * (2 : ℝ) ^ ((15 : ℝ) / 16) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_log hP_pos]
        apply Real.exp_lt_exp.mpr
        have := (div_lt_iff₀ hlog2_pos).mp hlogP_hi
        linarith
      have hcolP := coloring_middle_of_rpow hP_lo hP_hi
      have hcol_eq := hb_prod S (by omega)
      have hfin : (⟨K % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨par, hpar_lt⟩ := by
        ext; exact hK_mod
      rw [← hfin, ← hcolP]
      exact hcol_eq
    have h0 := hit_color m0 q0 0 (by decide) hm0 (by simpa using h0lo) (by simpa using h0hi)
    have h1 := hit_color m1 q1 1 (by decide) hm1 (by push_cast; linarith) (by push_cast; linarith)
    have h01 : (0 : Fin 2) = (1 : Fin 2) := h0.trans h1.symm
    exact absurd h01 (by decide)
  · -- CASE 2: `α = 1` or `α = 2`, so `b r / 2 ^ nearestExp (b r) → 1`!
    have hα_end : α = 1 ∨ α = 2 := by
      have h1 : 1 ≤ α := hα_mem.1
      have h2 : α ≤ 2 := hα_mem.2
      by_cases hlt : 1 < α
      · right; by_contra hne; exact hα_mid ⟨hlt, lt_of_le_of_ne h2 hne⟩
      · left; linarith
    have hrel_tend : Tendsto (fun r => (b r : ℝ) / (2 : ℝ) ^ (nearestExp (b r)) - 1) atTop (𝓝 0) := by
      rcases hα_end with rfl | rfl
      · have hev : ∀ᶠ r in atTop, nearestExp (b r) = Nat.log 2 (b r) := by
          filter_upwards [(Metric.tendsto_nhds.mp hb_mant) (1 / 4) (by norm_num)] with r hr
          rw [Real.dist_eq] at hr
          have hlt : (b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r)) < 3 / 2 := by linarith [(abs_lt.mp hr).2]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (b r)) := by positivity
          have hR : 2 * (b r : ℝ) < 3 * (2 : ℝ) ^ (Nat.log 2 (b r)) := by
            have := (div_lt_iff₀ h2pos).mp hlt; linarith
          have hN : 2 * b r < 3 * 2 ^ Nat.log 2 (b r) := by exact_mod_cast hR
          unfold nearestExp; exact if_pos hN
        have ht : Tendsto (fun r => (b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r)) - 1) atTop (𝓝 0) := by
          simpa using hb_mant.sub (tendsto_const_nhds (x := (1 : ℝ)))
        exact ht.congr' (by filter_upwards [hev] with r hr; rw [hr])
      · have hev : ∀ᶠ r in atTop, nearestExp (b r) = Nat.log 2 (b r) + 1 := by
          filter_upwards [(Metric.tendsto_nhds.mp hb_mant) (1 / 4) (by norm_num)] with r hr
          rw [Real.dist_eq] at hr
          have hgt : 3 / 2 ≤ (b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r)) := by linarith [(abs_lt.mp hr).1]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (b r)) := by positivity
          have hR : 3 * (2 : ℝ) ^ (Nat.log 2 (b r)) ≤ 2 * (b r : ℝ) := by
            have := (le_div_iff₀ h2pos).mp hgt; linarith
          have hN : 3 * 2 ^ Nat.log 2 (b r) ≤ 2 * b r := by exact_mod_cast hR
          unfold nearestExp; exact if_neg (by omega)
        have ht : Tendsto (fun r => (b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r) + 1) - 1) atTop (𝓝 0) := by
          have hdiv : Tendsto (fun r => ((b r : ℝ) / (2 : ℝ) ^ (Nat.log 2 (b r))) / 2 - 1) atTop (𝓝 0) := by
            simpa using (hb_mant.div_const 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
          refine hdiv.congr fun r => ?_
          rw [pow_succ]; ring
        exact ht.congr' (by filter_upwards [hev] with r hr; rw [hr])
    -- Also `nearestExp (b r) → ∞` since `b r → ∞`.
    have hE_tend : Tendsto (fun r => nearestExp (b r)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨2 ^ M, fun r hr => ?_⟩
      have hbr_ge : 2 ^ M ≤ b r := le_trans hr (hb_mono.id_le r)
      have hlog_ge : M ≤ Nat.log 2 (b r) := Nat.le_log_of_pow_le (by norm_num) hbr_ge
      unfold nearestExp
      dsimp only
      split_ifs <;> omega
    -- Pass to a tail where `|b r / 2^(E r) - 1| < 1 / 128` for all `r`.
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hrel_tend) (1 / 128) (by norm_num))
    let shift0 : ℕ → ℕ := fun r => r + R₀
    have hshift0_mono : StrictMono shift0 := fun x y hxy => by dsimp only [shift0]; omega
    obtain ⟨hc_mono, hc_pos, hc_sum, hc_prod⟩ := pass_subseq b hb_mono hb_pos hb_sum hb_prod shift0 hshift0_mono
    set c := b ∘ shift0
    have hc_rel_tend : Tendsto (fun r => (c r : ℝ) / (2 : ℝ) ^ (nearestExp (c r)) - 1) atTop (𝓝 0) :=
      hrel_tend.comp hshift0_mono.tendsto_atTop
    have hc_E_tend : Tendsto (fun r => nearestExp (c r)) atTop atTop :=
      hE_tend.comp hshift0_mono.tendsto_atTop
    have hc_small : ∀ r, |(c r : ℝ) / (2 : ℝ) ^ (nearestExp (c r)) - 1| < 1 / 128 := fun r => by
      have h := hR₀ (r + R₀) (by omega)
      rwa [Real.dist_eq, sub_zero] at h
    have hc_all_pos : ∀ r, 0 < c r := fun r => lt_of_lt_of_le hc_pos (hc_mono.monotone (Nat.zero_le r))
    -- Split Case 2 into Subcase 2a (infinitely many exact powers of 2) and Subcase 2b (almost none).
    by_cases hpow_freq : ∀ N : ℕ, ∃ r ≥ N, c r = 2 ^ nearestExp (c r)
    · -- SUBCASE 2a: Infinitely many terms are exact powers of 2!
      obtain ⟨φ₃, hφ₃_mono, hpow_eq⟩ := exists_strictMono_subseq_of_frequently hpow_freq
      obtain ⟨hd_mono, hd_pos, hd_sum, hd_prod⟩ := pass_subseq c hc_mono hc_pos hc_sum hc_prod φ₃ hφ₃_mono
      set d := c ∘ φ₃
      have hd_pow : ∀ r, d r = 2 ^ nearestExp (d r) := hpow_eq
      have hcol0 : coloring (d 0 * d 1) = 0 := by
        rw [hd_pow 0, hd_pow 1, ← pow_add]
        exact coloring_pow_two _
      have hcol0_eq : (0 : Fin 2) = col := by
        rw [← hcol0]
        have hS := hd_prod ({0, 1} : Finset ℕ) (by decide)
        simpa [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)] using hS
      have hE0_lt_E1 : nearestExp (d 0) < nearestExp (d 1) := by
        have hlt : d 0 < d 1 := hd_mono (by decide)
        rw [hd_pow 0, hd_pow 1] at hlt
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
      have hd_rel : Tendsto (fun r => (d r : ℝ) / (2 : ℝ) ^ (nearestExp (d r)) - 1) atTop (𝓝 0) :=
        hc_rel_tend.comp hφ₃_mono.tendsto_atTop
      have hd_E : Tendsto (fun r => nearestExp (d r)) atTop atTop :=
        hc_E_tend.comp hφ₃_mono.tendsto_atTop
      have hE1_pos : 1 ≤ nearestExp (d 1) := by omega
      have hev1 := sum_color_one hd_rel hd_E (d 1) (nearestExp (d 1))
      have hev2 := (tendsto_atTop.mp hd_E) (nearestExp (d 1) + 1)
      obtain ⟨r, hr_gt1, hr1, hr2⟩ := ((eventually_gt_atTop 1).and (hev1.and hev2)).exists
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hv_d1 : padicValNat 2 (d 1) = nearestExp (d 1) := by
        have h := congrArg (padicValNat 2) (hd_pow 1)
        rwa [padicValNat.prime_pow] at h
      have hv_dr : padicValNat 2 (d r) = nearestExp (d r) := by
        have h := congrArg (padicValNat 2) (hd_pow r)
        rwa [padicValNat.prime_pow] at h
      have hv_sum : padicValNat 2 (d 1 + d r) = nearestExp (d 1) := by
        rw [padicValNat_add_of_lt (lt_of_lt_of_le hd_pos (hd_mono.monotone (Nat.zero_le 1)))
          (lt_of_lt_of_le hd_pos (hd_mono.monotone (Nat.zero_le r))) (by omega)]
        exact hv_d1
      have hcol1 : coloring (d 1 + d r) = 1 := hr1 (by omega) (by omega)
      have hcol1_eq : (1 : Fin 2) = col := by
        rw [← hcol1]
        have hT := hd_sum ({1, r} : Finset ℕ) (by rw [Finset.card_pair (by omega)])
        simpa [Finset.sum_pair (by omega : (1 : ℕ) ≠ r)] using hT
      exact absurd (hcol0_eq.trans hcol1_eq.symm) (by decide)
    · -- SUBCASE 2b: Only finitely many exact powers of 2; drop them!
      push Not at hpow_freq
      obtain ⟨R₁, hR₁⟩ := hpow_freq
      let shift1 : ℕ → ℕ := fun r => r + R₁
      have hshift1_mono : StrictMono shift1 := fun x y hxy => by dsimp only [shift1]; omega
      obtain ⟨hd_mono, hd_pos, hd_sum, hd_prod⟩ := pass_subseq c hc_mono hc_pos hc_sum hc_prod shift1 hshift1_mono
      set d := c ∘ shift1
      have hd_ne_pow : ∀ r, d r ≠ 2 ^ nearestExp (d r) := fun r => hR₁ (r + R₁) (by omega)
      have hd_rel : Tendsto (fun r => (d r : ℝ) / (2 : ℝ) ^ (nearestExp (d r)) - 1) atTop (𝓝 0) :=
        hc_rel_tend.comp hshift1_mono.tendsto_atTop
      have hd_E : Tendsto (fun r => nearestExp (d r)) atTop atTop :=
        hc_E_tend.comp hshift1_mono.tendsto_atTop
      have hd_small : ∀ r, |(d r : ℝ) / (2 : ℝ) ^ (nearestExp (d r)) - 1| < 1 / 128 :=
        fun r => hc_small (r + R₁)
      have hd_all_pos : ∀ r, 0 < d r := fun r => lt_of_lt_of_le hd_pos (hd_mono.monotone (Nat.zero_le r))
      -- Now split Subcase 2b according to whether `padicValNat 2 (d r) → ∞` or not!
      by_cases hv_inf : Tendsto (fun r => padicValNat 2 (d r)) atTop atTop
      · -- SUBCASE 2b(i): `padicValNat 2 (d r) → ∞`!
        obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp hv_inf) 1)
        let shift2 : ℕ → ℕ := fun r => r + R₂
        have hshift2_mono : StrictMono shift2 := fun x y hxy => by dsimp only [shift2]; omega
        obtain ⟨hu_mono, hu_pos, hu_sum, hu_prod⟩ := pass_subseq d hd_mono hd_pos hd_sum hd_prod shift2 hshift2_mono
        set u := d ∘ shift2
        have hu_rel : Tendsto (fun r => (u r : ℝ) / (2 : ℝ) ^ (nearestExp (u r)) - 1) atTop (𝓝 0) :=
          hd_rel.comp hshift2_mono.tendsto_atTop
        have hu_E : Tendsto (fun r => nearestExp (u r)) atTop atTop :=
          hd_E.comp hshift2_mono.tendsto_atTop
        have hu_v_inf : Tendsto (fun r => padicValNat 2 (u r)) atTop atTop :=
          hv_inf.comp hshift2_mono.tendsto_atTop
        have hu_v_ge1 : ∀ r, 1 ≤ padicValNat 2 (u r) := fun r => hR₂ (r + R₂) (by omega)
        have hu_all_pos : ∀ r, 0 < u r := fun r => lt_of_lt_of_le hu_pos (hu_mono.monotone (Nat.zero_le r))
        -- 1. Get color `0` via a 2-fold product `u 0 * u r` for large `r`.
        obtain ⟨Rp, hRp_ge1, hRp_spec⟩ :=
          prod_gap_bound hu_rel hu_E (by simpa [u, shift2] using hd_ne_pow R₂)
            (by simpa [u, shift2] using hd_small R₂) 1 le_rfl
        let G0 := nearestExp (u 0) - Nat.log 2 (distPow2 (u 0))
        obtain ⟨Rv, hRv⟩ := eventually_atTop.mp ((tendsto_atTop.mp hu_v_inf) (G0 + 2))
        let rp := max Rp Rv
        have hP_info := hRp_spec rp (le_max_left _ _)
        dsimp only at hP_info
        have hIco1 : Finset.Ico rp (rp + 1) = {rp} := Nat.Ico_succ_singleton rp
        rw [hIco1, Finset.prod_singleton, Finset.sum_singleton] at hP_info
        have hv_prod : G0 + 1 ≤ padicValNat 2 (u 0 * u rp) := by
          haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          rw [padicValNat.mul (by have := hu_all_pos 0; omega) (by have := hu_all_pos rp; omega)]
          have := hRv rp (le_max_right _ _)
          omega
        have hcol0 : coloring (u 0 * u rp) = 0 :=
          coloring_near_zero_of_le hP_info.1 hP_info.2.1 (le_trans hP_info.2.2 hv_prod)
        have hcol0_eq : (0 : Fin 2) = col := by
          rw [← hcol0]
          have hrp_ne : (0 : ℕ) ≠ rp := by omega
          have hS := hu_prod ({0, rp} : Finset ℕ) (by rw [Finset.card_pair hrp_ne])
          simpa [Finset.prod_pair hrp_ne] using hS
        -- 2. Get color `1` via `u 0 + u r` for large `r`.
        have hev_s := sum_color_one hu_rel hu_E (u 0) (padicValNat 2 (u 0))
        have hev_v := (tendsto_atTop.mp hu_v_inf) (padicValNat 2 (u 0) + 1)
        obtain ⟨rs, hrs_gt0, hrs_s, hrs_v⟩ := ((eventually_gt_atTop 0).and (hev_s.and hev_v)).exists
        have hv_sum : padicValNat 2 (u 0 + u rs) = padicValNat 2 (u 0) :=
          padicValNat_add_of_lt (hu_all_pos 0) (hu_all_pos rs) (by omega)
        have hcol1 : coloring (u 0 + u rs) = 1 :=
          hrs_s (by rw [hv_sum]; exact hu_v_ge1 0) (by omega)
        have hcol1_eq : (1 : Fin 2) = col := by
          rw [← hcol1]
          have hT := hu_sum ({0, rs} : Finset ℕ) (by rw [Finset.card_pair (by omega)])
          simpa [Finset.sum_pair (by omega : (0 : ℕ) ≠ rs)] using hT
        exact absurd (hcol0_eq.trans hcol1_eq.symm) (by decide)
      · -- SUBCASE 2b(ii): `padicValNat 2 (d r)` does NOT tend to `∞`, so some value `v` occurs infinitely often!
        have hv_bdd : ∃ B : ℕ, ∀ N : ℕ, ∃ r ≥ N, padicValNat 2 (d r) < B := by
          rw [tendsto_atTop] at hv_inf
          push Not at hv_inf
          obtain ⟨B, hB⟩ := hv_inf
          exact ⟨B, fun N => frequently_atTop.mp hB N⟩
        obtain ⟨B, hB⟩ := hv_bdd
        have hv_freq : ∃ v < B, ∀ N : ℕ, ∃ r ≥ N, padicValNat 2 (d r) = v := by
          by_contra hnone
          push Not at hnone
          let Nmax := (Finset.range B).sup fun v => if hv : v < B then (hnone v hv).choose else 0
          obtain ⟨r, hrN, hrB⟩ := hB Nmax
          have hge : (hnone (padicValNat 2 (d r)) hrB).choose ≤ Nmax := by
            have hmem : padicValNat 2 (d r) ∈ Finset.range B := Finset.mem_range.mpr hrB
            have hle := Finset.le_sup (f := fun v => if hv : v < B then (hnone v hv).choose else 0) hmem
            simpa [hrB] using hle
          exact (hnone (padicValNat 2 (d r)) hrB).choose_spec r (le_trans hge hrN) rfl
        obtain ⟨v, _, hv_eq_freq⟩ := hv_freq
        obtain ⟨φ₃, hφ₃_mono, hu_v_eq⟩ := exists_strictMono_subseq_of_frequently hv_eq_freq
        obtain ⟨hu_mono, hu_pos, hu_sum, hu_prod⟩ := pass_subseq d hd_mono hd_pos hd_sum hd_prod φ₃ hφ₃_mono
        set u := d ∘ φ₃
        have hu_v : ∀ r, padicValNat 2 (u r) = v := hu_v_eq
        have hu_rel : Tendsto (fun r => (u r : ℝ) / (2 : ℝ) ^ (nearestExp (u r)) - 1) atTop (𝓝 0) :=
          hd_rel.comp hφ₃_mono.tendsto_atTop
        have hu_E : Tendsto (fun r => nearestExp (u r)) atTop atTop :=
          hd_E.comp hφ₃_mono.tendsto_atTop
        have hu_all_pos : ∀ r, 0 < u r := fun r => lt_of_lt_of_le hu_pos (hu_mono.monotone (Nat.zero_le r))
        by_cases hv0 : v = 0
        · -- Sub-subcase `v = 0` (all `u r` odd): `u 0 * u 1` has color `0`, and `u 0 + u r` or `u 1 + u r` has color `1`!
          have hu_odd : ∀ r, u r % 2 = 1 := fun r => by
            have h := hu_v r
            rw [hv0, padicValNat.eq_zero_iff] at h
            have hpos := hu_all_pos r
            rcases h with h2 | h0 | hndvd
            · omega
            · omega
            · omega
          -- 1. `u 0 * u 1` is odd and near `2^(E 0 + E 1)`, hence color `0`.
          have h0_sm : |(u 0 : ℝ) / (2 : ℝ) ^ (nearestExp (u 0)) - 1| < 1 / 128 := hd_small (φ₃ 0)
          have h1_sm : |(u 1 : ℝ) / (2 : ℝ) ^ (nearestExp (u 1)) - 1| < 1 / 128 := hd_small (φ₃ 1)
          set E01 := nearestExp (u 0) + nearestExp (u 1)
          have h2E0_pos : (0 : ℝ) < (2 : ℝ) ^ (nearestExp (u 0)) := by positivity
          have h2E1_pos : (0 : ℝ) < (2 : ℝ) ^ (nearestExp (u 1)) := by positivity
          have h2E01_pos : (0 : ℝ) < (2 : ℝ) ^ E01 := by positivity
          have hprod_near : |((u 0 * u 1 : ℕ) : ℝ) - (2 : ℝ) ^ E01| < (2 : ℝ) ^ E01 / 32 := by
            let x0 : ℝ := (u 0 : ℝ) / (2 : ℝ) ^ (nearestExp (u 0)) - 1
            let x1 : ℝ := (u 1 : ℝ) / (2 : ℝ) ^ (nearestExp (u 1)) - 1
            have hratio : ((u 0 * u 1 : ℕ) : ℝ) / (2 : ℝ) ^ E01 - 1 = x0 + x1 + x0 * x1 := by
              dsimp only [E01, x0, x1]; push_cast; rw [pow_add]; field_simp; ring
            have hbd : |((u 0 * u 1 : ℕ) : ℝ) / (2 : ℝ) ^ E01 - 1| < 1 / 32 := by
              rw [hratio]
              calc |x0 + x1 + x0 * x1| ≤ |x0 + x1| + |x0 * x1| := abs_add_le _ _
                _ ≤ |x0| + |x1| + |x0| * |x1| := by
                    have := abs_add_le x0 x1; rw [abs_mul]; linarith
                _ < 1 / 32 := by nlinarith [abs_nonneg x0, abs_nonneg x1]
            have hmul := mul_lt_mul_of_pos_right hbd h2E01_pos
            rw [abs_div_sub_one_mul h2E01_pos] at hmul; linarith
          have hcol0 : coloring (u 0 * u 1) = 0 :=
            coloring_near_odd hprod_near (by rw [Nat.mul_mod, hu_odd 0, hu_odd 1])
          have hcol0_eq : (0 : Fin 2) = col := by
            rw [← hcol0]
            have hS := hu_prod ({0, 1} : Finset ℕ) (by decide)
            simpa [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)] using hS
          -- 2. For large `r`, one of `u 0 + u r` or `u 1 + u r` has `1 ≤ v₂ ≤ v₂(u 1 - u 0)`, hence color `1`!
          let V := padicValNat 2 (u 1 - u 0)
          have hev0 := sum_color_one hu_rel hu_E (u 0) V
          have hev1 := sum_color_one hu_rel hu_E (u 1) V
          obtain ⟨rs, hrs_gt1, hrs0, hrs1⟩ := ((eventually_gt_atTop 1).and (hev0.and hev1)).exists
          haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hv_s0 : 1 ≤ padicValNat 2 (u 0 + u rs) := by
            have hdvd : 2 ^ 1 ∣ u 0 + u rs := by
              have := hu_odd 0; have := hu_odd rs; omega
            exact (padicValNat_dvd_iff_le (by have := hu_all_pos 0; omega)).mp hdvd
          have hv_s1 : 1 ≤ padicValNat 2 (u 1 + u rs) := by
            have hdvd : 2 ^ 1 ∣ u 1 + u rs := by
              have := hu_odd 1; have := hu_odd rs; omega
            exact (padicValNat_dvd_iff_le (by have := hu_all_pos 1; omega)).mp hdvd
          have hmin := padicValNat_sum_min_le_sub (a := u 0) (b := u 1) (c := u rs) (hu_mono (by decide))
          have hcol1_eq : (1 : Fin 2) = col := by
            rcases le_total (padicValNat 2 (u 0 + u rs)) (padicValNat 2 (u 1 + u rs)) with hle | hle
            · have hv_le : padicValNat 2 (u 0 + u rs) ≤ V := by
                rw [min_eq_left hle] at hmin; exact hmin
              have hcol1 : coloring (u 0 + u rs) = 1 := hrs0 hv_s0 hv_le
              rw [← hcol1]
              have hT := hu_sum ({0, rs} : Finset ℕ) (by rw [Finset.card_pair (by omega)])
              simpa [Finset.sum_pair (by omega : (0 : ℕ) ≠ rs)] using hT
            · have hv_le : padicValNat 2 (u 1 + u rs) ≤ V := by
                rw [min_eq_right hle] at hmin; exact hmin
              have hcol1 : coloring (u 1 + u rs) = 1 := hrs1 hv_s1 hv_le
              rw [← hcol1]
              have hT := hu_sum ({1, rs} : Finset ℕ) (by rw [Finset.card_pair (by omega)])
              simpa [Finset.sum_pair (by omega : (1 : ℕ) ≠ rs)] using hT
          exact absurd (hcol0_eq.trans hcol1_eq.symm) (by decide)
        · -- Sub-subcase `v ≥ 1`: 3-term sum `u 0 + u 1 + u r` has color `1`, and `(M+1)`-fold product has color `0`!
          have hv_pos : 1 ≤ v := by omega
          -- 1. Color `1` from `u 0 + u 1 + u r` (which has `padicValNat 2 = v`).
          have hev_s := sum_color_one hu_rel hu_E (u 0 + u 1) v
          obtain ⟨rs, hrs_gt1, hrs_s⟩ := ((eventually_gt_atTop 1).and hev_s).exists
          have hv_3sum : padicValNat 2 (u 0 + u 1 + u rs) = v :=
            padicValNat_three_sum_eq (hu_all_pos 0) (hu_all_pos 1) (hu_all_pos rs)
              (hu_v_eq 0) (hu_v_eq 1) (hu_v_eq rs)
          have hcol1 : coloring (u 0 + u 1 + u rs) = 1 :=
            hrs_s (by omega) (by omega)
          have hcol1_eq : (1 : Fin 2) = col := by
            rw [← hcol1]
            let T : Finset ℕ := {0, 1, rs}
            have hT_card : T.card = 3 := by
              have h01 : (0 : ℕ) ≠ 1 := by omega
              have h0r : (0 : ℕ) ≠ rs := by omega
              have h1r : (1 : ℕ) ≠ rs := by omega
              simp [T, h01, h0r, h1r]
            have hT := hu_sum T (by omega)
            have hT_val : ∑ i ∈ T, u i = u 0 + u 1 + u rs := by
              have h01 : (0 : ℕ) ≠ 1 := by omega
              have h0r : (0 : ℕ) ≠ rs := by omega
              have h1r : (1 : ℕ) ≠ rs := by omega
              simp [T, h01, h0r, h1r, add_assoc]
            rw [← hT_val]
            exact hT
          -- 2. Color `0` from `P := u 0 * ∏ j ∈ Ico R (R + M), u j` with `M := G0 + 2`.
          let G0 := nearestExp (u 0) - Nat.log 2 (distPow2 (u 0))
          let M := G0 + 2
          obtain ⟨Rp, hRp_ge1, hRp_spec⟩ :=
            prod_gap_bound hu_rel hu_E (hd_ne_pow (φ₃ 0)) (hd_small (φ₃ 0)) M (by omega)
          have hP_info := hRp_spec Rp le_rfl
          dsimp only at hP_info
          set S := Finset.Ico Rp (Rp + M)
          set P := u 0 * ∏ j ∈ S, u j
          have h0_notMem : 0 ∉ S := by simp [S]; omega
          have hP_val : ∏ j ∈ insert 0 S, u j = P := Finset.prod_insert h0_notMem
          have hv_P : G0 + 1 ≤ padicValNat 2 P := by
            rw [← hP_val, padicValNat_finset_prod (insert 0 S) u (fun j _ => by have := hu_all_pos j; omega)]
            simp_rw [hu_v]
            rw [Finset.sum_const, Finset.card_insert_of_notMem h0_notMem]
            have hScard : S.card = M := by simp [S]
            rw [hScard, smul_eq_mul]
            calc G0 + 1 ≤ (M + 1) * 1 := by dsimp only [M]; omega
              _ ≤ (M + 1) * v := Nat.mul_le_mul_left _ hv_pos
          have hcol0 : coloring P = 0 :=
            coloring_near_zero_of_le hP_info.1 hP_info.2.1 (le_trans hP_info.2.2 hv_P)
          have hcol0_eq : (0 : Fin 2) = col := by
            rw [← hcol0, ← hP_val]
            refine hu_prod (insert 0 S) ?_
            rw [Finset.card_insert_of_notMem h0_notMem]
            have hScard : S.card = M := by simp [S]
            omega
          exact absurd (hcol0_eq.trans hcol1_eq.symm) (by decide)

/-! ### 4. Corollary: Exact Disproof of Erdős Problem #1198 (`JSP-001003`) -/

/-- **Erdős Problem #1198 (`JSP-001003`)**:
    There exists a 2-coloring of `ℕ` (namely `SumsOfProducts.coloring`) for which no strictly
    increasing sequence `0 < a 0 < a 1 < ...` has all non-trivial sums of products
    `∑ j, ∏ i ∈ S j, a i` monochromatic. -/
theorem erdos_1198 :
    ¬ ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ (k : ℕ) (S : Fin k → Finset ℕ), 0 < k → (∀ j, (S j).Nonempty) →
        Pairwise (fun j j' => Disjoint (S j) (S j')) → ¬ (k = 1 ∧ ∀ j, #(S j) = 1) →
        c (∑ j, ∏ i ∈ S j, a i) = col := by
  intro hall
  obtain ⟨a, ha_mono, ha_pos, col, hcol⟩ := hall coloring
  refine no_monochromatic_FS_FP a ha_mono ha_pos col ⟨?_, ?_⟩
  · -- Finite sums of `≥ 2` terms: take `k = T.card` and singleton sets `S j = {e j}`.
    intro T hT
    let e := T.equivFin.symm
    let S : Fin T.card → Finset ℕ := fun j => {(e j : ℕ)}
    have hk : 0 < T.card := by omega
    have hne : ∀ j, (S j).Nonempty := fun j => Finset.singleton_nonempty _
    have hdisj : Pairwise (fun j j' => Disjoint (S j) (S j')) := by
      intro j j' hjj'
      rw [Finset.disjoint_singleton]
      intro heq
      exact hjj' (e.injective (Subtype.ext heq))
    have hnot_triv : ¬ (T.card = 1 ∧ ∀ j, #(S j) = 1) := by omega
    have hspec := hcol T.card S hk hne hdisj hnot_triv
    have hsum_eq : (∑ j : Fin T.card, ∏ i ∈ S j, a i) = ∑ i ∈ T, a i := by
      simp only [S, Finset.prod_singleton]
      rw [← Finset.sum_attach T a]
      exact Fintype.sum_equiv e (fun j => a (e j)) (fun x => a x) (fun _ => rfl)
    rwa [hsum_eq] at hspec
  · -- Finite products of `≥ 2` terms: take `k = 1` and `S 0 = U`.
    intro U hU
    let S : Fin 1 → Finset ℕ := fun _ => U
    have hk : 0 < 1 := by omega
    have hne : ∀ j, (S j).Nonempty := fun _ => Finset.card_pos.mp (show 0 < U.card by omega)
    have hdisj : Pairwise (fun j j' => Disjoint (S j) (S j')) := fun j j' hjj' =>
      absurd (Subsingleton.elim j j') hjj'
    have hnot_triv : ¬ (1 = 1 ∧ ∀ j, #(S j) = 1) := by
      rintro ⟨_, h1⟩
      have := h1 0
      dsimp only [S] at this
      omega
    have hspec := hcol 1 S hk hne hdisj hnot_triv
    simpa [S] using hspec

end SumsOfProducts
