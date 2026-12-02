/-
The "only if" direction of Zhi-Wei Sun's Conjecture 1.1 (Electronic Research Archive 28 (2020),
1273–1342, equations (1.98) and (1.99)) fails as printed.

The statement below is the audited statement of Conjecture 1.1 in
LuminaBench/solved-conjectures (solves/ramanujan-criterion/Spec.lean, commit 34d19249) with one
change: the connective between the two sides, `↔` there, is `→` here.

Parts of this file are adapted from LuminaBench/solved-conjectures, MIT License,
Copyright (c) 2026 LuminaBench.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
set_option autoImplicit false

#check (show Prop from
  ¬ ∀ (a : ℕ → ℤ) (b c m : ℤ) (r : ℕ) (d : ℕ → ℕ),
    let w := fun k : ℕ => (((b : ℚ) * k + c) * (a k : ℚ)) / (m : ℚ)^k
    b*c*m ≠ 0 →
    Summable (fun k => (w k : ℝ)) →
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    1 ≤ r → r ≤ 3 → (∀ i < r, 0 < d i) →
    (∀ i < r, ∀ j < r, i ≠ j → Irrational (Real.sqrt ((d i : ℝ) / d j))) →
    ((∃ l : ℕ → ℚ, (∀ i < r, l i ≠ 0) ∧
      ∑' k, (w k : ℝ) = (∑ i ∈ Finset.range r, (l i : ℝ) * Real.sqrt (d i)) / Real.pi) →
     ∃ (D : ℕ → ℕ) (C : ℕ → ℚ) (e : ℕ → ℤ),
       (∀ i < r, D i = d i) ∧ (∀ i < 3, 0 < D i) ∧
       (∀ i < r, C i ≠ 0) ∧
       (∀ i < r, (e i = 1 ∨ e i = -1) ∧ (¬ IsSquare (d i) → e i = -1)) ∧
       (r = 1 → e 0 = 1 → C 1 = 0 ∧ C 2 = 0) ∧
       ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ m * ∏ i ∈ Finset.range r, (d i : ℤ) →
         (∀ i < 3, ¬ p ∣ (C i).den) →
         ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
           ((∑ k ∈ Finset.range p, w k) - p *
             ∑ i ∈ Finset.range 3, C i * (jacobiSym ((if i < r then e i else 1) * (D i : ℤ)) p : ℚ)) *
               (v : ℚ) = (p : ℚ)^2 * u))

private noncomputable def stepSize (n : ℕ) : ℝ :=
  2 * (n:ℝ)^2 * (n+1) / 2^n

private noncomputable def digit (x : ℝ) (n : ℕ) : ℤ := ⌊x / stepSize n⌋

private noncomputable def coeff (x : ℝ) (k : ℕ) : ℤ :=
  if k=0 then 1 else if k=1 then 1 + 6*digit x 2 else
    (k+1:ℤ)*(k+2)*digit x (k+1) - 2*(k:ℤ)^2*digit x k - 1

private noncomputable def total (x : ℝ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((k+1:ℚ)*(coeff x k : ℚ)) / 2^k

private noncomputable def explicitValue (x : ℝ) (n : ℕ) : ℚ :=
  (2*(n:ℚ)^2*(n+1)*digit x n + 2*(n+2)) / 2^n

private noncomputable def termR (x : ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ)+1) * (coeff x k : ℝ) / 2^k

private lemma sum_formula (x : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    total x n = explicitValue x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [total, explicitValue, coeff, Finset.sum_range_succ]
    ring
  | succ n hn ih =>
    change (∑ k ∈ Finset.range (n+1), _) = _
    rw [Finset.sum_range_succ, ← total, ih]
    simp only [coeff, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      explicitValue, pow_succ (2:ℚ) n]
    push_cast
    field_simp
    ring

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < stepSize n := by
  unfold stepSize
  positivity

private lemma rounded_bounds (x : ℝ) (n : ℕ) (hn : 0 < n) :
    x - stepSize n ≤ stepSize n * digit x n ∧ stepSize n * digit x n ≤ x := by
  have hpos := step_pos hn
  have hl := (le_div_iff₀ hpos).mp (Int.floor_le (x / stepSize n))
  have hu := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (x / stepSize n))
  change x - stepSize n ≤ stepSize n * (⌊x/stepSize n⌋:ℤ) ∧
    stepSize n * (⌊x/stepSize n⌋:ℤ) ≤ x
  constructor <;> nlinarith

private lemma cubic_decay (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^k / 2^n) Filter.atTop (nhds 0) := by
  simpa [div_pow,div_eq_mul_inv] using
    tendsto_pow_const_mul_const_pow_of_lt_one k (r:=1/2) (by norm_num) (by norm_num)

private lemma step_limit : Filter.Tendsto stepSize Filter.atTop (nhds 0) := by
  have h := ((cubic_decay 3).add (cubic_decay 2)).const_mul 2
  norm_num only [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold stepSize
  ring

private lemma real_limit (x : ℝ) :
    Filter.Tendsto (fun n => (total x n : ℝ)) Filter.atTop (nhds x) := by
  have hr : Filter.Tendsto (fun n => stepSize n * digit x n) Filter.atTop (nhds x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => x - stepSize n)
      (h := fun _ => x) (by simpa using (tendsto_const_nhds (x:=x)).sub step_limit) tendsto_const_nhds
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (rounded_bounds x n hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn using (rounded_bounds x n hn).2
  have ht := ((cubic_decay 1).const_mul 2).add ((cubic_decay 0).const_mul 4)
  norm_num only [add_zero,mul_zero] at ht
  have hh := hr.add ht
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [sum_formula x n hn]
  unfold explicitValue stepSize
  push_cast
  ring

private lemma total_cast (x : ℝ) (n : ℕ) :
    (total x n : ℝ) = ∑ k ∈ Finset.range n, termR x k := by
  unfold total termR
  push_cast
  rfl

private lemma coeff_bound (x : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    |(coeff x k : ℝ)| ≤ ((k:ℝ)+1)*(k+2) + 2*(k:ℝ)^2 + 1 := by
  let e (j : ℕ) : ℝ := digit x j - x/stepSize j
  have he (j : ℕ) : -1 ≤ e j ∧ e j ≤ 0 := by
    have hl := Int.floor_le (x/stepSize j)
    have hu := Int.lt_floor_add_one (x/stepSize j)
    dsimp [e, digit]
    constructor <;> linarith
  have hc : (coeff x k : ℝ) = ((k:ℝ)+1)*(k+2)*e (k+1) - 2*(k:ℝ)^2*e k - 1 := by
    simp only [coeff, if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega)]
    dsimp [e,stepSize]
    push_cast
    rw [pow_succ (2:ℝ) k]
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    field_simp
    ring
  have hu := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ((k:ℝ)+1)*(k+2) by positivity) (he (k+1)).2
  have hl := mul_le_mul_of_nonneg_left (he (k+1)).1 (show 0 ≤ ((k:ℝ)+1)*(k+2) by positivity)
  have hv := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(k:ℝ)^2 by positivity) (he k).2
  have hw := mul_le_mul_of_nonneg_left (he k).1 (show 0 ≤ 2*(k:ℝ)^2 by positivity)
  rw [hc, abs_le]
  constructor <;> nlinarith

private lemma summable_terms (x : ℝ) : Summable (termR x) := by
  have hg : Summable (fun k : ℕ => 12 * ((k:ℝ)^3 * (1/2:ℝ)^k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 3 (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left 12
  apply Summable.of_norm_bounded_eventually_nat hg
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hb := coeff_bound x k hk
  have hpoly : ((k:ℝ)+1) * (((k:ℝ)+1)*(k+2) + 2*(k:ℝ)^2 + 1) ≤ 12 * (k:ℝ)^3 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    push_cast
    nlinarith [sq_nonneg (j:ℝ), (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (sq_nonneg (j:ℝ))]
  have hk1 : (0:ℝ) ≤ (k:ℝ)+1 := by positivity
  have h2 : (0:ℝ) < 2^k := by positivity
  rw [Real.norm_eq_abs]
  unfold termR
  rw [abs_div, abs_mul, abs_of_nonneg hk1, abs_of_pos h2]
  have hnum : ((k:ℝ)+1) * |(coeff x k : ℝ)| ≤ 12 * (k:ℝ)^3 :=
    le_trans (mul_le_mul_of_nonneg_left hb hk1) hpoly
  calc ((k:ℝ)+1) * |(coeff x k : ℝ)| / 2^k ≤ 12 * (k:ℝ)^3 / 2^k :=
        div_le_div_of_nonneg_right hnum (le_of_lt h2)
    _ = 12 * ((k:ℝ)^3 * (1/2:ℝ)^k) := by
        rw [one_div, inv_pow]
        ring

private lemma tsum_terms (x : ℝ) : ∑' k, termR x k = x := by
  have hs := (summable_terms x).hasSum.tendsto_sum_nat
  have hl : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, termR x k) Filter.atTop (nhds x) := by
    simpa [total_cast] using real_limit x
  exact tendsto_nhds_unique hs hl

private lemma no_congruence (x : ℝ) (C : ℕ → ℚ) (J : ℕ → ℤ) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hN : (C 0).den * (C 1).den * (C 2).den < p) (u v : ℤ) (hv : ¬ (p:ℤ) ∣ v)
    (h : (total x p - (p:ℚ) * ∑ i ∈ Finset.range 3, C i * (J i : ℚ)) * (v:ℚ) = (p:ℚ)^2 * u) :
    False := by
  let Y : ℤ := 2^(p-1)
  have hpw : (2:ℚ)^p = 2*(Y:ℚ) := by
    have h : p = (p-1)+1 := by omega
    conv_lhs => rw [h,pow_succ]
    simp [Y,mul_comm]
  have hy : (Y:ℚ) ≠ 0 := by dsimp [Y]; positivity
  have hE : total x p * (Y:ℚ) = (p:ℚ)^2*(p+1)*digit x p + p + 2 := by
    rw [sum_formula x p (by omega), explicitValue, hpw]
    field_simp
    ring
  have hC0 : C 0 * ((C 0).den : ℚ) = (C 0).num := Rat.mul_den_eq_num (C 0)
  have hC1 : C 1 * ((C 1).den : ℚ) = (C 1).num := Rat.mul_den_eq_num (C 1)
  have hC2 : C 2 * ((C 2).den : ℚ) = (C 2).num := Rat.mul_den_eq_num (C 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have key : (((p:ℤ)^2*(p+1)*digit x p + p + 2) * ((C 0).den * (C 1).den * (C 2).den : ℕ) * v
      - p * ((C 0).num * (C 1).den * (C 2).den * J 0 + (C 1).num * (C 0).den * (C 2).den * J 1
        + (C 2).num * (C 0).den * (C 1).den * J 2) * Y * v : ℤ)
      = (p:ℤ)^2 * u * Y * ((C 0).den * (C 1).den * (C 2).den : ℕ) := by
    have hq : ((((p:ℚ)^2*(p+1)*digit x p + p + 2) * ((C 0).den * (C 1).den * (C 2).den) * v
      - p * ((C 0).num * (C 1).den * (C 2).den * J 0 + (C 1).num * (C 0).den * (C 2).den * J 1
        + (C 2).num * (C 0).den * (C 1).den * J 2) * Y * v : ℚ))
      = (p:ℚ)^2 * u * Y * ((C 0).den * (C 1).den * (C 2).den) := by
      linear_combination ((Y:ℚ) * ((C 0).den * (C 1).den * (C 2).den)) * h
        - (((C 0).den * (C 1).den * (C 2).den : ℚ) * v) * hE
        + ((p:ℚ) * Y * v) * (((C 1).den * (C 2).den * J 0 : ℚ) * hC0
          + ((C 0).den * (C 2).den * J 1 : ℚ) * hC1 + ((C 0).den * (C 1).den * J 2 : ℚ) * hC2)
    exact_mod_cast hq
  have hdvd : (p:ℤ) ∣ ((2 * ((C 0).den * (C 1).den * (C 2).den) : ℕ) : ℤ) * v := by
    refine ⟨(p:ℤ) * u * Y * ((C 0).den * (C 1).den * (C 2).den : ℕ)
      - (p:ℤ)*(p+1)*digit x p * ((C 0).den * (C 1).den * (C 2).den : ℕ) * v
      - ((C 0).den * (C 1).den * (C 2).den : ℕ) * v
      + ((C 0).num * (C 1).den * (C 2).den * J 0 + (C 1).num * (C 0).den * (C 2).den * J 1
        + (C 2).num * (C 0).den * (C 1).den * J 2) * Y * v, ?_⟩
    push_cast
    push_cast at key
    linear_combination key
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpi.dvd_or_dvd hdvd with h1 | h1
  · have h2 := Int.natCast_dvd_natCast.mp h1
    have hNpos : 0 < (C 0).den * (C 1).den * (C 2).den :=
      Nat.mul_pos (Nat.mul_pos (C 0).den_pos (C 1).den_pos) (C 2).den_pos
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h4 | h4
    · have := Nat.le_of_dvd (by decide) h4
      omega
    · have := Nat.le_of_dvd hNpos h4
      omega
  · exact hv h1

theorem result :
  ¬ ∀ (a : ℕ → ℤ) (b c m : ℤ) (r : ℕ) (d : ℕ → ℕ),
    let w := fun k : ℕ => (((b : ℚ) * k + c) * (a k : ℚ)) / (m : ℚ)^k
    b*c*m ≠ 0 →
    Summable (fun k => (w k : ℝ)) →
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    1 ≤ r → r ≤ 3 → (∀ i < r, 0 < d i) →
    (∀ i < r, ∀ j < r, i ≠ j → Irrational (Real.sqrt ((d i : ℝ) / d j))) →
    ((∃ l : ℕ → ℚ, (∀ i < r, l i ≠ 0) ∧
      ∑' k, (w k : ℝ) = (∑ i ∈ Finset.range r, (l i : ℝ) * Real.sqrt (d i)) / Real.pi) →
     ∃ (D : ℕ → ℕ) (C : ℕ → ℚ) (e : ℕ → ℤ),
       (∀ i < r, D i = d i) ∧ (∀ i < 3, 0 < D i) ∧
       (∀ i < r, C i ≠ 0) ∧
       (∀ i < r, (e i = 1 ∨ e i = -1) ∧ (¬ IsSquare (d i) → e i = -1)) ∧
       (r = 1 → e 0 = 1 → C 1 = 0 ∧ C 2 = 0) ∧
       ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ m * ∏ i ∈ Finset.range r, (d i : ℤ) →
         (∀ i < 3, ¬ p ∣ (C i).den) →
         ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
           ((∑ k ∈ Finset.range p, w k) - p *
             ∑ i ∈ Finset.range 3, C i * (jacobiSym ((if i < r then e i else 1) * (D i : ℤ)) p : ℚ)) *
               (v : ℚ) = (p : ℚ)^2 * u)
:= by
  intro hc
  let x : ℝ := 1/Real.pi
  have hnot : ¬ ∃ A y : ℤ, ∀ n : ℕ, coeff x n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * y^(n-k) := by
    rintro ⟨A,y,hh⟩
    have h1 := hh 1
    norm_num [coeff, Finset.sum_range_succ, Nat.choose] at h1
    have hd : (2:ℤ) ∣ 1 := ⟨A*(2*y+4) - 3*digit x 2, by linear_combination h1⟩
    norm_num at hd
  have hh := hc (coeff x) 1 1 2 1 (fun _ => 1) (by decide)
    (by
      have hs : Summable (fun k : ℕ => termR x k) := summable_terms x
      simp only [termR] at hs
      simpa using hs) hnot (by decide) (by decide)
    (by simp) (by intro i hi j hj h; omega)
    ⟨fun _ => 1, by simp, by simpa [termR, x] using tsum_terms x⟩
  obtain ⟨D, C, e, _, _, _, _, _, hprime⟩ := hh
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes ((C 0).den * (C 1).den * (C 2).den + 4)
  have hden : ∀ i < 3, ¬ p ∣ (C i).den := by
    intro i hi hdiv
    have h0 := (C 0).den_pos
    have h1 := (C 1).den_pos
    have h2 := (C 2).den_pos
    have hle := Nat.le_of_dvd (C i).den_pos hdiv
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · nlinarith [Nat.mul_pos h1 h2, Nat.le_mul_of_pos_right (C 0).den (Nat.mul_pos h1 h2)]
    · nlinarith [Nat.mul_pos h0 h2, Nat.mul_pos h0 h1]
    · nlinarith [Nat.mul_pos h0 h1]
  have hm : ¬ (p:ℤ) ∣ (2:ℤ) * ∏ i ∈ Finset.range 1, (((fun _ : ℕ => (1:ℕ)) i : ℕ) : ℤ) := by
    intro hdiv
    have h2 : (p:ℤ) ∣ ((2:ℕ):ℤ) := by simpa using hdiv
    have := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp h2)
    omega
  obtain ⟨u, v, hv, heq⟩ := hprime p hpp (by omega) hm hden
  exact no_congruence x C (fun i => jacobiSym ((if i < 1 then e i else 1) * (D i : ℤ)) p) p hpp
    (by omega) (by omega) u v hv (by simpa [total] using heq)

#print axioms result
