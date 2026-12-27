module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Error propagation on a finite window

A local contraction with additive error controls the left endpoint.
Each round uses one more site and discounts the unknown boundary data
by a factor of `q`.
-/

open Filter
open scoped Topology

public section

namespace Pesin

/-- The residual at the left endpoint is bounded by the discounted
boundary bound and the accumulated geometric error. -/
theorem window_bound {q ε D : ℝ} {N : ℕ} {d : ℕ → ℝ}
    (hq : 0 ≤ q) (h1 : q < 1) (he : 0 ≤ ε) (hD : 0 ≤ D)
    (hb : ∀ i, d i ≤ D) (h0 : d 0 ≤ q * max (d 0) (d 1) + ε)
    (hs : ∀ i : ℕ, i + 1 < N →
      d (i+1) ≤ q * max (d i) (max (d (i+1)) (d (i+2))) + ε) :
    d 0 ≤ q ^ N * D + ε / (1 - q) := by
  let E := ε / (1 - q)
  have hp : 0 < 1 - q := sub_pos.mpr h1
  have hE : 0 ≤ E := div_nonneg he hp.le
  have hfix : q * E + ε = E := by
    have h : E * (1 - q) = ε := div_mul_cancel₀ ε hp.ne'
    linarith only [h]
  have bound (k : ℕ) : ∀ i : ℕ, i + k ≤ N → d i ≤ q ^ k * max 0 D + E := by
    induction k with
    | zero =>
      intro i _
      rw [pow_zero, one_mul, max_eq_right hD]
      exact (hb i).trans (le_add_of_nonneg_right hE)
    | succ k ih =>
      intro i hi
      have hstep : q * (q ^ k * max 0 D + E) + ε = q ^ (k+1) * max 0 D + E := by
        rw [mul_add, add_assoc, hfix, pow_succ', mul_assoc]
      rw [← hstep]
      cases i with
      | zero =>
        exact h0.trans (add_le_add_left (mul_le_mul_of_nonneg_left
          (max_le (ih 0 (by omega)) (ih 1 (by omega))) hq) ε)
      | succ i =>
        exact (hs i (by omega)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
          (max_le (ih i (by omega)) (max_le (ih (i+1) (by omega)) (ih (i+2) (by omega)))) hq) ε)
  simpa only [max_eq_right hD, E] using bound N 0 (by omega)

/-- A single horizon and a positive error tolerance work uniformly
for all residual sequences with the given upper bound. -/
theorem window_small {q ε D : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (he : 0 < ε) (hD : 0 ≤ D) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ → ℝ), (∀ i, d i ≤ D) →
      d 0 ≤ q * max (d 0) (d 1) + δ →
      (∀ i : ℕ, i + 1 < N → d (i+1) ≤ q * max (d i) (max (d (i+1)) (d (i+2))) + δ) →
      d 0 ≤ ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).mul_const D
  rw [zero_mul] at h
  obtain ⟨N, hN⟩ := (h.eventually_lt_const (half_pos he)).exists
  have hp := sub_pos.mpr h1
  have hδ := mul_pos (half_pos he) hp
  refine ⟨N, ε / 2 * (1 - q), hδ, fun d hb h0 hs => ?_⟩
  refine (window_bound hq h1 hδ.le hD hb h0 hs).trans ?_
  rw [mul_div_cancel_right₀ _ hp.ne']
  exact (add_le_add_left hN.le _).trans_eq (add_halves ε)

end Pesin
