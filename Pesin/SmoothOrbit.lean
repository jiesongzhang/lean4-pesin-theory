module

public import Pesin.StrictOrbit
public import Pesin.LinearOrbit
public import Pesin.UpdateBound

/-!
# A differentiable local graph in a sequence of moving charts

The weighted orbit stays strictly inside the tube for an interior
horizontal coordinate. Each step can therefore be differentiated
on its own open chart domain.
-/

public section

open Filter Metric
open scoped Topology

namespace Pesin.WeightedChart

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V] [CompleteSpace S] [CompleteSpace V]
    {F : ℕ → S × V → S × V} {B : ℕ → V →L[ℝ] V} {z : ℕ → S × V}
    {g r κ R : ℝ}

local notation "E" => S × V
local notation "D" => (S × V) × (S × V)

/-- The derivative of the orbit at time zero is realized by a bounded
solution of the linearized equations at all times. -/
theorem strict_orbit (H : WeightedChart F B z g r κ R)
    (hd : ∀ n, ContDiffOn ℝ 1 (F n) (ball (z n) (scale (-g) n)))
    {w : S → ℕ → E}
    (hw : ∀ a : S, ‖a‖ ≤ 1 → (w a 0).1 = a)
    (hz : ∀ n, w 0 n = 0)
    (hlip : ∀ a : S, ‖a‖ ≤ 1 → ∀ b : S, ‖b‖ ≤ 1 → ∀ n, dist (w a n) (w b n) ≤ dist a b)
    (heq : ∀ a : S, ‖a‖ ≤ 1 → ∀ n,
      F n (offset g n (z n) (w a n)) = offset g (n+1) (z (n+1)) (w a (n+1)))
    {s : S} (hs : ‖s‖ < 1) :
    ∃ L : ℕ → S →L[ℝ] E, HasStrictFDerivAt (fun a => w a 0) (L 0) s ∧
      (∀ n, ‖L n‖ ≤ 1) ∧ (∀ u, (L 0 u).1 = u) ∧
      ∀ n u, fderiv ℝ (fun p : D =>
        weightedUpdate (F n) (B n) g n (z n) (z (n+1)) p.1 p.2)
        (w s n, w s (n+1)) (L n u, L (n+1) u) = ((L (n+1) u).1, (L n u).2) := by
  let P (n : ℕ) (p : D) := weightedUpdate (F n) (B n) g n (z n) (z (n+1)) p.1 p.2
  let A := fun n => fderiv ℝ (P n) (w s n, w s (n+1))
  let q := max (Real.exp (g-r)) (κ + R * Real.exp (-g))
  have hq : 0 ≤ q := (Real.exp_pos _).le.trans (le_max_left _ _)
  have h1 : q < 1 := max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr H.gap.fast)) H.gap.vertical
  have hws (n : ℕ) : ‖w s n‖ < 1 := by
    have h := hlip s hs.le 0 (by simp) n
    rw [hz, dist_zero_right, dist_zero_right] at h
    exact h.trans_lt hs
  have hA (n) : ‖A n‖ ≤ q := H.norm_update_le n _ (hws n)
  obtain ⟨L, hL, h0, hlin⟩ := linear_orbit hq h1 A hA
  refine ⟨L, ?_, hL, h0, hlin⟩
  have hs' : {a : S | ‖a‖ ≤ 1} ∈ 𝓝 s :=
    Filter.mem_of_superset (continuous_norm.continuousAt (x := s) (gt_mem_nhds hs))
      (fun _ hu => le_of_lt hu)
  refine strict_cross_orbit (P := P) hs' hq h1 hw hlip ?_ hA ?_ hL h0 hlin
  · exact fun a ha n => (weightedUpdate_eq (H.inj n)).mpr (heq a ha n)
  · intro n
    have hi : offset g n (z n) (w s n) ∈ ball (z n) (scale (-g) n) := by
      have h := offset_dist g n (z n) (w s n) 0
      rw [show offset g n (z n) 0 = z n by simp [offset], dist_zero_right] at h
      rw [mem_ball, h]
      exact mul_lt_of_lt_one_right (scale_pos _ _) (hws n)
    exact (H.update_contDiffAt n _ ((hd n).contDiffAt (isOpen_ball.mem_nhds hi))).hasStrictFDerivAt_fderiv one_ne_zero

end Pesin.WeightedChart
