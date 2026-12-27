module

public import Pesin.WeightedChart

/-!
# Uniform bounds for the linearized equations

At an interior point the same contraction constant controls each
derivative. Only the first input needs to be in the open unit ball.
-/

public section

open Filter Metric
open scoped Topology

namespace Pesin.WeightedChart

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
    {F : ℕ → S × V → S × V} {B : ℕ → V →L[ℝ] V} {z : ℕ → S × V}
    {g r κ R : ℝ}

/-- The derivative of the rescaled update obeys the nonlinear contraction bound. -/
theorem norm_update_le (H : WeightedChart F B z g r κ R)
    (n : ℕ) (p : (S × V) × (S × V)) (hp : ‖p.1‖ < 1) :
    ‖fderiv ℝ (fun u : (S × V) × (S × V) =>
      weightedUpdate (F n) (B n) g n (z n) (z (n+1)) u.1 u.2) p‖ ≤
        max (Real.exp (g-r)) (κ + R * Real.exp (-g)) := by
  refine norm_fderiv_le_of_lip' ℝ ((Real.exp_pos _).le.trans (le_max_left _ _)) ?_
  have he : ∀ᶠ u in 𝓝 p, ‖u.1‖ < 1 :=
    (continuous_fst.norm.continuousAt (x := p)).eventually (gt_mem_nhds hp)
  filter_upwards [he] with u hu
  rw [← dist_eq_norm, ← dist_eq_norm]
  obtain ⟨hf, he⟩ := H.step n _ (offset_mem _ _ _ hu.le) _ (offset_mem _ _ _ hp.le)
  exact weightedUpdate_dist H.gap.nonneg (H.norm n) (le_max_left _ _) (le_max_right _ _) hf he

end Pesin.WeightedChart
