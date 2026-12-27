module

public import Pesin.FastGraph
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fast graphs from a spectral gap and derivative bounds

The derivative at each center is block diagonal. Its fast block is
contracting relative to the chosen weight, and its complementary block
has a controlled inverse. A uniform bound for derivative variation on
the shrinking balls then supplies the two required chord estimates.

The chord argument is adapted from SplitDerivative in lean4-ledrappier-young.
-/

@[expose] public section
open Metric MeasureTheory

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
    {F : ℕ → S × V → S × V} {z : ℕ → S × V} {g r ε R : ℝ}
    {A : ℕ → S →L[ℝ] S} {D : ℕ → V ≃L[ℝ] V}

/-- A block estimate for the derivative on each closed chart ball.
The `C¹` condition is local even at the boundary. -/
structure DerivativeBounds (F : ℕ → S × V → S × V) (z : ℕ → S × V)
    (A : ℕ → S →L[ℝ] S) (D : ℕ → V ≃L[ℝ] V) (g r ε R : ℝ) : Prop where
  center : ∀ n, F n (z n) = z (n+1)
  smooth : ∀ n, ∀ x ∈ closedBall (z n) (scale (-g) n), ContDiffAt ℝ 1 (F n) x
  diagonal : ∀ n, fderiv ℝ (F n) (z n) = (A n).prodMap (D n).toContinuousLinearMap
  variation : ∀ n, ∀ x ∈ closedBall (z n) (scale (-g) n),
    ‖fderiv ℝ (F n) x - fderiv ℝ (F n) (z n)‖ ≤ ε
  nonneg : 0 ≤ ε
  fast : ∀ n, ‖A n‖ + ε ≤ Real.exp (-r)
  inverse : ∀ n, ‖(D n).symm.toContinuousLinearMap‖ ≤ R
  gap : g < r
  error : R * ε + R * Real.exp (-g) < 1

/-- The mean value inequality gives the cross contraction on each tube slice. -/
theorem DerivativeBounds.weightedChart (H : DerivativeBounds F z A D g r ε R) :
    WeightedChart F (fun n => (D n).symm.toContinuousLinearMap) z g r (R * ε) R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (H.inverse 0)
  refine ⟨⟨H.gap, mul_nonneg hR H.nonneg, H.error⟩, H.center,
    fun n => (D n).symm.injective, H.inverse, ?_⟩
  intro n x hx y hy
  have he := (convex_closedBall (z n) (scale (-g) n)).norm_image_sub_le_of_norm_fderiv_le'
    (fun u hu => (H.smooth n u hu).differentiableAt one_ne_zero) (H.variation n) hy hx
  rw [H.diagonal] at he
  constructor
  · rw [dist_eq_norm, dist_eq_norm]
    have hf : ‖(F n x).1 - (F n y).1 - A n (x.1 - y.1)‖ ≤ ε * ‖x - y‖ :=
      (norm_fst_le _).trans he
    refine (norm_le_norm_sub_add _ (A n (x.1 - y.1))).trans ?_
    refine (add_le_add hf (((A n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (x - y)) (norm_nonneg _)))).trans ?_
    rw [add_comm, ← add_mul]
    exact mul_le_mul_of_nonneg_right (H.fast n) (norm_nonneg _)
  · let B := (D n).symm.toContinuousLinearMap
    have hv : ‖(F n x).2 - (F n y).2 - D n (x.2 - y.2)‖ ≤ ε * ‖x - y‖ :=
      (norm_snd_le _).trans he
    change dist (x.2 - B (F n x).2) (y.2 - B (F n y).2) ≤ _
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_comm, ← map_sub, norm_sub_rev]
    have hid : B ((F n x).2 - (F n y).2) - (x.2 - y.2) =
        B ((F n x).2 - (F n y).2 - D n (x.2 - y.2)) := by
      rw [map_sub B _ (D n _), show B (D n (x.2 - y.2)) = _ from (D n).symm_apply_apply _]
    rw [hid, mul_assoc]
    exact (B.le_opNorm _).trans (mul_le_mul (H.inverse n) hv (norm_nonneg _) hR)

/-- A C¹ graph with the prescribed tangent space from derivative data alone,
with measurability of the chart maps on the ambient space. -/
theorem DerivativeBounds.fast_graph
    [CompleteSpace S] [CompleteSpace V] [MeasurableSpace S] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace V] [SecondCountableTopology S] [SecondCountableTopology V]
    (H : DerivativeBounds F z A D g r ε R) (hm : ∀ n, Measurable (F n)) :
    ∃ h : S → V, Measurable h ∧ FastGraph F z g h ∧ HasStrictFDerivAt h (0 : S →L[ℝ] V) 0 := by
  obtain ⟨h, hmeas, hg, ht⟩ := H.weightedChart.fast_graph hm (fun n x hx =>
    (H.smooth n x (ball_subset_closedBall hx)).contDiffWithinAt)
  refine ⟨h, hmeas, hg, ht fun n s => ?_⟩
  rw [H.diagonal]
  exact map_zero (D n).toContinuousLinearMap

end Pesin
