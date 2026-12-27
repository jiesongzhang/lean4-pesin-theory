module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous differentiability from strict derivatives

Subtracting the derivative at the reference point makes the local
Lipschitz constant arbitrarily small. This bounds the variation of
the derivatives at all nearby points.
-/

public section

open Filter
open scoped Topology NNReal

namespace Pesin

/-- Strict differentiability at every point of an open set implies
continuous differentiability there. -/
theorem contDiffOn_of_strict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} (ho : IsOpen U)
    (hf : ∀ x ∈ U, ∃ L : E →L[ℝ] F, HasStrictFDerivAt f L x) : ContDiffOn ℝ 1 f U := by
  have h (x : E) (hx : x ∈ U) : HasStrictFDerivAt f (fderiv ℝ f x) x := by
    obtain ⟨L, hL⟩ := hf x hx
    rwa [hL.hasFDerivAt.fderiv]
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
    ⟨fun x hx => (h x hx).hasFDerivAt.differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  refine Metric.continuousAt_iff'.mpr fun ε he => ?_
  let A := fderiv ℝ f x
  let K : ℝ≥0 := ⟨ε / 2, (half_pos he).le⟩
  have hk : ‖A - A‖₊ < K := by
    rw [sub_self, nnNorm_zero]
    exact NNReal.coe_lt_coe.mp (half_pos he)
  obtain ⟨V, hV, hLip⟩ :=
    ((h x hx).sub A.hasStrictFDerivAt).exists_lipschitzOnWith_of_nnNorm_lt K hk
  filter_upwards [ho.mem_nhds hx, eventually_mem_nhds_iff.mpr hV] with y hy hyV
  rw [dist_eq_norm]
  exact (((h y hy).hasFDerivAt.sub A.hasFDerivAt).le_of_lipschitzOn hyV hLip).trans_lt
    (half_lt_self he)

end Pesin
