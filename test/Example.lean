import Pesin

open Pesin

/- Test the public API, including the derivative and the closed-ball image. -/
example :
    ∃ h : ℝ → ℝ,
      ContDiffOn ℝ 1 h (Metric.ball 0 1) ∧
      HasStrictFDerivAt (disk (0 : ℝ × ℝ) h) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 ∧
      disk (0 : ℝ × ℝ) h '' Metric.closedBall 0 1 =
        tube (fun _ => parabolicMap) (fun _ => 0) (Real.log 3) := by
  obtain ⟨h, _, G, ht⟩ := parabolic_chart.fast_graph
    (fun _ => parabolic_contDiff.continuous.measurable) (fun _ => parabolic_contDiff.contDiffOn)
  have h0 := ht (fun _ s => by rw [parabolic_horizontal])
  exact ⟨h, G.regular, FastGraph.disk_tangent _ h0, G.image_disk⟩

#print axioms Pesin.WeightedChart.fast_graph
#print axioms Pesin.DerivativeBounds.fast_graph
#print axioms Pesin.FastGraph.disk_tangent
#print axioms Pesin.parabolic_graph
