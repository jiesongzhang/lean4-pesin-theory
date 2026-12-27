import LedrappierYoung.FastGraph
import Pesin.FastGraph

/-!
# Regularity of the measurable family in the Ledrappier–Young construction

This optional theorem uses the chart API of lean4-ledrappier-young. The
same jointly measurable graph that lifts to physical points has C¹ slices
in the horizontal coordinate. The hypotheses about the derivative are
imposed on the actual chart maps at each reference orbit.
-/

open MeasureTheory Metric

namespace LedrappierYoung.MovingChart.Atlas

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {A : Set X} {coarse : X → X → Prop}
    {τ a b g η M r κ R : ℝ} {C : X → ℝ}
    [NormedSpace ℝ S] [CompleteSpace S] [CompleteSpace W] [CompleteSpace U]
    [BorelSpace S] [BorelSpace W] [BorelSpace U] [SecondCountableTopology S]
    [SecondCountableTopology W] [SecondCountableTopology U]

/-- Smoothness in the leaf variable for the jointly measurable graph.
The tangency conclusion uses only horizontal invariance of the derivative. -/
theorem graph_contDiff (H : G.Atlas T A coarse g η M C)
    (D : G.Estimates A τ a b g η r κ R)
    (hd : ∀ x ∈ A, ∀ n, ContDiffOn ℝ 1 (G.F x n)
      (ball (G.centre T x n) (scale (-g) n))) :
    ∃ h : X × S → W × U, Measurable h ∧ ∀ x ∈ A,
      (∀ s : S, ‖s‖ ≤ 1 → ∃ y, G.Stays T g x y ∧
        G.read x 0 y = G.centre T x 0 + (s, h (x, s))) ∧
      ContDiffOn ℝ 1 (fun s => h (x,s)) (ball 0 1) ∧
      ((∀ n (s : S), (fderiv ℝ (G.F x n) (G.centre T x n) (s,0)).2 = 0) →
        HasStrictFDerivAt (fun s => h (x,s)) (0 : S →L[ℝ] W × U) 0) := by
  obtain ⟨h, hm, hf⟩ := H.graph D
  refine ⟨h, hm, fun x hx => ⟨(hf x hx).1, ?_⟩⟩
  have P : Pesin.WeightedChart (G.F x) (G.B x) (G.centre T x) g r κ R :=
    ⟨⟨D.weight.fast, D.weight.nonneg, D.weight.vertical⟩,
      H.mapped hx (H.native x hx), D.injective x hx,
      fun n => (D.step x hx n).inverse, H.step_inputs hx D⟩
  obtain ⟨k, _, hk, ht⟩ := P.fast_graph
    (fun n => (H.map_meas n).comp (measurable_const.prodMk measurable_id)) (hd x hx)
  have heq : Set.EqOn (fun s => h (x,s)) k (ball (0 : S) 1) := by
    intro s hs
    have hs' : ‖s‖ ≤ 1 := by simpa using (ball_subset_closedBall hs : s ∈ closedBall (0 : S) 1)
    obtain ⟨y, hy, he⟩ := (hf x hx).1 s hs'
    apply ((hk.graph s (h (x,s))).mp ?_).2
    rw [← he]
    intro n
    have he' : Pesin.path (G.F x) (G.read x 0 y) n = G.path T x y n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Pesin.path, ih, H.mapped hx hy.1]
    rw [he']
    exact hy.2 n
  refine ⟨hk.regular.congr heq, fun hhor => (ht hhor).congr_of_eventuallyEq ?_⟩
  filter_upwards [ball_mem_nhds (0 : S) zero_lt_one] with s hs
  exact (heq hs).symm

end LedrappierYoung.MovingChart.Atlas

#print axioms LedrappierYoung.MovingChart.Atlas.graph_contDiff
