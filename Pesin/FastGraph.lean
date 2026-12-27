module

public import Pesin.SmoothOrbit
public import Pesin.Tangent
public import Pesin.Tube

/-!
# C¹ fast graphs and tangency in a moving chart

Take the time direction in which the selected subspace contracts fastest.
The chart centers need not be fixed points, and the one-step maps may vary
with time. No uniform modulus of continuity of the derivatives is required.
-/

@[expose] public section
open Metric MeasureTheory

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
    {F : ℕ → S × V → S × V} {B : ℕ → V →L[ℝ] V} {z : ℕ → S × V}
    {g r κ R : ℝ}

/-- The graph is written in displacements from the initial center.
Its points are characterized by tracking the reference orbit at all times. -/
structure FastGraph (F : ℕ → S × V → S × V) (z : ℕ → S × V)
    (g : ℝ) (h : S → V) : Prop where
  zero : h 0 = 0
  regular : ContDiffOn ℝ 1 h (ball 0 1)
  graph : ∀ s t, z 0 + (s,t) ∈ tube F z g ↔ ‖s‖ ≤ 1 ∧ t = h s
  slope : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ s : S, ‖s‖ ≤ 1 → ∀ t : S, ‖t‖ ≤ 1 →
    dist (h s) (h t) ≤ q * dist s t
  tracking : ∀ s : S, ‖s‖ ≤ 1 → ∀ t : S, ‖t‖ ≤ 1 → ∀ n,
    dist (path F (z 0 + (s, h s)) n) (path F (z 0 + (t, h t)) n) ≤
      scale (-g) n * dist s t

/-- A C¹ fast graph in a sequence of weighted charts. If the derivatives
at the reference points preserve the horizontal spaces, the resulting
graph is tangent to the horizontal space at the center. -/
theorem WeightedChart.fast_graph
    [CompleteSpace S] [CompleteSpace V] [MeasurableSpace S] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace V] [SecondCountableTopology S] [SecondCountableTopology V]
    (H : WeightedChart F B z g r κ R) (hm : ∀ n, Measurable (F n))
    (hd : ∀ n, ContDiffOn ℝ 1 (F n) (ball (z n) (scale (-g) n))) :
    ∃ h : S → V, Measurable h ∧ FastGraph F z g h ∧
      ((∀ n (s : S), (fderiv ℝ (F n) (z n) (s,0)).2 = 0) →
        HasStrictFDerivAt h (0 : S →L[ℝ] V) 0) := by
  obtain ⟨w, hw, he⟩ := H.orbits hm
  let h (s : S) := (w s 0).2
  have hz : ∀ n, w 0 n = 0 := (he 0 (by simp)).2.2.2.1
  have hs0 := fun s hs => (he s hs).2.1
  have hstep := fun s hs => (he s hs).2.2.1
  have hlip := fun s hs => (he s hs).2.2.2.2.1
  have hp (s : S) (hs : ‖s‖ ≤ 1) : (s, h s) = w s 0 := Prod.ext (hs0 s hs).symm rfl
  have ht (s : S) (hs : ‖s‖ < 1) := H.strict_orbit hd hs0 hz hlip hstep hs
  refine ⟨h, (hw 0).snd, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [h, hz]
  · apply contDiffOn_of_strict isOpen_ball
    intro s hs
    obtain ⟨_, hL, _⟩ := ht s (by simpa using hs)
    exact ⟨_, hL.snd⟩
  · intro s t
    by_cases hs : ‖s‖ ≤ 1
    · rw [and_iff_right hs]
      exact mem_tube_iff (he s hs).1 (hs0 s hs) (hstep s hs) (he s hs).2.2.2.2.2
    · refine iff_of_false (fun hmem => hs ?_) (fun h' => hs h'.1)
      obtain ⟨v, hv, hv0, _⟩ := exists_scaled_of_mem_tube hmem
      exact (norm_fst_le (s,t)).trans (hv0 ▸ hv 0)
  · refine ⟨max (Real.exp (g-r)) (κ + R * Real.exp (-g)),
      (Real.exp_pos _).le.trans (le_max_left _ _),
      max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr H.gap.fast)) H.gap.vertical, ?_⟩
    intro s hs t ht
    have hdist := weighted_vertical H.gap H.inj H.norm H.step (he s hs).1
      (he t ht).1 (hstep s hs) (hstep t ht) 0
    rw [hs0 s hs, hs0 t ht] at hdist
    exact hdist
  · intro s hs t ht n
    rw [hp s hs, hp t ht, path_eq_offset (hstep s hs), path_eq_offset (hstep t ht), offset_dist]
    exact mul_le_mul_of_nonneg_left (hlip s hs t ht n) (scale_pos _ _).le
  · intro horizontal
    obtain ⟨L, hdL, hL, _, hlin⟩ := ht 0 (by simp)
    have hdf (n) : DifferentiableAt ℝ (F n) (z n) :=
      ((hd n).contDiffAt (ball_mem_nhds _ (scale_pos _ _))).differentiableAt one_ne_zero
    have htang := H.tangent hdf horizontal hL (by simpa only [hz, Prod.mk_zero_zero] using hlin)
    have heq : (ContinuousLinearMap.snd ℝ S V).comp (L 0) = 0 :=
      ContinuousLinearMap.ext htang
    exact heq ▸ hdL.snd

end Pesin
