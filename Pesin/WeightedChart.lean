module

public import Pesin.GraphLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Orbits of a weighted chart

For each initial horizontal displacement in the closed unit ball we
solve the orbit equations along the reference trajectory. The solutions
depend measurably and Lipschitz continuously on the prescribed displacement.
The regularity of a single update only uses the local regularity of that step.
-/

@[expose] public section

open MeasureTheory Metric

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]

/-- Local estimates in the shrinking tube around a reference orbit.
The bounds on the horizontal component and the vertical error ensure
that the rescaled cross equations are uniformly contracting. -/
structure WeightedChart (F : ℕ → S × V → S × V) (B : ℕ → V →L[ℝ] V)
    (z : ℕ → S × V) (g r κ R : ℝ) : Prop where
  gap : WeightGap g r κ R
  center : ∀ n, F n (z n) = z (n+1)
  inj : ∀ n, Function.Injective (B n)
  norm : ∀ n, ‖B n‖ ≤ R
  step : ∀ n, ∀ p ∈ closedBall (z n) (scale (-g) n),
    ∀ q ∈ closedBall (z n) (scale (-g) n),
      dist (F n p).1 (F n q).1 ≤ Real.exp (-r) * dist p q ∧
      dist (p.2 - B n (F n p).2) (q.2 - B n (F n q).2) ≤ κ * dist p q

namespace WeightedChart

variable {F : ℕ → S × V → S × V} {B : ℕ → V →L[ℝ] V} {z : ℕ → S × V}
    {g r κ R : ℝ}

/-- The adjacent-time update is C¹ at any pair where the chart step
is C¹ at the first displaced point. -/
theorem update_contDiffAt (_H : WeightedChart F B z g r κ R)
    (n : ℕ) (p : (S × V) × (S × V))
    (hd : ContDiffAt ℝ 1 (F n) (offset g n (z n) p.1)) :
    ContDiffAt ℝ 1 (fun u : (S × V) × (S × V) =>
      weightedUpdate (F n) (B n) g n (z n) (z (n+1)) u.1 u.2) p := by
  have h₁ : ContDiffAt ℝ 1 (fun u : (S × V) × (S × V) => offset g n (z n) u.1) p :=
    contDiffAt_const.add (contDiffAt_fst.const_smul (scale (-g) n))
  have h₂ : ContDiffAt ℝ 1 (fun u : (S × V) × (S × V) => offset g (n+1) (z (n+1)) u.2) p :=
    contDiffAt_const.add (contDiffAt_snd.const_smul (scale (-g) (n+1)))
  have hf := hd.comp p h₁
  have hb : ContDiff ℝ 1 (B n) := (B n).contDiff
  exact ((hf.fst.sub contDiffAt_const).const_smul (scale g (n+1))).prodMk
    ((((h₁.snd.sub (hb.contDiffAt.comp p hf.snd)).add
      (hb.contDiffAt.comp p h₂.snd)).sub contDiffAt_const).const_smul (scale g n))

variable [CompleteSpace S] [CompleteSpace V] [MeasurableSpace S] [MeasurableSpace V]
    [BorelSpace S] [BorelSpace V] [SecondCountableTopology S] [SecondCountableTopology V]

/-- Unique rescaled orbits, normalized at zero and uniformly 1-Lipschitz
in the prescribed initial horizontal coordinate. -/
theorem orbits (H : WeightedChart F B z g r κ R) (hm : ∀ n, Measurable (F n)) :
    ∃ w : S → ℕ → S × V, (∀ n, Measurable fun s => w s n) ∧
      ∀ s : S, ‖s‖ ≤ 1 → (∀ n, ‖w s n‖ ≤ 1) ∧ (w s 0).1 = s ∧
        (∀ n, F n (offset g n (z n) (w s n)) = offset g (n+1) (z (n+1)) (w s (n+1))) ∧
        (∀ n, w 0 n = 0) ∧
        (∀ t : S, ‖t‖ ≤ 1 → ∀ n, dist (w s n) (w t n) ≤ dist s t) ∧
        ∀ v : ℕ → S × V, (∀ n, ‖v n‖ ≤ 1) → (v 0).1 = s →
          (∀ n, F n (offset g n (z n) (v n)) = offset g (n+1) (z (n+1)) (v (n+1))) →
          v = w s := by
  have hA : MeasurableSet {s : S | ‖s‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    |>.measurableSet
  obtain ⟨w, hw, hw'⟩ := weighted_orbit hA (F := fun _ => F) (B := fun _ => B)
    (z := fun _ => z) H.gap (fun _ => measurable_const)
    (fun n _ hu => (hm n).comp hu)
    (fun n _ hu => (B n).continuous.measurable.comp hu)
    (fun _ _ => H.center) (fun _ _ => H.inj) (fun _ _ => H.norm)
    (fun _ _ => H.step) measurable_id (fun _ hs => hs)
  have hzero : (0 : ℕ → S × V) = w 0 :=
    (hw' 0 (by simp)).2.2.2 0 (by simp) rfl (fun n => by simp [offset, H.center])
  refine ⟨w, hw, ?_⟩
  intro s hs
  obtain ⟨hbs, h₀s, hfs, hu⟩ := hw' s hs
  refine ⟨hbs, h₀s, hfs, fun n => congrFun hzero.symm n, ?_, hu⟩
  intro t ht n
  obtain ⟨hbt, h₀t, hft, _⟩ := hw' t ht
  have h := weighted_lipschitz H.gap H.inj H.norm H.step hbs hbt hfs hft n
  rwa [h₀s, h₀t] at h

end WeightedChart
end Pesin
