module

public import Pesin.WeightedChart
public import Pesin.LinearOrbit
public import Pesin.UpdateBound

/-!
# Tangency of the linearized chart orbit

When the chart derivatives preserve the horizontal spaces at the reference
orbit, the vertical components satisfy a homogeneous contraction estimate.
Consequently every bounded solution of the linearized equations is horizontal.
-/

public section

namespace Pesin.WeightedChart

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]

local notation "E" => S × V
local notation "D" => (S × V) × (S × V)

private theorem horizontal_update {f : E → E} {z : E} (B : V →L[ℝ] V)
    (g : ℝ) (n : ℕ) (z' : E) (hd : DifferentiableAt ℝ f z)
    (horizontal : ∀ s : S, (fderiv ℝ f z (s, 0)).2 = 0) (s t : S) :
    (fderiv ℝ (fun p : D => weightedUpdate f B g n z z' p.1 p.2) 0
      ((s, 0), (t, 0))).2 = 0 := by
  have h₁ : HasFDerivAt (fun p : D => offset g n z p.1)
      (scale (-g) n • ContinuousLinearMap.fst ℝ E E) 0 :=
    (hasFDerivAt_fst.const_smul (scale (-g) n)).const_add z
  have h₂ : HasFDerivAt (fun p : D => offset g (n+1) z' p.2)
      (scale (-g) (n+1) • ContinuousLinearMap.snd ℝ E E) 0 :=
    (hasFDerivAt_snd.const_smul (scale (-g) (n+1))).const_add z'
  have hf : HasFDerivAt f (fderiv ℝ f z) (offset g n z (0 : D).1) := by
    simpa [offset] using hd.hasFDerivAt
  have h := hf.comp (f := fun p : D => offset g n z p.1) 0 h₁
  have hp := ((h.fst.sub_const z'.1).const_smul (scale g (n+1))).prodMk
    ((((h₁.snd.sub (B.hasFDerivAt.comp 0 h.snd)).add
      (B.hasFDerivAt.comp 0 h₂.snd)).sub_const z.2).const_smul (scale g n))
  have he : fderiv ℝ (fun p : D => weightedUpdate f B g n z z' p.1 p.2) 0 = _ :=
    hp.fderiv
  rw [he]
  change scale g n • (((scale (-g) n • (s, (0 : V))).2 -
    B (fderiv ℝ f z (scale (-g) n • (s, 0))).2) +
    B (scale (-g) (n+1) • (t, (0 : V))).2) = 0
  simp [Prod.smul_mk, horizontal]

variable {F : ℕ → S × V → S × V} {B : ℕ → V →L[ℝ] V} {z : ℕ → S × V} {g r κ R : ℝ}

/-- At the reference orbit, the graph has zero vertical derivative if
the horizontal direction is invariant under every chart derivative. -/
theorem tangent (H : WeightedChart F B z g r κ R)
    (hd : ∀ n, DifferentiableAt ℝ (F n) (z n))
    (horizontal : ∀ n (s : S), (fderiv ℝ (F n) (z n) (s, 0)).2 = 0)
    {L : ℕ → S →L[ℝ] E} (hL : ∀ n, ‖L n‖ ≤ 1)
    (hlin : ∀ n s, fderiv ℝ (fun p : D =>
      weightedUpdate (F n) (B n) g n (z n) (z (n+1)) p.1 p.2) 0 (L n s, L (n+1) s) =
        ((L (n+1) s).1, (L n s).2)) : ∀ s, (L 0 s).2 = 0 := by
  intro s
  let q := max (Real.exp (g-r)) (κ + R * Real.exp (-g))
  have hq : 0 ≤ q := (Real.exp_pos _).le.trans (le_max_left _ _)
  have h1 : q < 1 := max_lt (Real.exp_lt_one_iff.mpr (sub_neg.mpr H.gap.fast)) H.gap.vertical
  let d := ⨆ n, ‖(L n s).2‖
  have hb : BddAbove (Set.range fun n => ‖(L n s).2‖) := by
    refine ⟨‖s‖, Set.forall_mem_range.mpr fun n => ?_⟩
    exact (norm_snd_le _).trans (((L n).le_opNorm s).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hL n)))
  have hle (n : ℕ) : ‖(L n s).2‖ ≤ d := le_ciSup hb n
  have hm : d ≤ q * d := by
    refine ciSup_le fun n => ?_
    let A := fderiv ℝ (fun p : D =>
      weightedUpdate (F n) (B n) g n (z n) (z (n+1)) p.1 p.2) 0
    have hA : ‖A‖ ≤ q := H.norm_update_le n 0 (by simp)
    let v : D := ((0, (L n s).2), (0, (L (n+1) s).2))
    have hv : ‖v‖ ≤ d := by
      simp only [v, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact max_le (hle n) (hle (n+1))
    have he : (A v).2 = (L n s).2 := by
      have hv' : v = (L n s, L (n+1) s) - (((L n s).1, 0), ((L (n+1) s).1, 0)) := by
        simp [v, Prod.ext_iff]
      rw [hv', map_sub, Prod.snd_sub]
      unfold A
      rw [hlin, horizontal_update _ _ _ _ (hd n) (horizontal n), sub_zero]
    rw [← he]
    exact (norm_snd_le _).trans ((A.le_opNorm v).trans (mul_le_mul hA hv (norm_nonneg _) hq))
  exact norm_le_zero_iff.mp ((hle 0).trans (le_of_not_gt fun hp =>
    (mul_lt_of_lt_one_left hp h1).not_ge hm))

end Pesin.WeightedChart
