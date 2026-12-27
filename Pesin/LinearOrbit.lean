module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linear cross orbits

Solving the cross equations in operator norm gives one bounded family
of linear maps valid for every horizontal boundary value.
-/

open scoped BoundedContinuousFunction NNReal
public section

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V] [CompleteSpace S] [CompleteSpace V]

/-- The linear cross equations with prescribed initial horizontal coordinate
have a solution depending linearly on that coordinate, of norm at most one. -/
theorem linear_orbit {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (A : ℕ → ((S × V) × (S × V)) →L[ℝ] S × V) (hA : ∀ n, ‖A n‖ ≤ q) :
    ∃ L : ℕ → S →L[ℝ] S × V, (∀ n, ‖L n‖ ≤ 1) ∧ (∀ s, (L 0 s).1 = s) ∧
      ∀ n s, A n (L n s, L (n+1) s) = ((L (n+1) s).1, (L n s).2) := by
  let E := ℕ →ᵇ ((S →L[ℝ] S) × (S →L[ℝ] V))
  let pair := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := S) (F := S) (G := V) ℝ
  let step (u : E) (n : ℕ) :=
    pair.symm ((A n).comp ((pair (u n)).prod (pair (u (n+1)))))
  have hstep (u : E) (n : ℕ) : ‖step u n‖ ≤ q * ‖u‖ := by
    unfold step
    rw [pair.symm.norm_map]
    refine ((A n).opNorm_comp_le _).trans (mul_le_mul (hA n) ?_ (norm_nonneg _) hq)
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, pair.norm_map, pair.norm_map]
    exact max_le (u.norm_coe_le_norm _) (u.norm_coe_le_norm _)
  let update (u : E) : ℕ → (S →L[ℝ] S) × (S →L[ℝ] V)
    | 0 => (ContinuousLinearMap.id ℝ S, (step u 0).2)
    | n+1 => ((step u n).1, (step u (n+1)).2)
  have hb (u : E) (n : ℕ) : ‖update u n‖ ≤ max 1 (q * ‖u‖) := by
    have hs (j) := (hstep u j).trans (le_max_right 1 _)
    cases n with
    | zero =>
      simp only [update, Prod.norm_def]
      exact max_le (ContinuousLinearMap.norm_id_le.trans (le_max_left _ _))
        ((norm_snd_le (step u 0)).trans (hs 0))
    | succ n =>
      simp only [update, Prod.norm_def]
      exact max_le ((norm_fst_le (step u n)).trans (hs n))
        ((norm_snd_le (step u (n+1))).trans (hs (n+1)))
  let Φ (u : E) : E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (update u) _ (hb u)
  have hc : ContractingWith (⟨q, hq⟩ : ℝ≥0) Φ := by
    refine ⟨h1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have hs (n : ℕ) : dist (step u n) (step v n) ≤ q * dist u v := by
      rw [dist_eq_norm, dist_eq_norm u v]
      have he : step u n - step v n = step (u - v) n := by
        apply pair.injective
        simp only [step, map_sub, LinearIsometryEquiv.apply_symm_apply,
          sub_apply, ← ContinuousLinearMap.comp_sub]
        rfl
      rw [he]
      exact hstep _ _
    simp only [Prod.dist_eq, max_le_iff] at hs
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hq dist_nonneg)).mpr ?_
    intro n
    change dist (update u n) (update v n) ≤ q * dist u v
    cases n with
    | zero =>
      simp only [update, Prod.dist_eq, dist_self]
      exact max_le (mul_nonneg hq dist_nonneg) (hs 0).2
    | succ n =>
      simp only [update, Prod.dist_eq]
      exact max_le (hs n).1 (hs (n+1)).2
  let u := ContractingWith.fixedPoint Φ hc
  have hu : Φ u = u := hc.fixedPoint_isFixedPt
  have hu₁ : ‖u‖ ≤ 1 := by
    have h : ‖Φ u‖ ≤ max 1 (q * ‖u‖) :=
      (BoundedContinuousFunction.norm_le (zero_le_one.trans (le_max_left _ _))).mpr (hb u)
    rw [hu] at h
    by_contra! ht
    exact (not_le.mpr (max_lt ht (mul_lt_of_lt_one_left (zero_lt_one.trans ht) h1))) h
  have he (n : ℕ) : update u n = u n := congrArg (fun v : E => v n) hu
  refine ⟨fun n => pair (u n), fun n => ?_, fun s => ?_, fun n s => ?_⟩
  · rw [pair.norm_map]
    exact (u.norm_coe_le_norm n).trans hu₁
  · change (pair (u 0) s).1 = s
    rw [← he 0]
    rfl
  · have hs : step u n = ((u (n+1)).1, (u n).2) := by
      rw [← he (n+1), ← he n]
      cases n <;> rfl
    exact DFunLike.congr_fun (pair.symm_apply_eq.mp hs) s

end Pesin
