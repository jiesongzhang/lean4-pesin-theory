module

public import Pesin.Window
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

/-!
# From the error in each cross equation to the initial error

For every prescribed accuracy a finite interval of times suffices.
The rest of the orbit needs only a coarse bound, linear in the size
of the initial displacement.
-/

open Filter
open scoped Topology
public section

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]

/-- Recover a small initial displacement from finitely many inequalities.
The parameter `t` may vanish, so no normalized difference is required. -/
theorem cross_error {q ε : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (he : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ e : ℕ → S × V,
      (e 0).1 = 0 → (∀ n, ‖e n‖ ≤ 2 * t) →
      (∀ n ≤ N, ‖((e (n+1)).1, (e n).2)‖ ≤ q * ‖(e n, e (n+1))‖ + δ * t) →
      ‖e 0‖ ≤ ε * t := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).mul_const 2
  rw [zero_mul] at h
  obtain ⟨N, hN⟩ := (h.eventually_lt_const (half_pos he)).exists
  have hp := sub_pos.mpr h1
  let δ := ε / 2 * (1 - q)
  have hd : 0 < δ := mul_pos (half_pos he) hp
  refine ⟨N, δ, hd, fun {t} ht e h0 hb hs => ?_⟩
  have hs' (i : ℕ) (hi : i ≤ N) :
      ‖(e (i+1)).1‖ ≤ q * max ‖e i‖ ‖e (i+1)‖ + δ * t ∧
      ‖(e i).2‖ ≤ q * max ‖e i‖ ‖e (i+1)‖ + δ * t :=
    max_le_iff.mp (hs i hi)
  have hfirst : ‖e 0‖ ≤ q * max ‖e 0‖ ‖e 1‖ + δ * t := by
    conv_lhs => rw [Prod.norm_def (e 0), h0, norm_zero, max_eq_right (norm_nonneg _)]
    exact (hs' 0 (Nat.zero_le _)).2
  have hsucc (i : ℕ) (hi : i+1 < N) :
      ‖e (i+1)‖ ≤ q * max ‖e i‖ (max ‖e (i+1)‖ ‖e (i+2)‖) + δ * t := by
    refine max_le ((hs' i (by omega)).1.trans ?_) ((hs' (i+1) hi.le).2.trans ?_)
    · exact add_le_add_left (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (le_max_left _ _)) hq) _
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hq) _
  refine (window_bound (d := fun i => ‖e i‖) hq h1 (mul_nonneg hd.le ht)
    (mul_nonneg (by norm_num) ht) hb hfirst hsucc).trans ?_
  have hdiv : δ * t / (1 - q) = ε / 2 * t := by
    rw [show δ = _ from rfl, mul_right_comm, mul_div_cancel_right₀ _ hp.ne']
  rw [hdiv, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add_left hN.le _).trans_eq (add_halves ε)) ht

end Pesin
