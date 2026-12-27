module

public import Pesin.CrossError
public import Pesin.StrictCalculus

/-!
# Differentiability of the orbit selected by a horizontal coordinate

Linearize a finite number of cross equations at a time. The Lipschitz
estimate supplies the bound on the rest of the orbit. This argument
needs no equicontinuity of the full sequence of derivatives.
-/

public section

open Filter Metric Asymptotics
open scoped Topology

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
local notation "E" => S × V
local notation "D" => (S × V) × (S × V)

/-- Strict differentiability at time zero follows by solving the
linearized equations with a bounded family of linear maps. -/
theorem strict_cross_orbit {U : Set S} {s : S} (hs : U ∈ 𝓝 s)
    {w : S → ℕ → E} {P : ℕ → D → E} {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (hw : ∀ a ∈ U, (w a 0).1 = a)
    (hlip : ∀ a ∈ U, ∀ b ∈ U, ∀ n, dist (w a n) (w b n) ≤ dist a b)
    (heq : ∀ a ∈ U, ∀ n, P n (w a n, w a (n+1)) = ((w a (n+1)).1, (w a n).2))
    {A : ℕ → D →L[ℝ] E} (hA : ∀ n, ‖A n‖ ≤ q)
    (hd : ∀ n, HasStrictFDerivAt (P n) (A n) (w s n, w s (n+1)))
    {L : ℕ → S →L[ℝ] E} (hL : ∀ n, ‖L n‖ ≤ 1) (h0 : ∀ u, (L 0 u).1 = u)
    (hlin : ∀ n u, A n (L n u, L (n+1) u) = ((L (n+1) u).1, (L n u).2)) :
    HasStrictFDerivAt (fun a => w a 0) (L 0) s := by
  let W := fun (n : ℕ) (a : S) => (w a n, w a (n+1))
  have hl (n) : LipschitzOnWith 1 (W n) U := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    simp only [W, Prod.dist_eq, NNReal.coe_one, one_mul]
    exact max_le (hlip a ha b hb n) (hlip a ha b hb (n+1))
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨N, δ, hδ, H⟩ := cross_error (S := S) (V := V) hq h1 hε
  have hstep : ∀ᶠ p : S × S in 𝓝 (s,s), ∀ n ∈ Set.Iic N,
      ‖P n (W n p.1) - P n (W n p.2) - A n (W n p.1 - W n p.2)‖ ≤
        δ * ‖W n p.1 - W n p.2‖ := by
    refine (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => ?_
    have hc : ContinuousAt (W n) s :=
      ((hl n).continuousOn s (mem_of_mem_nhds hs)).continuousAt hs
    have ht : Tendsto (fun p : S × S => (W n p.1, W n p.2))
        (𝓝 (s,s)) (𝓝 (W n s, W n s)) :=
      by rw [nhds_prod_eq]; exact (hc.tendsto.comp tendsto_fst).prodMk_nhds (hc.tendsto.comp tendsto_snd)
    have hh := hd n
    rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff] at hh
    exact ht.eventually (hh hδ)
  filter_upwards [hstep, prod_mem_nhds hs hs] with p hp hw'
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := hw'
  let t := ‖a - b‖
  let e (n : ℕ) := w a n - w b n - L n (a - b)
  have he (n) : ‖w a n - w b n‖ ≤ t := by
    simpa only [t, dist_eq_norm] using hlip a ha b hb n
  refine H (t := t) (norm_nonneg _) e ?_ ?_ ?_
  · simp only [e, Prod.fst_sub, hw a ha, hw b hb, h0, sub_self]
  · intro n
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (he n) (((L n).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hL n))))
  · intro n hn
    let X := W n a - W n b
    let Y := (L n (a-b), L (n+1) (a-b))
    have hX : ‖X‖ ≤ t := max_le (he n) (he (n+1))
    have heq' : ((e (n+1)).1, (e n).2) = P n (W n a) - P n (W n b) - A n Y := by
      dsimp only [e, W, Y]
      rw [heq a ha, heq b hb, hlin]
      rfl
    have heq'' : (e n, e (n+1)) = X - Y := rfl
    have hres : ‖P n (W n a) - P n (W n b) - A n X‖ ≤ δ * t :=
      (hp n hn).trans (mul_le_mul_of_nonneg_left hX hδ.le)
    rw [heq', heq'']
    have hlin' : ‖A n X - A n Y‖ ≤ q * ‖X - Y‖ := by
      rw [← map_sub]
      exact ((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))
    rw [← sub_add_sub_cancel (P n (W n a) - P n (W n b)) (A n X) (A n Y), add_comm (_ * _)]
    exact (norm_add_le _ _).trans (add_le_add hres hlin')

end Pesin
