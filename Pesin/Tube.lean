module

public import Pesin.WeightedChart

/-!
# The fast set in the original coordinates

The rescaled orbit equations characterize the actual points that stay
inside the tube, including its boundary.
-/

@[expose] public section

namespace Pesin

/-- The orbit starting from `x` under a sequence of maps. -/
def path {X : Type*} (F : ℕ → X → X) (x : X) : ℕ → X
  | 0 => x
  | n+1 => F n (path F x n)

/-- Points that stay within the prescribed exponential distance at every time. -/
def tube {X : Type*} [MetricSpace X] (F : ℕ → X → X) (z : ℕ → X) (g : ℝ) : Set X :=
  {x | ∀ n, dist (path F x n) (z n) ≤ scale (-g) n}

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
    {F : ℕ → S × V → S × V} {z : ℕ → S × V} {g : ℝ}
local notation "E" => S × V

/-- Restore the actual path from its rescaled displacements. -/
theorem path_eq_offset {w : ℕ → E}
    (he : ∀ n, F n (offset g n (z n) (w n)) = offset g (n+1) (z (n+1)) (w (n+1))) :
    ∀ n, path F (z 0 + w 0) n = offset g n (z n) (w n) := by
  intro n
  induction n with
  | zero => simp [path, offset, scale]
  | succ n ih => rw [path, ih, he]

/-- Rescale any orbit in the tube. -/
theorem exists_scaled_of_mem_tube {u : E} (hu : z 0 + u ∈ tube F z g) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ ≤ 1) ∧ v 0 = u ∧
      ∀ n, F n (offset g n (z n) (v n)) = offset g (n+1) (z (n+1)) (v (n+1)) := by
  let x := path F (z 0 + u)
  let v := fun n => (scale (-g) n)⁻¹ • (x n - z n)
  have hv (n) : offset g n (z n) (v n) = x n := by
    dsimp only [offset, v]
    rw [smul_inv_smul₀ (scale_pos _ _).ne', add_sub_cancel]
  refine ⟨v, ?_, ?_, fun n => by rw [hv, hv]; rfl⟩
  · intro n
    have hd := offset_dist g n (z n) (v n) 0
    rw [hv, show offset g n (z n) 0 = z n by simp [offset], dist_zero_right] at hd
    exact le_of_mul_le_mul_left (by rw [← hd, mul_one]; exact hu n) (scale_pos _ _)
  · simp [v, x, path, scale]

/-- Pointwise characterization using uniqueness in the rescaled unit ball. -/
theorem mem_tube_iff {s : S} {t : V} {w : ℕ → E}
    (hb : ∀ n, ‖w n‖ ≤ 1) (hw : (w 0).1 = s)
    (he : ∀ n, F n (offset g n (z n) (w n)) = offset g (n+1) (z (n+1)) (w (n+1)))
    (unique : ∀ v : ℕ → E, (∀ n, ‖v n‖ ≤ 1) → (v 0).1 = s →
      (∀ n, F n (offset g n (z n) (v n)) = offset g (n+1) (z (n+1)) (v (n+1))) → v = w) :
    z 0 + (s,t) ∈ tube F z g ↔ t = (w 0).2 := by
  constructor
  · intro h
    obtain ⟨v, hv, hv0, hf⟩ := exists_scaled_of_mem_tube h
    have h' := unique v hv (by rw [hv0]) hf
    exact congrArg Prod.snd (hv0.symm.trans (congrFun h' 0))
  · intro ht
    have h : (s,t) = w 0 := Prod.ext hw.symm ht
    rw [h]
    intro n
    rw [path_eq_offset he]
    exact offset_mem g n (z n) (hb n)

end Pesin
