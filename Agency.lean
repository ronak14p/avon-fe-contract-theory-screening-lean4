import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Agency
noncomputable section
open Finset
variable {I : Type} {p q w : I → ℝ} {c g : ℝ}

def score (p q : I → ℝ) (i : I) := (p i - q i) / p i

theorem scoreMul (hp : ∀ i, 0 < p i) (q : I → ℝ) (i : I) :
    score p q i * p i = p i - q i :=
  div_mul_cancel₀ _ (hp i).ne'

section Order
variable [LinearOrder I]

def MLRP (p q : I → ℝ) := ∀ i j, i ≤ j → p i * q j ≤ p j * q i

theorem scoreOrder (hp : ∀ i, 0 < p i) :
    MLRP p q ↔ Monotone (score p q) := by
  unfold MLRP Monotone score
  constructor
  · intro h i j hij
    rw [div_le_div_iff₀ (hp i) (hp j)]
    nlinarith [h i j hij]
  · intro h i j hij
    have a := h hij
    rw [div_le_div_iff₀ (hp i) (hp j)] at a
    nlinarith

-- Shift a fixed amount of high-effort expected compensation upward.
theorem transferTest (hp : ∀ i, 0 < p i) :
    MLRP p q ↔ ∀ i j, i ≤ j → ∀ b : ℝ, 0 ≤ b →
      (p i - q i) * (b / p i) ≤ (p j - q j) * (b / p j) := by
  rw [scoreOrder hp]
  have eq (i : I) (b : ℝ) : (p i - q i) * (b / p i) = score p q i * b := by
    unfold score
    ring
  simp_rw [eq]
  constructor
  · exact fun h _ _ hij _ hb => mul_le_mul_of_nonneg_right (h hij) hb
  · intro h i j hij
    simpa using h i j hij 1 zero_le_one
end Order

variable [Fintype I]
def cost (p w : I → ℝ) := ∑ i, p i * w i
def gain (p q w : I → ℝ) := ∑ i, (p i - q i) * w i
def Feasible (p q : I → ℝ) (c : ℝ) (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ c ≤ gain p q w

theorem participation (hq : ∀ i, 0 ≤ q i) (f : Feasible p q c w) :
    0 ≤ cost p w - c := by
  have a : gain p q w ≤ cost p w := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (sub_le_self _ (hq i)) (f.1 i)
  exact sub_nonneg.mpr (f.2.trans a)

theorem possibleOnly (hc : 0 < c) (f : Feasible p q c w) : ∃ i, q i < p i := by
  by_contra! h
  have a : gain p q w ≤ 0 := sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i)) (f.1 i)
  exact hc.not_ge (f.2.trans a)

theorem peak (hp : ∀ i, 0 < p i) (info : ∃ i, q i < p i) :
    ∃ k, 0 < score p q k ∧ ∀ i, score p q i ≤ score p q k := by
  obtain ⟨i,hi⟩ := info
  obtain ⟨k,_,hk⟩ := exists_max_image univ (score p q) ⟨i,mem_univ _⟩
  exact ⟨k, lt_of_lt_of_le (div_pos (sub_pos.mpr hi) (hp i)) (hk i (mem_univ _)),
    fun j => hk j (mem_univ _)⟩

theorem gapIdentity (hp : ∀ i, 0 < p i) (q w : I → ℝ) (g c : ℝ) :
    g * cost p w - c = (gain p q w - c) +
      ∑ i, (g - score p q i) * p i * w i := by
  have a : (∑ i, (g - score p q i) * p i * w i) = g * cost p w - gain p q w := by
    unfold cost gain
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [sub_mul, scoreMul hp]; ring
  rw [a]
  ring

theorem sharp (hp : ∀ i, 0 < p i) (hg : 0 < g) (bound : ∀ i, score p q i ≤ g)
    (f : Feasible p q c w) :
    c / g ≤ cost p w ∧ c * (1 - g) / g ≤ cost p w - c ∧
    (cost p w = c / g ↔ gain p q w = c ∧ ∀ i, w i ≠ 0 → score p q i = g) := by
  have pos (i : I) (_ : i ∈ univ) : 0 ≤ (g - score p q i) * p i * w i :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (bound i)) (hp i).le) (f.1 i)
  have s := sum_nonneg pos
  have h := gapIdentity hp q w g c
  refine ⟨(div_le_iff₀ hg).mpr ?_, (div_le_iff₀ hg).mpr ?_, ?_⟩
  · nlinarith [f.2]
  · nlinarith [f.2]
  rw [eq_div_iff hg.ne']
  constructor
  · intro e
    have z : (∑ i, (g - score p q i) * p i * w i) = 0 := by nlinarith [f.2]
    refine ⟨by nlinarith, fun i hi => ?_⟩
    have a := (sum_eq_zero_iff_of_nonneg pos).mp z i (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hi)).resolve_right
      (hp i).ne')).symm
  · rintro ⟨e,r⟩
    have z : (∑ i, (g - score p q i) * p i * w i) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      · simp [r i hi]
    nlinarith

section Single
variable [DecidableEq I]
def bonus (p : I → ℝ) (c g : ℝ) (k i : I) := if i = k then (c / g) / p k else 0

theorem attain (hp : ∀ i, 0 < p i) (hc : 0 ≤ c) (hg : 0 < g)
    {k : I} (hk : score p q k = g) :
    Feasible p q c (bonus p c g k) ∧ cost p (bonus p c g k) = c / g := by
  have a := hp k
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · unfold bonus
    split <;> positivity
  · have h := scoreMul hp q k
    rw [hk] at h
    unfold gain
    rw [sum_eq_single k]
    · simp only [bonus, if_true, ← h]
      field_simp
      exact le_rfl
    · intro i _ hi
      simp [bonus, hi]
    · simp
  · unfold cost
    rw [sum_eq_single k]
    · simp [bonus]; field_simp
    · intro i _ hi
      simp [bonus, hi]
    · simp

theorem minimumWage (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (hc : 0 < c) (info : ∃ i, q i < p i) :
    ∃ k, 0 < score p q k ∧ (∀ i, score p q i ≤ score p q k) ∧
      let g := score p q k
      let v := bonus p c g k
      Feasible p q c v ∧ 0 ≤ cost p v - c ∧ cost p v = c / g ∧
      cost p v - c = c * (1-g) / g ∧
      ∀ u, Feasible p q c u → cost p v ≤ cost p u ∧
        (cost p u = cost p v ↔ gain p q u = c ∧ ∀ i, u i ≠ 0 → score p q i = g) := by
  obtain ⟨k,hg,b⟩ := peak hp info
  obtain ⟨f,e⟩ := attain hp hc.le hg rfl
  refine ⟨k,hg,b,f,participation hq f,e,?_,?_⟩
  · rw [e]
    field_simp
  · intro u hu
    rw [e]
    exact ⟨(sharp hp hg b hu).1,(sharp hp hg b hu).2.2⟩

omit [DecidableEq I] in
theorem monotoneOptimum [LinearOrder I] (hp : ∀ i, 0 < p i) (hc : 0 < c)
    (hg : 0 < g) (bound : ∀ i, score p q i ≤ g) {t : I} (top : ∀ i, i ≤ t) :
    (∃ v, Feasible p q c v ∧ cost p v = c / g ∧ Monotone v) ↔ score p q t = g := by
  constructor
  · rintro ⟨v,f,e,m⟩
    apply ((sharp hp hg bound f).2.2.mp e).2 t
    intro h
    have z : ∀ i, v i = 0 := fun i => le_antisymm ((m (top i)).trans h.le) (f.1 i)
    have a := f.2
    simp [gain, z, hc.not_ge] at a
  · intro h
    obtain ⟨f,e⟩ := attain hp hc.le hg h
    refine ⟨_,f,e,fun i j hij => ?_⟩
    by_cases hi : i = t
    · have hj : j = t := le_antisymm (top j) (hi.ge.trans hij)
      rw [hj, hi]
    · exact (show bonus p c g t i = 0 by simp [bonus,hi]).le.trans (f.1 j)

end Single
section Ordered
variable [LinearOrder I]
theorem decompose (m : Monotone w) (l : ∀ i, 0 ≤ w i) :
    ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ i, w i = ∑ j, if j ≤ i then z j else 0 := by
  suffices h : ∀ S : Finset I, ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧
      ∀ i ∈ S, w i = ∑ j ∈ S, if j ≤ i then z j else 0 by
    obtain ⟨z,hz,h⟩ := h univ
    exact ⟨z,hz,fun i => h i (mem_univ _)⟩
  intro S
  induction S using induction_on_max with
  | empty => exact ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  | insert a S lt ih =>
    obtain ⟨z,hz,h⟩ := ih
    have na : a ∉ S := fun ha => (lt a ha).false
    have bound : ∑ j ∈ S, z j ≤ w a := by
      rcases S.eq_empty_or_nonempty with e|ne
      · simpa [e] using l a
      let b := S.max' ne
      have e : ∑ j ∈ S, z j = w b := by
        rw [h b (max'_mem S ne)]
        exact sum_congr rfl fun j hj => (if_pos (le_max' S j hj)).symm
      exact e.le.trans (m (lt b (max'_mem S ne)).le)
    refine ⟨fun j => if j = a then w a - ∑ k ∈ S, z k else z j, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact sub_nonneg.mpr bound
      · exact hz j
    · intro i hi
      rw [sum_insert na]
      have eq : (∑ j ∈ S, if j ≤ i then (if j = a then w a - ∑ k ∈ S, z k else z j)
          else 0) = ∑ j ∈ S, if j ≤ i then z j else 0 :=
        sum_congr rfl fun j hj => by rw [if_neg (lt j hj).ne]
      rw [eq]
      rcases mem_insert.mp hi with e|e
      · subst i
        have k : (∑ j ∈ S, if j ≤ a then z j else 0) = ∑ j ∈ S, z j :=
          sum_congr rfl fun j hj => if_pos (lt j hj).le
        simp [k]
      · rw [if_neg (lt i e).not_ge, zero_add, ← h i e]

def tail (p : I → ℝ) (j : I) := ∑ i, if j ≤ i then p i else 0
def stairs (z : I → ℝ) (i : I) := ∑ j, if j ≤ i then z j else 0

theorem rearrange (p q z : I → ℝ) :
    cost p (stairs z) = cost (tail p) z ∧ gain p q (stairs z) = gain (tail p) (tail q) z := by
  have e (v : I → ℝ) : cost v (stairs z) = cost (tail v) z := by
    unfold cost stairs tail
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp
  have sub (v t u : I → ℝ) : gain v t u = cost v u - cost t u := by
    simp [gain,cost,sub_mul,sum_sub_distrib]
  exact ⟨e p,by rw [sub,sub,e,e]⟩

theorem orderedMinimum (hp : ∀ i, 0 < p i) (hc : 0 < c) (info : ∃ j, tail q j < tail p j) :
    ∃ k, 0 < score (tail p) (tail q) k ∧
      (∀ i, score (tail p) (tail q) i ≤ score (tail p) (tail q) k) ∧
      let g := score (tail p) (tail q) k
      let v := stairs (bonus (tail p) c g k)
      Feasible p q c v ∧ Monotone v ∧ cost p v = c / g ∧
      ∀ u, Feasible p q c u → Monotone u → c / g ≤ cost p u := by
  have pos (i : I) : 0 < tail p i := by
    apply sum_pos'
    · intro j _
      split
      · exact (hp j).le
      · exact le_rfl
    · exact ⟨i,mem_univ _,by simpa using hp i⟩
  obtain ⟨k,hg,b⟩ := peak pos info
  obtain ⟨f,e⟩ := attain pos hc.le hg rfl
  refine ⟨k,hg,b,⟨?_,(rearrange p q _).2.ge.trans' f.2⟩,?_,(rearrange p q _).1.trans e,?_⟩
  · intro i
    exact sum_nonneg fun j _ => by split; exact f.1 j; exact le_rfl
  · intro i j ij
    refine sum_le_sum fun a _ => ?_
    by_cases h : a ≤ i
    · rw [if_pos h,if_pos (h.trans ij)]
    · rw [if_neg h]; split; exact f.1 a; exact le_rfl
  · intro u hu m
    obtain ⟨z,hz,h⟩ := decompose m hu.1
    have a : u = stairs z := funext h
    rw [a,(rearrange p q z).1]
    exact (sharp pos hg b (w := z) ⟨hz,by rw [← (rearrange p q z).2, ← a]; exact hu.2⟩).1
theorem orderedPrice (hp : ∀ i, 0 < p i) (hc : 0 < c) :
    (∃ v, Feasible p q c v ∧ Monotone v) ↔ ∃ j, tail q j < tail p j := by
  constructor
  · rintro ⟨v,f,m⟩
    obtain ⟨z,hz,h⟩ := decompose m f.1
    have a : v = stairs z := funext h
    exact possibleOnly hc (w := z) ⟨hz,by rw [← (rearrange p q z).2, ← a]; exact f.2⟩
  · intro info
    obtain ⟨_,_,_,f,m,_⟩ := orderedMinimum hp hc info
    exact ⟨_,f,m⟩

end Ordered
end
end Agency
