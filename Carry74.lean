import Init.Omega

/-!
74LS192 进位信号的正确取法：`carry = ¬Q_b`，其中 `b = ⌊log2(N-1)⌋`。
这里证明：在一个完整周期内，它恰好发生一次 0→1 跳变，且就在 N-1 → 0 处。

只用 Lean core（不 import Mathlib），所以不能用 `lemma` / `∃!` / `by_contra` 这些 Mathlib 记法。
-/

namespace Carry74

/-- 计数器读数为 x 时第 b 位（0 起）的值 -/
def Q (b x : Nat) : Nat := (x / 2 ^ b) % 2

/-- 第 c 拍的计数状态（理想序列：忽略只存在一瞬间的暂态状态 N） -/
def st (N c : Nat) : Nat := c % N

/-- 进位信号 = 末态最高位取反 -/
def carry (b N c : Nat) : Nat := 1 - Q b (st N c)

/-! ---------------- 1. 算术引理 ---------------- -/

/-- d ≤ x < 2d 时 ⌊x/d⌋ mod 2 = 1 -/
theorem bit_one_iff (d x : Nat) (_hd : 0 < d) (hx : x < 2 * d) :
    (x / d) % 2 = 1 ↔ d ≤ x := by
  constructor
  · intro h
    exact Nat.le_of_not_lt (by
      intro hxd
      have h0 : x / d = 0 := Nat.div_eq_of_lt hxd
      rw [h0] at h
      omega)
  · intro hge
    have hdiv : x / d = 1 :=
      Nat.div_eq_of_lt_le (k := 1) (n := d) (m := x) (by omega) (by omega)
    rw [hdiv]

/-- x < 2^(b+1) 时，第 b 位为 1 ⟺ x ≥ 2^b -/
theorem Q_eq_one_iff (b x : Nat) (hx : x < 2 ^ (b + 1)) :
    Q b x = 1 ↔ 2 ^ b ≤ x := by
  have hd : 0 < 2 ^ b := Nat.two_pow_pos b
  have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2] at hx
  exact bit_one_iff (2 ^ b) x hd hx

/-! ---------------- 2. 主命题 ---------------- -/

/-- c < N 时 carry = 0 ⟺ 该位为 1 -/
theorem carry_zero_iff (N b c : Nat) (hN : 2 ≤ N)
    (hb2 : N - 1 < 2 ^ (b + 1)) (hc : c < N) :
    carry b N c = 0 ↔ 2 ^ b ≤ c := by
  have hsc : st N c = c := Nat.mod_eq_of_lt hc
  have hlt : c < 2 ^ (b + 1) := by omega
  have hQ := Q_eq_one_iff b c hlt
  have hQ2 : Q b c < 2 := by
    unfold Q
    exact Nat.mod_lt _ (by decide)
  unfold carry
  rw [hsc]
  constructor
  · intro h
    have h1 : Q b c = 1 := by omega
    exact hQ.mp h1
  · intro hle
    have h1 : Q b c = 1 := hQ.mpr hle
    omega

/-- 那一次跳变确实在 c = N-1 -/
theorem rising_at_terminal (N b : Nat) (hN : 2 ≤ N)
    (hb1 : 2 ^ b ≤ N - 1) (hb2 : N - 1 < 2 ^ (b + 1)) :
    carry b N (N - 1) = 0 ∧ carry b N N = 1 := by
  constructor
  · exact (carry_zero_iff N b (N - 1) hN hb2 (by omega)).mpr hb1
  · unfold carry st Q
    simp [Nat.mod_self]

/-- 主命题：一周期内恰好一次 0→1（存在 + 唯一） -/
theorem unique_rising (N b : Nat) (hN : 2 ≤ N)
    (hb1 : 2 ^ b ≤ N - 1) (hb2 : N - 1 < 2 ^ (b + 1)) :
    (carry b N (N - 1) = 0 ∧ carry b N N = 1) ∧
      (∀ c, c < N → carry b N c = 0 → carry b N (c + 1) = 1 → c = N - 1) := by
  refine ⟨rising_at_terminal N b hN hb1 hb2, ?_⟩
  intro c hc h0 h1
  have hcp : 2 ^ b ≤ c := (carry_zero_iff N b c hN hb2 hc).mp h0
  have hle : c + 1 ≤ N := by omega
  have hnot : ¬ c + 1 < N := by
    intro hlt
    have hz : carry b N (c + 1) = 0 :=
      (carry_zero_iff N b (c + 1) hN hb2 hlt).mpr (by omega)
    omega
  omega

/-! ---------------- 3. 附命题：2 的幂 ---------------- -/

/-- 进位边沿由时钟决定 ⟺ N = 2^(b+1) -/
theorem edge_on_clock_iff (N b : Nat)
    (h1 : 2 ^ b ≤ N - 1) (h2 : N - 1 < 2 ^ (b + 1)) :
    Q b N = 0 ↔ N = 2 ^ (b + 1) := by
  have hNle : N ≤ 2 ^ (b + 1) := by omega
  constructor
  · intro h0
    have hnot : ¬ N < 2 ^ (b + 1) := by
      intro hlt
      have hb : 2 ^ b ≤ N := by omega
      have hone : Q b N = 1 := (Q_eq_one_iff b N hlt).mpr hb
      omega
    omega
  · intro hN
    subst hN
    unfold Q
    rw [Nat.pow_succ, Nat.mul_div_right 2 (Nat.two_pow_pos b)]

end Carry74

open Carry74

/-! ---------------- 4. 数值自检 & 公理检查 ---------------- -/

-- 模 8（b=2）：QC 一个周期 = 0 0 0 0 1 1 1 1
#eval (List.range 8).map (fun c => Q 2 c)
-- 进位 = ¬QC
#eval (List.range 8).map (fun c => carry 2 8 c)
-- 唯一的 0→1 跳变在 c = 7（也就是 7→0 那一步）
example : (List.range 8).filter
    (fun c => carry 2 8 c == 0 && carry 2 8 (c + 1) == 1) = [7] := by decide
-- 模 6 也唯一，但在 c = 5
example : (List.range 6).filter
    (fun c => carry 2 6 c == 0 && carry 2 6 (c + 1) == 1) = [5] := by decide
-- 模 6 时第 b 位在状态 N 处不是 0 → 边沿不是时钟给的（2^3 = 8 ≠ 6）
#eval Q 2 6
-- 定理依赖的公理（应当只有 propext / Quot.sound / Classical.choice 之类，没有 sorryAx）
#print axioms Carry74.unique_rising
#print axioms Carry74.edge_on_clock_iff