Carry74.lean  --  formal proof of the 74LS192 carry rule (Lean 4, core only, no Mathlib)

WHAT IS PROVEN
  Q            (b x) = (x / 2^b) % 2                  -- bit b of the counter value
  st           (N c) = c % N                          -- state at clock c (ideal, no transient N)
  carry        b N c = 1 - Q b (st N c)               -- carry = NOT(MSB of terminal state)

  bit_one_iff        d <= x < 2d  ->  (x/d)%2 = 1 <-> d <= x
  Q_eq_one_iff       x < 2^(b+1)  ->  Q b x = 1 <-> 2^b <= x
  carry_zero_iff     c < N        ->  carry b N c = 0 <-> 2^b <= c
  rising_at_terminal carry b N (N-1) = 0  and  carry b N N = 1
  unique_rising      exactly one 0->1 edge per cycle, and its unique position is c = N-1
  edge_on_clock_iff  Q b N = 0 <-> N = 2^(b+1)        -- edge is clock-driven iff N is a power of 2

HOW TO COMPILE
  lean Carry74.lean
  expected: exit code 0, no errors, no sorry, and these printed lines:
    [0, 0, 0, 0, 1, 1, 1, 1]
    [1, 1, 1, 1, 0, 0, 0, 0]
    1
    'Carry74.unique_rising'     depends on axioms: [propext, Quot.sound]
    'Carry74.edge_on_clock_iff' depends on axioms: [propext, Quot.sound]
  verified with Lean 4.36.0 on 2026-12-08.

GOTCHAS (core-only Lean, no Mathlib)
  1. file must be UTF-8 WITHOUT BOM  (PowerShell Set-Content -Encoding utf8 adds a BOM and
     Lean then fails with "expected token" at 1:0)
  2. no 'lemma' keyword in core      -> use 'theorem'
  3. no 'exists-unique' notation     -> state existence and uniqueness separately
  4. no 'by_contra' tactic in core   -> use Nat.le_of_not_lt, or prove the negation directly
  5. 'rw' can close a goal by rfl    -> a following 'omega' then errors "No goals to be solved"

SCOPE / WHAT IS **NOT** PROVEN
  - pulse width, minimum clock pulse width tw, setup/hold      (physics, not math)
  - logic hazards / glitches (needs a delta-cycle timing model; model-dependent)
  - the asynchronous CLR/LOAD semantics of the real 74192