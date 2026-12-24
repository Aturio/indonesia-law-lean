; Pasal.id — SMT-LIB2 unsat check: Pasal 17(3)-(4)/21(3)-(4) vs all 7 living KUHP minimum-khusus profiles
; Checks BOTH Pasal 17(4)/21(4) 180-month life/death cap, 2/3 determinate prison ceilings,
; AND cumulative fine minimum khusus in exact Rupiah (Pasal 603, 604, 605).
; Expected solver result: unsat (no living KUHP Pasal creates an infeasible attempt/aiding range)
(set-logic QF_LIA)
(declare-const min_m Int)
(declare-const max_m Int)
(declare-const has_life_or_death Bool)
(declare-const min_fine_idr Int)
(declare-const max_fine_idr Int)
(assert (or
  (and (= min_m 60) (= max_m 240) (= has_life_or_death true)  (= min_fine_idr 0)         (= max_fine_idr 0))          ; Pasal 598, 599(a), 600
  (and (= min_m 60) (= max_m 180) (= has_life_or_death false) (= min_fine_idr 0)         (= max_fine_idr 0))          ; Pasal 599(b)-(c)
  (and (= min_m 60) (= max_m 240) (= has_life_or_death false) (= min_fine_idr 0)         (= max_fine_idr 0))          ; Pasal 599(d)
  (and (= min_m 36) (= max_m 240) (= has_life_or_death true)  (= min_fine_idr 0)         (= max_fine_idr 0))          ; Pasal 601
  (and (= min_m 24) (= max_m 240) (= has_life_or_death true)  (= min_fine_idr 10000000)  (= max_fine_idr 2000000000)) ; Pasal 603, 604
  (and (= min_m 12) (= max_m 60)  (= has_life_or_death false) (= min_fine_idr 50000000)  (= max_fine_idr 500000000))  ; Pasal 605 (UU 1/2026 Angka 48)
))
(assert (or
  (and has_life_or_death (> min_m 180))
  (> (* 3 min_m) (* 2 max_m))
  (> (* 3 min_fine_idr) (* 2 max_fine_idr))
))
(check-sat)
