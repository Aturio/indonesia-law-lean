; Pasal.id — SMT-LIB2 witness query: Pasal 136(1) & Pasal 121(2) interval hole (180 < m < 240)
; Expected solver result: sat (e.g. m = 192 months = 16 years = 12 years + 1/3 aggravation)
(set-logic QF_LIA)
(declare-const m Int)
(assert (and (> m 0) (<= m 240)))
; Negation of Pasal 136(1) determinate prison branches (<=12, 13..36, 37..84, 85..180, =240):
(assert (not (or (<= m 12) (and (> m 12) (<= m 36)) (and (> m 36) (<= m 84)) (and (> m 84) (<= m 180)) (= m 240))))
; Negation of Pasal 121(2) corporate prison branches (<84, 84..180, =240):
(assert (not (or (< m 84) (and (>= m 84) (<= m 180)) (= m 240))))
(check-sat)
(get-model)
