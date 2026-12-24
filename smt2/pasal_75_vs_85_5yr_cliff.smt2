; Pasal.id — SMT-LIB2 witness query: Pasal 75 (<= 60m) vs Pasal 85 (< 60m) exact 5-year cliff
; Expected solver result: sat (unique model m = 60 months = 5 years, matching 54 live KUHP Pasals)
(set-logic QF_LIA)
(declare-const m Int)
(assert (> m 0))
(assert (<= m 60))       ; Pasal 75: paling lama 5 tahun
(assert (not (< m 60)))  ; Pasal 85(1) & Pasal 71(1): kurang dari / di bawah 5 tahun
(check-sat)
(get-model)
