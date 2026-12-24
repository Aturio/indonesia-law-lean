; Pasal.id — SMT-LIB2 witness query: Pasal 136 ayat (1) fine-only > Kategori III gap
; Expected solver result: sat (e.g. cat = 4 [Pasal 573/574] or cat = 6 [Pasal 518])
(set-logic QF_LIA)
(declare-const cat Int)
(assert (and (>= cat 1) (<= cat 8)))
; Fine-only offense is only covered by Pasal 136(1)(a) when cat <= 3:
(assert (not (<= cat 3)))
(check-sat)
(get-model)
