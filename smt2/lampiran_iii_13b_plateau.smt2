; Pasal.id — SMT-LIB2 witness query: UU 1/2026 Lampiran III full 4-tier exact-Rupiah formula & Rp13B plateau
; Expected solver result: sat (distinct fines 13B <= a < b <= 50B yield identical 730-day cap)
(set-logic QF_LIA)
(declare-const a Int) ; exact IDR Rupiah
(declare-const b Int) ; exact IDR Rupiah
(define-fun uncapped_idr ((x Int)) Int
  (ite (<= x 0) 0
  (ite (<= x 1000000) 1
  (ite (<= x 50000000) (div x 1000000)
  (ite (<= x 500000000) (+ 50 (div (- x 50000000) 5000000))
  (ite (<= x 2000000000) (+ 140 (div (- x 500000000) 10000000))
       (+ 290 (div (- x 2000000000) 25000000))))))))
(define-fun capped_idr ((x Int)) Int
  (ite (> (uncapped_idr x) 730) 730 (uncapped_idr x)))
(assert (>= a 13000000000))
(assert (<= b 50000000000))
(assert (< a b))
(assert (= (capped_idr a) (capped_idr b)))
(check-sat)
(get-model)
