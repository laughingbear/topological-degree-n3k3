#!/bin/sh
# Batch-15 referee: rerun every logged computation (from any folder; paths are relative to this file's folder).
set -e
cd "$(dirname "$0")"
PY=${PY:-python3}
$PY code/t0_model_check.py 400
$PY code/item1_paths.py single inputs/g2cert_k7.json inputs/g2cert_k8.json inputs/g3cert_k9.json
$PY code/item1_paths.py hits inputs/p404_certs_k7.json:all inputs/p404_certs_k8.json:all inputs/p404_certs_k9.json:all
$PY code/item1_paths.py game1 inputs/kill398_k6.json inputs/g1cert_K9c0.json inputs/g401_N22_s911.json.hits.jsonl inputs/g401_N22_s912.json.hits.jsonl inputs/g401_N24_s913.json.hits.jsonl inputs/g401_N24_s914.json.hits.jsonl inputs/g1cert_s911.json inputs/g1cert_s912.json inputs/g1cert_s913.json inputs/g1cert_s914.json
$PY code/item2_flip.py main 1 2 50000 inputs/kill398_k6.json inputs/g2cert_k7.json inputs/g2cert_k8.json inputs/g3cert_k9.json
$PY code/item2_flip.py game1 1 3 60000 inputs/g1cert_s911.json inputs/g1cert_K9c0.json inputs/g1cert_s914.json
$PY code/item2_flip.py s912s913 0 3 200000 inputs/g1cert_s912.json inputs/g1cert_s913.json
$PY code/item2_flip.py deep 0 3 60000 inputs/kill398_k6.json inputs/g2cert_k7.json inputs/g2cert_k8.json inputs/g3cert_k9.json
$PY code/item2_flip.py deep5 0 5 80000 inputs/g2cert_k7.json inputs/g2cert_k8.json
$PY code/item2_flip.py allhits 0 -1 60000 inputs/p404_certs_k7.json:all inputs/p404_certs_k8.json:all inputs/p404_certs_k9.json:all
for a in "k6 inputs/kill398_k6.json 0" "k7 inputs/g2cert_k7.json 1" "k8 inputs/g2cert_k8.json 1" "k9 inputs/g3cert_k9.json 2"; do
  set -- $a; $PY code/item2_certs.py make $1 $2 $3; $PY code/item2_certs.py check $1
done
$PY code/item2c_control.py 150
$PY code/item5_mutation.py inputs/kill398_k6.json inputs/g1cert_K9c0.json inputs/g1cert_s911.json inputs/g1cert_s912.json inputs/g1cert_s913.json inputs/g1cert_s914.json inputs/g2cert_k7.json inputs/g3cert_k9.json
$PY code/item6_peel.py inputs/kill398_k6.json inputs/g2cert_k7.json
# item 8 (optional, slow): exact Phi_true on K6 (~2 min); lower bounds on the others; the k = 7 cutting-plane run takes > 1 h
$PY code/item8_phitrue.py k6 3000 inputs/kill398_k6.json
$PY code/item8_phitrue.py lower 0 inputs/g2cert_k8.json inputs/g3cert_k9.json inputs/g1cert_K9c0.json inputs/g1cert_s911.json
# (stopped by the referee after ~1,000 iterations; partial log out/item8_p404_partial.log)
# $PY code/item8_phitrue.py p404 4000 inputs/g2cert_k7.json inputs/g2cert_k8.json inputs/g3cert_k9.json
echo "all done; logs in out/"
