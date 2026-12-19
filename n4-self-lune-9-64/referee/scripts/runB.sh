for O in Ia Ib II ThB Z absZ; do for V in 9 12; do PYTHONPATH=. python3 t4_climb.py $O $V 300 7$V rand; done; PYTHONPATH=. python3 t4_climb.py $O 11 300 5 rec; done
