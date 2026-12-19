for V in 7 8 9 10 11 13; do for st in rand rec; do PYTHONPATH=. python3 t4_climb.py III $V 400 ${V}1 $st; done; done
PYTHONPATH=. python3 t4_climb.py III 15 250 151 rec
