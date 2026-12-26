from t3 import *
rg=random.Random(int(sys.argv[1]));V=int(sys.argv[2])
for r in map(float,sys.argv[3:]):
    e=round(r*V);ok=0;L=[];ex=[]
    for k in range(4):
        # sparse: v-e >= 3 for every part with >= 2 members when r<1: draw until excess (with the single member counted as 2) is right
        for q in range(3000):
            E=rand3p(V,e,rg)
            if r>=1 or excess(E)>=2:break
        ex.append(excess(E));R,m=realise(V,E,seed=k+1,sec=90);ok+=bool(R);L.append(m.split('best')[-1].strip()[:7] if not R else 'ok '+m.split('time')[1].split()[0])
    print('v',V,'e',e,'least v-e',ex,'convex',ok,'of 4',L,flush=True)
