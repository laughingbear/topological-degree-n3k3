/* H10 search: simulated annealing on integer polygons, exact objective.
   usage: search V a4 mode seed seconds start [startfile]
   objective (scaled by 4): mode 0 ("all"): max(|4x+a4*x2s|, |4xs+a4*x2|);  mode 1 ("plus"): max(s(x)(4x+a4 x2s), s(xs)(4xs+a4 x2)), s(0) -> abs
   start: 0 random, 1 screw(V;V/2-1,V/2-2), 2 random torus (a,b), 3 file */
#include "fastlk.c"
#include <time.h>
static double urand(){return rand()/(RAND_MAX+1.0);}
static double nrand(){double u=urand()+1e-12,v=urand();return sqrt(-2*log(u))*cos(2*M_PI*v);}
static int V,a4,mode;
static int objv(int*q){
  int x=q[0],x2=q[1],xs=q[2],x2s=q[3];
  int v1=4*x+a4*x2s, v2=4*xs+a4*x2;
  int o1,o2;
  if(mode==0){o1=abs(v1);o2=abs(v2);} else {
    o1 = x>0? v1 : (x<0? -v1 : abs(v1));
    o2 = xs>0? v2 : (xs<0? -v2 : abs(v2));
  }
  return o1>o2?o1:o2;
}
#define R 4000
static void init(ll*G,int st,FILE*f){
  if(st==3){ for(int i=0;i<4*V;i++){ if(fscanf(f,"%lld",&G[i])!=1){fprintf(stderr,"bad start\n");exit(1);} } return; }
  int a=V/2-1,b=V/2-2;
  if(st==2){a=1+rand()%(V-1); b=1+rand()%(V-1);}
  for(int j=0;j<V;j++){
    if(st==0){for(int t=0;t<4;t++) G[4*j+t]=(ll)(rand()%(2*R+1))-R;}
    else { double ph=2*M_PI*(j+1)/V; G[4*j]=llround(3000*cos(a*ph))+rand()%41-20; G[4*j+1]=llround(3000*sin(a*ph))+rand()%41-20;
           G[4*j+2]=llround(3000*cos(b*ph))+rand()%41-20; G[4*j+3]=llround(3000*sin(b*ph))+rand()%41-20; }
  }
}
int main(int argc,char**argv){
  V=atoi(argv[1]); a4=atoi(argv[2]); mode=atoi(argv[3]); int seed=atoi(argv[4]); double secs=atof(argv[5]); int st=atoi(argv[6]);
  FILE*f= st==3? fopen(argv[7],"r"):NULL;
  srand(seed);
  ll G[4*64],Gb[4*64],Gbest[4*64]; int q[5],qb[5]; int cur=-1,best=-1; long evals=0, restarts=0;
  int bestq[5]={0};
  /* also track best of each component objective, for reporting */
  int bestPlus=-1000000, bestAll=-1;
  clock_t t0=clock(); double restart_len=secs/6.0; double tr=0;
  while(1){
    double el=(double)(clock()-t0)/CLOCKS_PER_SEC; if(el>secs) break;
    /* (re)start */
    int ok=0;
    while(!ok){ init(G,st,f); if(f) rewind(f); ok = minors_ok(G,V) && quant(G,V,q)==0; }
    cur=objv(q); restarts++; double ts=el;
    while(1){
      double e2=(double)(clock()-t0)/CLOCKS_PER_SEC; if(e2>secs||e2-ts>restart_len) break;
      double frac=(e2-ts)/restart_len; double T=8.0*pow(0.02,frac);
      memcpy(Gb,G,sizeof(ll)*4*V);
      int k=rand()%V; double sc=pow(2.0,urand()*11);
      for(int t=0;t<4;t++){ ll v=G[4*k+t]+llround(sc*nrand()); if(v>R)v=R; if(v<-R)v=-R; G[4*k+t]=v; }
      if(urand()<0.15){ int k2=rand()%V; for(int t=0;t<4;t++){ ll v=G[4*k2+t]+llround(sc*nrand()); if(v>R)v=R; if(v<-R)v=-R; G[4*k2+t]=v; } if(!minors_ok_vertex(G,V,k2)){memcpy(G,Gb,sizeof(ll)*4*V);continue;} }
      if(!minors_ok_vertex(G,V,k) || quant(G,V,q)){ memcpy(G,Gb,sizeof(ll)*4*V); continue; }
      evals++;
      int o=objv(q);
      { int sv=mode; mode=0; int oa=objv(q); mode=1; int op=objv(q); mode=sv; if(oa>bestAll) bestAll=oa; if(op>bestPlus) bestPlus=op; }
      if(o>=cur || urand()<exp((o-cur)/T)){ cur=o;
        if(o>best){best=o; memcpy(Gbest,G,sizeof(ll)*4*V); memcpy(bestq,q,sizeof(q));}
      } else memcpy(G,Gb,sizeof(ll)*4*V);
    }
  }
  printf("V %d a4 %d mode %d seed %d start %d evals %ld restarts %ld best4 %d ratio %.5f  x %d x2 %d xs %d x2s %d sigma %d  trackAll4 %d trackPlus4 %d  V2/4*4 %d\n",
    V,a4,mode,seed,st,evals,restarts,best,best/4.0/V/V,bestq[0],bestq[1],bestq[2],bestq[3],bestq[4],bestAll,bestPlus,V*V);
  printf("G");
  for(int i=0;i<4*V;i++) printf(" %lld",Gbest[i]); printf("\n");
  return 0;
}
