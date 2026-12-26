/* Exhaustive EXACT check (whole numbers only).
   k x k blocks of the matrix M(t,i) = y_t(x_i), rows = faces, columns = points.
   A row has at most 3 zero entries (its corners among the block's columns).
   mode 1 (family rows): two rows share at most one zero column.
   mode 0 (any triangular faces as rows): no condition between rows.
   mode 2 (faces or facets as rows): up to 4 zeros, no condition between rows.
   Question: is there a block whose positive entries have at least one perfect
   matching and all perfect matchings of the same sign?  (single-block certificate)
   No pruning by the hand lemma: every multiset of rows is tested.
   usage: ./blocks k mode [prune]; prune=1 skips blocks with fewer than k(k-1)/2 zeros (Lemma 2a, hand proof) */
#include <stdio.h>
#include <stdlib.h>
static int k, mode, maxz;
static int opts[256], nopt;
static int rows[8];
static long long tested = 0, found = 0;

static int popc(int x){ return __builtin_popcount(x); }

/* signed matching counts by DP over rows, columns used = S */
static void check(void){
  static long long pos[1<<8], neg[1<<8];
  int full = (1<<k)-1;
  for(int S=0;S<=full;S++){pos[S]=0;neg[S]=0;}
  pos[0]=1;
  for(int S=0;S<full;S++){
    if(!pos[S] && !neg[S]) continue;
    int r = popc(S);             /* next row */
    int nz = rows[r];            /* zero columns of row r */
    for(int c=0;c<k;c++){
      if(S>>c & 1) continue;
      if(nz>>c & 1) continue;    /* entry is zero */
      int inv = popc(S & ~((1<<(c+1))-1)); /* used columns greater than c */
      int T = S | (1<<c);
      if(inv & 1){ pos[T]+=neg[S]; neg[T]+=pos[S]; }
      else       { pos[T]+=pos[S]; neg[T]+=neg[S]; }
    }
  }
  tested++;
  long long p = pos[full], q = neg[full];
  if((p>0 && q==0) || (q>0 && p==0)){
    found++;
    if(found<=20){
      printf("FOUND pos=%lld neg=%lld rows(zero masks):",p,q);
      for(int r=0;r<k;r++) printf(" %d",rows[r]);
      printf("\n");
    }
  }
}

static int prune=0;
static int zsum(int r){int t=0;for(int s=0;s<r;s++)t+=popc(rows[s]);return t;}
static void rec(int r, int start){
  if(r==k){ if(prune && zsum(k) < k*(k-1)/2) return; check(); return; }
  if(prune && zsum(r) + (k-r)*maxz < k*(k-1)/2) return;
  for(int o=start;o<nopt;o++){
    int z = opts[o];
    if(mode==1){
      int ok=1;
      for(int s=0;s<r;s++) if(popc(rows[s]&z)>=2){ok=0;break;}
      if(!ok) continue;
    }
    rows[r]=z;
    rec(r+1,o);
  }
}

int main(int argc,char**argv){
  k = atoi(argv[1]); mode = atoi(argv[2]); if(argc>3) prune=atoi(argv[3]);
  maxz = (mode==2)?4:3;
  nopt=0;
  for(int z=0;z<(1<<k);z++) if(popc(z)<=maxz) opts[nopt++]=z;
  rec(0,0);
  printf("k=%d mode=%d row options=%d multisets tested=%lld certificates found=%lld\n",
         k,mode,nopt,tested,found);
  return 0;
}
