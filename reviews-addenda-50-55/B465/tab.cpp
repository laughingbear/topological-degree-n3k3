// density statement alone: count (p<p',q<q') for which a table row with all hits exists
#include <bits/stdc++.h>
using namespace std; int n; vector<vector<int>> t; // -1 none, else 0..N-1
int N; vector<vector<int>> cp,cq; mt19937 g(465);
bool hP(int p,int a,int b){return cp[p][b]-cp[p][a+1]>0;} // hub strictly between a<b
bool hQ(int q,int a,int b){return cq[q][b]-cq[q][a+1]>0;}
void test(string nm){
  long m=0; N=0; for(auto&r:t)for(int x:r){m+=x>=0;N=max(N,x+1);}
  for(int i=0;i<n;i++){set<int>s,u;for(int j=0;j<n;j++){if(t[i][j]>=0&&!s.insert(t[i][j]).second){puts("row dup");exit(1);} if(t[j][i]>=0&&!u.insert(t[j][i]).second){puts("col dup");exit(1);}}}
  cp.assign(n,vector<int>(N+2,0));cq=cp;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(t[i][j]>=0){cp[i][t[i][j]+1]++;cq[j][t[i][j]+1]++;}
  for(int i=0;i<n;i++)for(int k=0;k<=N;k++){cp[i][k+1]+=cp[i][k];cq[i][k+1]+=cq[i][k];}
  long four=0; long r[11]={0},f[11]={0},ties=0;
  for(int p=0;p<n;p++)for(int P=p+1;P<n;P++)for(int q=0;q<n;q++){int e=t[p][q],A=t[P][q];if(e<0||A<0)continue;for(int Q=q+1;Q<n;Q++){
    int B=t[p][Q],O=t[P][Q]; if(B<0||O<0)continue; four++; if(A==B||e==O){ties++;continue;}
    int k; bool ok=false;
    auto colsM=[&](int a,int b,int c,int d){for(int x=Q+1;x<n;x++)if(hQ(x,a,b)&&hQ(x,c,d))return true;return false;};
    auto rowsM=[&](int a,int b,int c,int d){for(int x=P+1;x<n;x++)if(hP(x,a,b)&&hP(x,c,d))return true;return false;};
    if(e<A&&e<B){k=1;int m=min(A,B);for(int s=e+1;s<m&&!ok;s++)if(cq[Q][s+1]>cq[Q][s]){ok=cp[P][m]-cp[P][s]>0;break;}}
    else if(e>A&&e>B){k=2;int m=max(A,B);for(int s=m+1;s<e;s++)if(cp[P][s+1]>cp[P][s]){ok=cq[Q][e]-cq[Q][s]>0;break;}}
    else if(A<e){ if(O<A){k=3;ok=colsM(e,B,O,A);} else if(O<e){k=4;ok=hP(P,e,B);} else if(O<B){k=5;ok=hQ(Q,A,e);} else {k=6;ok=rowsM(A,e,B,O);} }
    else { if(O<B){k=7;ok=rowsM(e,A,O,B);} else if(O<e){k=8;ok=hQ(Q,e,A);} else if(O<A){k=9;ok=hP(P,B,e);} else {k=10;ok=colsM(B,e,A,O);} }
    r[k]++; f[k]+=ok; }}
  long tot=0;for(int k=1;k<11;k++)tot+=f[k];
  printf("%-34s n=%d members/n2=%.3f hubs/n=%.2f rect=%ld ties=%ld TABLES=%ld (%.3f) |",nm.c_str(),n,m/(double)n/n,N/(double)n,four,ties,tot,four?tot/(double)four:0.);
  for(int k=1;k<11;k++)printf(" %ld/%ld",f[k],r[k]);puts("");fflush(stdout);
}
template<class F> void mk(F f){t.assign(n,vector<int>(n,-1));for(int i=0;i<n;i++)for(int j=0;j<n;j++)t[i][j]=f(i,j);}
int main(){ for(int nn:{64,128}){ n=nn; int n0=n;
  mk([&](int i,int j){return i+j;});test("i+j");
  mk([&](int i,int j){return 2*n-i-j;});test("-i-j");
  mk([&](int i,int j){return i-j+n;});test("i-j (new example type)");
  mk([&](int i,int j){return j-i+n;});test("j-i (Pak type)");
  mk([&](int i,int j){return (i+j)%n;});test("i+j mod n");
  mk([&](int i,int j){return (i-j+n)%n;});test("i-j mod n");
  mk([&](int i,int j){return i^j;});test("xor");
  int b=0;while((1<<b)<n)b++; auto rev=[&](int x){int y=0;for(int k=0;k<b;k++)y|=((x>>k)&1)<<(b-1-k);return y;};
  mk([&](int i,int j){return rev(i^j);});test("xor bit-reversed time");
  mk([&](int i,int j){return rev(i)^j;});test("rev(i) xor j");
  mk([&](int i,int j){return rev(i)^rev(j);});test("rev xor rev");
  mk([&](int i,int j){return (rev(i)+j)%n;});test("rev(i)+j");
  mk([&](int i,int j){return rev((i+j)%n);});test("rev(i+j)");
  mk([&](int i,int j){return rev((i-j+n)%n);});test("rev(i-j)");
  {vector<int>a(n),c(n),d(n);iota(a.begin(),a.end(),0);c=a;d=a;shuffle(a.begin(),a.end(),g);shuffle(c.begin(),c.end(),g);shuffle(d.begin(),d.end(),g);
   mk([&](int i,int j){return d[(a[i]+c[j])%n];});test("random isotope of Z_n");
   mk([&](int i,int j){return (a[i]+c[j])%n;});test("random rows/cols, Z_n time");}
  // blocks active at different times: s x s blocks, block (I,J) uses hub block L(I,J)
  for(int s:{4,8,16}){int m=n/s;
   for(int sg=0;sg<4;sg++) mk([&](int i,int j){int I=i/s,J=j/s,x=i%s,y=j%s;int L=(sg&1)?(I-J+m)%m:(I+J)%m;int l=(sg&2)?(x-y+s)%s:(x+y)%s;return L*s+l;}),test("blocks s="+to_string(s)+" sg="+to_string(sg));}
  // disjoint blocks only on the diagonal with own time windows (density 1/m)
  for(int m:{4,8}){int s=n/m; for(int o=0;o<2;o++){mk([&](int i,int j){int I=i/s,J=j/s;if(I!=(o?m-1-J:J))return -1;return I*s+((i%s)-(j%s)+s)%s;});test("diag blocks m="+to_string(m)+" o="+to_string(o));}}
  // random sparse latin-ish greedy
  for(double e:{0.5,0.15,0.05}){t.assign(n,vector<int>(n,-1));vector<vector<char>>R(n,vector<char>(n,0)),K=R;
   for(int it=0;it<40*n*n;it++){int i=g()%n,j=g()%n,h=g()%n;if(t[i][j]>=0||R[i][h]||K[j][h])continue;long c=0;if((g()%1000)/1000.0>0.2)continue;t[i][j]=h;R[i][h]=K[j][h]=1;static long cnt;if(it==0)cnt=0;cnt++;if(cnt>e*n*n){cnt=0;break;}}
   test("random partial e="+to_string(e).substr(0,4));}
 }}
