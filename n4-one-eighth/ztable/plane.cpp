// Elements: a 0..3, b 4..7, hubs 8..8+M-1 (hub T private to T-th member), W = vertical direction (last)
// chi(p,q,r,W)=O(pqr) planar orientation; chi_t(p,q,r,s)=orientation of lifted points at time of member t.
#include <bits/stdc++.h>
using namespace std; int M,W; vector<array<int,2>> mem; map<vector<int>,int> id; int nv=0;
bool test=false; vector<double> X,Y,S,D,tt; vector<signed char> val; long bad=0,ncl=0; FILE*out;
int grp(int p){return p<4?0:p<8?1:2;}
double det(vector<vector<double>> m){int n=m.size();double d=1;for(int i=0;i<n;i++){int k=i;for(int j=i;j<n;j++)if(fabs(m[j][i])>fabs(m[k][i]))k=j;if(k!=i){swap(m[i],m[k]);d=-d;}d*=m[i][i];for(int j=i+1;j<n;j++){double f=m[j][i]/m[i][i];for(int l=i;l<n;l++)m[j][l]-=f*m[i][l];}}return d;}
int var(vector<int> s,int t){ // sorted, W last if there
  if(s[3]==W)t=-1; auto k=s;k.push_back(t);auto it=id.find(k);if(it!=id.end())return it->second;
  id[k]=++nv; if(test){vector<vector<double>>m;for(int p:s)m.push_back(p==W?vector<double>{0,0,0,1}:vector<double>{1,X[p],Y[p],S[p]+(t<0?0:tt[t])*D[p]});
   val.resize(nv+1);val[nv]=det(m)>0?1:-1;} return nv;}
int lit(vector<int> s,int t){int sg=1;for(int i=0;i<4;i++)for(int j=0;j<3-i;j++)if(s[j]>s[j+1]){swap(s[j],s[j+1]);sg=-sg;}return sg*var(s,t);}
void cl(vector<int> c){ncl++; if(test){bool ok=false;for(int l:c)if(val[abs(l)]*(l>0?1:-1)>0)ok=true;if(!ok)bad++;return;} for(int l:c)fprintf(out,"%d ",l);fputs("0\n",out);}
void gp(vector<int> six,int t,bool planar){ // six sorted, contains W last
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){bool cw=(j==5); if(cw!=planar)continue; int p=six[i],q=six[j];vector<int>o;for(int k=0;k<6;k++)if(k!=i&&k!=j)o.push_back(six[k]);
  int L[3][2]={{lit({p,q,o[0],o[1]},t),lit({p,q,o[2],o[3]},t)},{-lit({p,q,o[0],o[2]},t),lit({p,q,o[1],o[3]},t)},{lit({p,q,o[0],o[3]},t),lit({p,q,o[1],o[2]},t)}};
  for(int s=-1;s<=1;s+=2)for(int m=0;m<8;m++){vector<int>c;for(int k=0;k<3;k++){int u=(m>>k&1)?1:-1; // forbid L0 sign u, L1 sign u*s
     c.push_back(-u*L[k][0]);c.push_back(-u*s*L[k][1]);}cl(c);} } }
int main(int c,char**v){ // enc out.cnf order... | enc TEST seed order...
 int st=2;unsigned seed=0;if(string(v[1])=="TEST"){test=true;seed=atoi(v[2]);st=3;}else out=fopen(v[1],"w");
 for(int i=st;i<c;i++)mem.push_back({v[i][0]-'0',v[i][1]-'0'});M=mem.size();W=8+M;
 if(test){mt19937 g(seed);uniform_real_distribution<double>U(-1,1);double r=0.05+0.9*(seed%10)/10.;double cx[3]={0,2,1},cy[3]={0,0,1.8};
  while(1){X.clear();Y.clear();for(int p=0;p<W;p++){int k=grp(p);X.push_back(cx[k]+r*U(g));Y.push_back(cy[k]+r*U(g));}
   // check SEP by separating-line LP substitute: random lines
   bool ok=true;for(int k=0;k<3;k++){bool f=false;for(int it=0;it<3000&&!f;it++){double th=3.14159*U(g),a=cos(th),b=sin(th),lo=1e9,hi=-1e9;for(int p=0;p<W;p++){double z=a*X[p]+b*Y[p];if(grp(p)==k)lo=min(lo,z);else hi=max(hi,z);}f=lo>hi;}ok&=f;}
   if(ok)break;}
  for(int p=0;p<W;p++){S.push_back(U(g));D.push_back(U(g));}for(int i=0;i<M;i++)tt.push_back(2*U(g));sort(tt.begin(),tt.end());}
 if(!test)fprintf(out,"p cnf %10d %12ld\n",0,0L);
 auto hubs=[&](unsigned m){return __builtin_popcount(m>>8);};
 vector<vector<int>> F4,F5;
 function<void(int,vector<int>&,int,int,vector<vector<int>>&)> rec=[&](int s,vector<int>&cur,int h,int k,vector<vector<int>>&R){if((int)cur.size()==k){R.push_back(cur);return;}for(int p=s;p<W;p++){int nh=h+(p>=8);if(nh>2)break;cur.push_back(p);rec(p+1,cur,nh,k,R);cur.pop_back();}};
 vector<int>cur;rec(0,cur,0,4,F4);rec(0,cur,0,5,F5);
 for(int a=0;a<4;a++)for(int b=4;b<8;b++)for(int x=8;x<W;x++)cl({lit({a,b,x,W},-1)});
 for(auto&q:F4){int l[4];for(int i=0;i<4;i++){vector<int>r;for(int j=0;j<4;j++)if(j!=i)r.push_back(q[j]);r.push_back(W);l[i]=(i%2?-1:1)*lit(r,-1);}
  for(int k=0;k<3;k++){int n=0;for(int p:q)n+=grp(p)==k;if(!n||n==4)continue;for(int s=-1;s<=1;s+=2){vector<int>r;for(int i=0;i<4;i++)r.push_back((grp(q[i])==k?-s:s)*l[i]);cl(r);}}}
 for(auto&f:F5){auto s=f;s.push_back(W);gp(s,-1,true);vector<int>h;for(int p:f)if(p>=8)h.push_back(p-8);
  if(h.size()==2){gp(s,h[0],false);gp(s,h[1],false);}else for(int t=0;t<M;t++)gp(s,t,false);}
 for(auto&q:F4){int h=0;for(int p:q)h+=p>=8;if(h==2)continue;for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)for(int k=j+1;k<M;k++){int A=lit(q,i),B=lit(q,j),C=lit(q,k);cl({-A,B,-C});cl({A,-B,C});}}
 if(test){ // check meaning of "above"
  for(int t=0;t<M;t++){int a=mem[t][0],b=4+mem[t][1],x=8+t;for(int p=0;p<W;p++)if(p!=a&&p!=b&&p!=x){auto H=[&](int q){return S[q]+tt[t]*D[q];};double d=(X[b]-X[a])*(Y[x]-Y[a])-(X[x]-X[a])*(Y[b]-Y[a]);double u=((X[p]-X[a])*(Y[x]-Y[a])-(X[x]-X[a])*(Y[p]-Y[a]))/d,w=((X[b]-X[a])*(Y[p]-Y[a])-(X[p]-X[a])*(Y[b]-Y[a]))/d;double z=H(a)+u*(H(b)-H(a))+w*(H(x)-H(a));int l=lit({a,b,x,p},t);bool up=val[abs(l)]*(l>0?1:-1)>0;if(up!=(H(p)>z))bad+=1000000;}}
  printf("seed %u r clauses %ld violated %ld\n",seed,ncl,bad);return 0;}
 for(int t=0;t<M;t++){int a=mem[t][0],b=4+mem[t][1],x=8+t;for(int p=0;p<W;p++)if(p!=a&&p!=b&&p!=x)cl({lit({a,b,x,p},t)});}
 rewind(out);fprintf(out,"p cnf %10d %12ld\n",nv,ncl);fclose(out);printf("vars %d clauses %ld\n",nv,ncl);}
