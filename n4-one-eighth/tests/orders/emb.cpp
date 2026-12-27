// does an order on [n]x[n] (possibly partial: only pairs listed) contain the regular Z 4x4 (or its transpose; labels free, time direction free)?
// Z: 00<01<10<11<02<03<12<13<20<21<30<31<22<23<32<33. backtracking over labels a0..a3,b0..b3
#include <bits/stdc++.h>
using namespace std; int n; vector<int> pos; int P(int a,int b,bool tr){return tr?pos[b*n+a]:pos[a*n+b];}
int Zs[16][2]={{0,0},{0,1},{1,0},{1,1},{0,2},{0,3},{1,2},{1,3},{2,0},{2,1},{3,0},{3,1},{2,2},{2,3},{3,2},{3,3}};
int rk[4][4]; long long nodes=0; int A[4],B[4];
int seqv[8]={0,4,1,5,6,2,7,3}; // a0 b0 a1 b1 b2 a2 b3 a3
bool ok(int d,bool tr,int sg){ // check all pairs among chosen
 vector<pair<int,int>> v;for(int i=0;i<4;i++)if(A[i]>=0)for(int j=0;j<4;j++)if(B[j]>=0){int p=P(A[i],B[j],tr);if(p<0)return false;v.push_back({rk[i][j],sg*p});}
 sort(v.begin(),v.end());for(size_t k=1;k<v.size();k++)if(v[k].second<=v[k-1].second)return false;return true;}
bool rec(int d,bool tr,int sg){nodes++;if(d==8)return true;int s=seqv[d];int*X=s<4?&A[s]:&B[s-4];
 for(int x=0;x<n;x++){bool dup=false;if(s<4){for(int i=0;i<4;i++)dup|=A[i]==x;}else for(int i=0;i<4;i++)dup|=B[i]==x;if(dup)continue;*X=x;if(ok(d,tr,sg)&&rec(d+1,tr,sg))return true;*X=-1;}return false;}
int main(){int m;string name;for(int i=0;i<16;i++)rk[Zs[i][0]][Zs[i][1]]=i;while(cin>>name>>n>>m){pos.assign(n*n,-1);for(int i=0;i<m;i++){int a,b;cin>>a>>b;pos[a*n+b]=i;}bool f=false;for(int tr=0;tr<2&&!f;tr++)for(int sg=1;sg>=-1&&!f;sg-=2){memset(A,-1,16);memset(B,-1,16);f=rec(0,tr,sg);if(f){printf("%s n=%d members=%d CONTAINS Z%s: a",name.c_str(),n,m,tr?" (a,b exchanged)":"");for(int i=0;i<4;i++)printf(" %d",A[i]);printf(" b");for(int i=0;i<4;i++)printf(" %d",B[i]);puts("");}}if(!f)printf("%s n=%d members=%d no Z\n",name.c_str(),n,m);fflush(stdout);}}
