// Reconstructed exact connected-support generator for energy <=12,
// target coefficient 6 modulo16. No external input.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using VI=vector<int>;
struct E {int u,v,w;}; using Ed=vector<E>;
// Invariant incidence signatures followed by all tied-class permutations.
VI canon(int n,const Ed&e,bool und){
 int label[9],last[9],groups=0;
 array<array<int,6>,9> deg{};
 for(auto x:e){int a=x.w-1;deg[x.u][a]++;deg[x.v][und?a:a+2]++;if(x.u==x.v)deg[x.u][4+a]++;}
 iota(label,label+n,0);
 sort(label,label+n,[&](int i,int j){return make_pair(deg[i],i)<make_pair(deg[j],j);});
 for(int i=0;i<n;i++)if(i+1==n||deg[label[i]]!=deg[label[i+1]])last[groups++]=i+1;
 VI best,tmp(e.size());
 while(true){
  int ren[9];for(int i=0;i<n;i++)ren[label[i]]=i;
  for(int h=0;h<(int)e.size();h++){int a=ren[e[h].u],b=ren[e[h].v];if(und&&a>b)swap(a,b);tmp[h]=2*(9*a+b)+e[h].w-1;}
  sort(tmp.begin(),tmp.end());if(best.empty()||tmp<best)best=tmp;
  int g=0;for(;g<groups;g++)if(next_permutation(label+(g?last[g-1]:0),label+last[g]))break;
  if(g==groups)break;
 }
 return best;
}
Ed decode(const VI&v){Ed e;for(int h:v)e.push_back({h/18,h/2%9,h%2+1});return e;}
int binaryrank(const int r[],int mask,int n){int basis[9]{},rank=0;for(int i=0;i<n;i++)if(mask>>i&1){int x=r[i]&mask;while(x){int k=31-__builtin_clz((unsigned)x);if(!basis[k]){basis[k]=x;rank++;break;}x^=basis[k];}}return rank;}
bool fit(int n,const Ed&e,int need){
 if(need<=0)return true;if(need>n)return false;
 int a=0,b=0,r[9]{},t=0;for(auto x:e){a|=1<<x.u;b|=1<<x.v;t+=abs(x.w);if(x.w&1)r[x.u]|=1<<x.v;}
 int o=a&b,h=__builtin_popcount((unsigned)o);
 return t>=2*need&&h>=need&&h<=t-need&&binaryrank(r,o,n)<=h-need&&binaryrank(r,(1<<n)-1,n)<=n-need;
}
// Number of nonzero Smith pivots modulo16; may stop above supplied limit.
// The active block is always a residue matrix modulo q.
int gen(int n,const Ed&e,int limit){
 int a[9][9]{};for(int i=0;i<n;i++)a[i][i]=6;
 for(auto x:e)a[x.u][x.v]=(a[x.u][x.v]+x.w)&15;
 int k=0,q=16;
 while(k<n&&q>1){
  int i,j=-1;for(i=k;i<n&&j<0;i++)for(int v=k;v<n;v++)if(a[i][v]&1){j=v;break;}
  if(j<0){q>>=1;for(int r=k;r<n;r++)for(int c=k;c<n;c++)a[r][c]>>=1;continue;}i--;
  if(++k>limit)return k;int h=k-1;
  if(i!=h)for(int v=h;v<n;v++)swap(a[h][v],a[i][v]);
  if(j!=h)for(int v=h;v<n;v++)swap(a[v][h],a[v][j]);
  int inv=1;while((inv*a[h][h]&(q-1))!=1)inv+=2;
  for(int r=k;r<n;r++){int m=(a[r][h]*inv)&(q-1);if(!m)continue;for(int c=k;c<n;c++)a[r][c]=(a[r][c]-m*a[h][c])&(q-1);}
 }
 return k;
}
int root(int*p,int i){while(p[i]!=i)i=p[i];return i;}
int loss(int n,Ed&e,int need){
 if(!fit(n,e,need))return -1;
 int par[9];iota(par,par+n,0);VI freebits;
 for(int i=0;i<(int)e.size();i++){int u=root(par,e[i].u),v=root(par,e[i].v);if(u!=v)par[u]=v;else freebits.push_back(i);}
 int best=-1;
 for(int k=0;k<(1<<(int)freebits.size());k++){
  if(k){int j=freebits[__builtin_ctz((unsigned)k)];e[j].w=-e[j].w;}
  if(best<3){int z=gen(n,e,n-max(need,best+1));best=max(best,min(3,n-z));}
  if(best>=3)break;
 }
 for(auto&x:e)x.w=abs(x.w);
 return best<need?-1:best;
}
struct Cmp{
 int n;map<VI,int> records;
 long long calls[13]{},fits[13]{};
 void accept(Ed&e,int cost){
  calls[cost]++;int need=max(0,3-(12-cost)/2);
  if(!fit(n,e,need))return;fits[cost]++;
  int z=loss(n,e,need);if(z<0)return;
  auto [it,add]=records.emplace(canon(n,e,false),z);assert(add||it->second==z);
 }
 void weights(Ed&e){
  int m=e.size();if(!m)return;accept(e,m);
  if(m+3<=12)for(int i=0;i<m;i++){e[i].w=2;accept(e,m+3);
   if(m+6<=12)for(int j=0;j<i;j++){e[j].w=2;accept(e,m+6);
    if(m+9<=12)for(int k=0;k<j;k++){e[k].w=2;accept(e,m+9);e[k].w=1;}e[j].w=1;
   }e[i].w=1;
  }
 }
 void orient(const Ed&base,int trial,Ed&e){
  if(e.size()>12)return;int s=base.size();
  if(trial==s+n){weights(e);return;}
  if(trial>=s){
   orient(base,trial+1,e);
   if(e.size()<12){e.push_back({trial-s,trial-s,1});orient(base,trial+1,e);e.pop_back();}
  }else{
   if(e.size()+s-trial>12)return;auto[u,v,w]=base[trial];
   e.push_back({u,v,1});orient(base,trial+1,e);e.pop_back();
   e.push_back({v,u,1});orient(base,trial+1,e);
   if(e.size()+s-trial<=12){e.push_back({u,v,1});orient(base,trial+1,e);e.pop_back();}e.pop_back();
  }
 }
};
void census(int n,const string&out){
 set<VI>trees;trees.insert(VI{});
 for(int k=2;k<=n;k++){
  set<VI>next;for(auto&key:trees){auto e=decode(key);for(int v=0;v<k-1;v++){e.push_back({v,k-1,1});next.insert(canon(k,e,true));e.pop_back();}}
  trees=move(next);
 }
 Cmp c;c.n=n;set<VI>S=trees;
 cout<<"n "<<n<<" simple graphs";cout.flush();
 for(int m=n-1;m<=12&&!S.empty();m++){
  cout<<" "<<m<<"/"<<S.size();cout.flush();set<VI>next;
  for(auto&key:S){auto e=decode(key);Ed z;c.orient(e,0,z);if(m>=12)continue;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!binary_search(key.begin(),key.end(),2*(9*i+j))){
    e.push_back({i,j,1});next.insert(canon(n,e,true));e.pop_back();}
  }S=move(next);
 }
 cout<<" useful forms "<<c.records.size()<<"\n";
 ofstream f(out+to_string(n)+".txt");assert(f);
 for(auto&[v,z]:c.records){f<<n<<" "<<z;for(int x:v)f<<" "<<x;f<<"\n";}
 for(int e=1;e<=12;e++)if(c.calls[e])cout<<e<<" "<<c.calls[e]<<" "<<c.fits[e]<<"\n";
}
int main(int argc,char**argv){assert(argc==4);for(int n=atoi(argv[1]);n<=atoi(argv[2]);n++)census(n,argv[3]);return 0;}
