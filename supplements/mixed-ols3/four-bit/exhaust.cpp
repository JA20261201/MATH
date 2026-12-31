// OLS3 checkpoint: standalone graph census for the d = +/-2, +/-6 (mod 16) classes.
// No external libraries. Bit indices in a cut are 9*r+c. Build with C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using ull=uint64_t;using vi=vector<int>;using Pair=pair<int,int>;
struct E {int u,v,w;};
using Ed=vector<E>;
// Canonical form under simultaneous vertex permutations. Initial vertex key
// is its exact incidence histogram (including loops). Permute every tied class.
vi canon(int n, const Ed &e, bool und){
 int label[9],end[9],ng=0;
 array<array<int,6>,9> degree{};
 for(auto x:e){
    int a=x.w-1;
    degree[x.u][a]++;degree[x.v][und?a:(a+2)]++;
    if(x.u==x.v)degree[x.u][4+a]++;
 }
 iota(label,label+n,0);
 sort(label,label+n,[&](int i,int j){return make_pair(degree[i],i)<make_pair(degree[j],j);});
 for(int i=0;i<n;i++)if(i+1==n||degree[label[i]]!=degree[label[i+1]])end[ng++]=i+1;
 vi least,tmp(e.size());
 while(true){
   int ren[9];for(int i=0;i<n;i++)ren[label[i]]=i;
   for(int h=0;h<(int)e.size();h++){
     int a=ren[e[h].u],b=ren[e[h].v];
     if(und&&a>b)swap(a,b);
     tmp[h]=2*(9*a+b)+e[h].w-1;
   }
   sort(tmp.begin(),tmp.end());if(least.empty()||tmp<least)least=tmp;
   int k=0;for(;k<ng;k++)if(next_permutation(label+(k?end[k-1]:0),label+end[k]))break;
   if(k==ng)break;
 }
 return least;
}
Ed decode(const vi&K){Ed e;for(int h:K)e.push_back({h/18,h/2%9,h%2+1});return e;}
int gf(const int rr[],int mask,int n){
 int basis[9]={},r=0;
 for(int i=0;i<n;i++)if(mask>>i&1){
   int z=rr[i]&mask;
   while(z){int k=31-__builtin_clz(z);
     if(!basis[k]){basis[k]=z;r++;break;}z^=basis[k];}
 }
 return r;
}
// Necessary bounds h>=k, rank_F2 G[O,O]<=h-k, rank_F2 G<=n-k.
// These also apply to each component via integer Smith lifting.
bool fit(int n,const Ed&e,int need){
 if(need<=0)return true;if(need>n)return false;
 int a=0,b=0,rr[9]={};for(auto x:e){a|=1<<x.u;b|=1<<x.v;if(x.w&1) rr[x.u]|=1<<x.v;}
 int o=a&b;
 return __builtin_popcount(o)>=need&&gf(rr,o,n)<=__builtin_popcount(o)-need&&gf(rr,(1<<n)-1,n)<=n-need;
}
int generators(int n,const Ed&e,int d,int limit) {
 unsigned char a[9][9]={};
 for(int i=0;i<n;i++)a[i][i]=d;
 for(auto x:e)a[x.u][x.v]=(a[x.u][x.v]+x.w)&15;
 int k=0,q=16;
 while(k<n&&q>1){
    int i,j=-1;
    for(i=k;i<n&&j<0;i++)for(int u=k;u<n;u++)if(a[i][u]&1){j=u;break;}
    if(j<0){q>>=1;for(int r=k;r<n;r++)for(int c=k;c<n;c++)a[r][c]>>=1;continue;}i--;
    if(++k>limit)return k;int h=k-1;
    if(i!=h)for(int u=h;u<n;u++)swap(a[h][u],a[i][u]);
    if(j!=h)for(int u=h;u<n;u++)swap(a[u][h],a[u][j]);
    // a^{-1}=a^7 mod 16 for odd a; alternatively a^{-1}=a for mod 8.
    int inv=a[h][h];if((inv*inv&15)!=1)inv=(inv+8)&15;assert((inv*a[h][h]&(q-1))==1);
    for(int u=k;u<n;u++){
      int m=(a[u][h]*inv)&(q-1);
      if(!m)continue;
      for(int v=k;v<n;v++)a[u][v]=(a[u][v]-m*a[h][v])&(q-1);
    }
 }
 return k;
}
int findroot(int*p,int i){while(p[i]!=i)i=p[i];return i;}
// Returns (capped maximal local loss, capped maximal local loss) for d=2,6.
array<int,2> losses(int n,Ed&e,int need){
 array<int,2> h{-1,-1};
 if(!fit(n,e,need))return h;
 int par[9];iota(par,par+n,0);vi ch;
 for(int i=0;i<(int)e.size();i++){auto x=e[i];int v=findroot(par,x.u),w=findroot(par,x.v);
   if(v!=w)par[v]=w;else ch.push_back(i);}
 int signs=1<<(int)ch.size();
 for(int k=0;k<signs;k++){
   if(k){int s=ch[__builtin_ctz((unsigned)k)];e[s].w=-e[s].w;}
   for(int l=0;l<2;l++)if(h[l]<3){int r=generators(n,e,l?6:2,n-max(need,h[l]+1));
     h[l]=max(h[l],min(3,n-r));}
   if(h[0]>=3&&h[1]>=3)break;
 }
 for(auto &x:e)x.w=abs(x.w);
 if(h[0]<need)h[0]=-1;if(h[1]<need)h[1]=-1;
 return h;
}
struct Cmp {
 int n; map<vi,array<int,2>> records;
 long long calls[12]{},fits[12]{};
 void accept(Ed&e,int E){
  calls[E]++;int need=max(0,3-(11-E)/2);
  if(!fit(n,e,need))return; fits[E]++;
  auto a=losses(n,e,need);if(a[0]<0&&a[1]<0)return;
  auto [it,added]=records.emplace(canon(n,e,false),a);assert(added||it->second==a);
 }
 void weights(Ed&e){
  int m=e.size();if(!m)return;
  accept(e,m);
  if(m+3<=11)for(int i=0;i<m;i++){
    e[i].w=2;accept(e,m+3);
    if(m+6<=11)for(int j=0;j<i;j++){
      e[j].w=2;accept(e,m+6);e[j].w=1;
    }e[i].w=1;
  }
 }
 // One/both orientations per simple undirected edge; 0/1 loop per vertex.
 void gen(const Ed&base,int trial,Ed&e){
  if(e.size()>11)return;
  int s=base.size();
  if(trial==s+n){weights(e);return;}
  if(trial>=s){
    gen(base,trial+1,e);
    if(e.size()<11){e.push_back({trial-s,trial-s,1});gen(base,trial+1,e);e.pop_back();}
  }else{
    if(e.size()+s-trial>11)return;
    auto [u,v,w]=base[trial];
    e.push_back({u,v,1});gen(base,trial+1,e);e.pop_back();
    e.push_back({v,u,1});gen(base,trial+1,e);
    if(e.size()+s-trial<=11){e.push_back({u,v,1});gen(base,trial+1,e);e.pop_back();}
    e.pop_back();
  }
 }
};
void census(int n,const string&out){
 // Generate connected simple graphs by leaf extension of a tree and addition of arbitrary missing edges.
 set<vi> trees;trees.insert(vi{});
 for(int k=2;k<=n;k++){set<vi> next;for(auto &K:trees){auto e=decode(K);
   for(int v=0;v<k-1;v++){e.push_back({v,k-1,1});next.insert(canon(k,e,true));e.pop_back();}}
  trees=move(next);}
 Cmp gen;gen.n=n;set<vi>S=trees;
 cout<<"n "<<n<<" simple connected m/count:";cout.flush();
 for(int m=n-1;m<=11&&!S.empty();m++){
  cout<<' '<<m<<'/'<<S.size();cout.flush();
  set<vi> next;for(auto &K:S){
    auto base=decode(K);Ed e;gen.gen(base,0,e);
    if(m>=11)continue;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
      if(binary_search(K.begin(),K.end(),2*(9*a+b)))continue;
      base.push_back({a,b,1});next.insert(canon(n,base,true));base.pop_back();
    }
  } S=move(next);
 }
 cout<<" useful forms "<<gen.records.size()<<"\n";
 ofstream f(out+to_string(n)+".txt");assert(f);for(auto &[K,a]:gen.records){
   f<<n<<' '<<a[0]<<' '<<a[1];for(int v:K)f<<' '<<v;f<<'\n';}
 for(int h=1;h<=11;h++)if(gen.calls[h])cout<<h<<' '<<gen.calls[h]<<' '<<gen.fits[h]<<'\n';
}
int main(int argc,char**argv){if(argc!=4)return 2;for(int n=atoi(argv[1]);n<=atoi(argv[2]);n++)census(n,argv[3]);return 0;}
