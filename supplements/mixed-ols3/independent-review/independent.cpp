// Independent audit of connected graph census, reported component local losses,
// assembly catalogue and all-label intersection. Does not import the source.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std; using U=uint64_t; using ull=unsigned long long;
struct Edge{int x,y,w;};
using Graph=vector<Edge>;
using K=unsigned __int128;
U ebit(int a,int b){if(a>b)swap(a,b);return 1ULL<<(a*(17-a)/2+b-a-1);}
int factorial(int n){int z=1;for(int j=1;j<=n;j++)z*=j;return z;}
U binom(int n,int k){U z=1;if(k>n||k<0)return 0;for(int i=1;i<=k;i++){z=z*(n-i+1)/i;}return z;}
// Canonical form of an undirected graph by degree-refined permutations;
// additionally counts all degree-respecting permutations giving the min
// mask. This number is the full order of the automorphism group.
pair<U,int> canon(int n,U mask){
 int deg[9]={};for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(mask&ebit(i,j)){++deg[i];++deg[j];}
 int P[9],end[9],s=0;iota(P,P+n,0);sort(P,P+n,[&](int i,int j){return pair(deg[i],i)<pair(deg[j],j);});
 for(int i=0;i<n;i++)if(i==n-1||deg[P[i]]!=deg[P[i+1]])end[s++]=i+1;
 U best=~0ULL;int count=0;
 while(true){
  U M=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(mask&ebit(P[i],P[j]))M|=ebit(i,j);
  if(M<best){best=M;count=1;}else if(M==best)++count;
  int j=0;for(;j<s;j++)if(next_permutation(P+(j?end[j-1]:0),P+end[j]))break;if(j==s)break;
 }
 return {best,count};
}
void connectedCheck(){
 U rec[10][12]{};
 for(int n=1;n<=9;n++)for(int m=0;m<=11;m++){
  rec[n][m]=binom(n*(n-1)/2,m);
  for(int k=1;k<n;k++)for(int j=0;j<=m;j++){
   U sub=binom(n-1,k-1)*rec[k][j]*binom((n-k)*(n-k-1)/2,m-j);
   assert(rec[n][m]>=sub);rec[n][m]-=sub;
  }
 }
 set<U> trees{0};
 for(int n=1;n<=9;n++){
  if(n>1){set<U> G;for(U x:trees)for(int i=0;i<n-1;i++)G.insert(canon(n,x|ebit(i,n-1)).first);trees=move(G);}
  set<U> G=trees;
  for(int m=n-1;m<=min(11,n*(n-1)/2);m++){
   U labeled=0;set<U> H;
   for(U x:G){
    auto [y,aut]=canon(n,x);
    assert(x==y);assert(factorial(n)%aut==0);labeled+=factorial(n)/aut;
    if(m==11)continue;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(x&ebit(i,j)))H.insert(canon(n,x|ebit(i,j)).first);
   }
   assert(labeled==rec[n][m]);
   cout<<"connected "<<n<<" "<<m<<" "<<G.size()<<" "<<labeled<<"\n";
   G=move(H);
  }
 }
}
// Alternative Smith algorithm: choose minimum 2-adic valuation throughout
// active block and factor the pivot *only* (modulus stays 16). Schur
// complement computes using even division followed by odd multiplication.
int gen(int n,const Graph& e,int d,int signs){
 int A[9][9]{}; for(int i=0;i<n;i++)A[i][i]=d;
 for(int i=0;i<(int)e.size();i++)A[e[i].x][e[i].y]=(A[e[i].x][e[i].y]+((signs>>i&1)?-e[i].w:e[i].w))&15;
 int k=0;
 while(k<n){
  int best=16,pi=-1,pj=-1;
  for(int i=k;i<n;i++)for(int j=k;j<n;j++)if(A[i][j]){
    int g=A[i][j]&(-A[i][j]); if(g<best){best=g;pi=i;pj=j;}}
  if(pi<0)break;
  swap(A[pi],A[k]);for(int i=0;i<n;i++)swap(A[i][pj],A[i][k]);
  int u=A[k][k]/best;int v=1;while((u*v&15)!=1)v+=2;
  for(int i=k+1;i<n;i++){
   assert(A[i][k]%best==0);
   int alpha=(A[i][k]/best*v)&15;
   for(int j=k+1;j<n;j++)A[i][j]=(A[i][j]-alpha*A[k][j])&15;
  }
  ++k;
 }
 return k;
}
int loss(int n,const Graph &e,int d){
 // No sign normalization, every sign choice.
 int best=0;
 for(int s=0;s<(1<<(int)e.size());s++){
  best=max(best,n-gen(n,e,d,s));if(best>=3)return 3;
 }
 return best;
}
int cost(const Graph &e){int s=0;for(auto x:e)s+=x.w*x.w;return s;}
Graph decode(istringstream& is){Graph e;for(int z;is>>z;)e.push_back({z/18,z/2%9,z%2+1});return e;}
// Full graph multiset comparison using lexicographic 9x9 weighted row key.
// Color refinement by physical in/out/loop weights only.
vector<int> directedCanon(const Graph& e){
 array<array<int,6>,9> sig{};
 int P[9],end[9],s=0;
 for(auto a:e){sig[a.x][a.w-1]++;sig[a.y][a.w+1]++;if(a.x==a.y)sig[a.x][a.w+3]++;}
 iota(P,P+9,0);sort(P,P+9,[&](int i,int j){return pair(sig[i],i)<pair(sig[j],j);});
 for(int i=0;i<9;i++)if(i==8||sig[P[i]]!=sig[P[i+1]])end[s++]=i+1;
 vector<int> best,tmp(e.size());
 while(true){
  int inv[9];for(int i=0;i<9;i++)inv[P[i]]=i;
  for(int i=0;i<(int)e.size();i++)tmp[i]=18*inv[e[i].x]+2*inv[e[i].y]+e[i].w-1;
  sort(tmp.begin(),tmp.end());if(best.empty()||tmp<best)best=tmp;
  int j=0;for(;j<s;j++)if(next_permutation(P+(j?end[j-1]:0),P+end[j]))break;if(j==s)break;
 }
 return best;
}
struct Block { int n;Graph e;int L[2];int E; };
void componentsCheck(const string& root){
 int checked=0;
 vector<Block> good;
 for(int n=1;n<=9;n++){
  ifstream f(root+"/comp"+to_string(n)+".txt");assert(f);
  int tests=0;
  for(string line;getline(f,line);){istringstream is(line);int k,l2,l6;is>>k>>l2>>l6;auto e=decode(is);assert(k==n);
   int E=cost(e);assert(E<=11);int need=max(0,3-(11-E)/2);
   int losses[2]{loss(n,e,2),loss(n,e,6)};
   for(int j=0;j<2;j++)if(losses[j]<need)losses[j]=-1;
   assert(losses[0]==l2&&losses[1]==l6);
   if(l2>0||l6>0){good.push_back({n,e,{max(l2,0),max(l6,0)},E});}
   tests++;
  }
  checked+=tests;cout<<"component full signing "<<n<<" "<<tests<<"\n";
 }
 // Zero-loss components can add entries yet leave total loss unchanged.
 // Separately check no loss-three combination has enough unused budget and
 // vertices to include a zero-loss component, instead of assuming this.
 vector<array<int,3>> answers[2];
 map<pair<int,int>,set<vector<int>>> expected,found;
 ifstream src(root+"/forms.txt");assert(src);
 for(string line;getline(src,line);){istringstream is(line);string keyword;int d,E;is>>keyword>>d>>E;assert(keyword=="FORM");
   auto e=decode(is);assert(cost(e)==E);assert((expected[{d,E}].insert(directedCanon(e)).second));}
 Graph assembled;
 function<void(int,int,int,int,int,int)> dfs=[&](int d,int start,int n,int E,int k,int depth){
    if(k>=3){
       assert(n==9||E==11);
       answers[d].push_back({n,E,depth});
       assert((found[{d?6:2,E}].insert(directedCanon(assembled)).second));
       return;
    }
    for(int i=start;i<(int)good.size();i++){
      const auto &b=good[i];int l=b.L[d];if(!l||b.n+n>9||b.E+E>11||k+l+(11-E-b.E)/2<3)continue;
      int previous=assembled.size();
      for(auto a:b.e)assembled.push_back({n+a.x,n+a.y,a.w});
      dfs(d,i,b.n+n,b.E+E,k+l,depth+1);
      assembled.resize(previous);
    }
 };
 for(int d=0;d<2;d++){
  dfs(d,0,0,0,0,0);map<pair<int,int>,int> count;
  for(auto a:answers[d]){assert(a[0]==9 || a[1]==11);count[{a[0],a[1]}]++;}
  cout<<"loss3 components saturating either labels or budget d="<<(d?6:2)<<": ";
  for(auto [k,v]:count)cout<<"("<<k.first<<","<<k.second<<","<<v<<") ";cout<<"\n";
 }
 assert(found==expected);cout<<"All 14 exact unsigned forms match the independent assembled set.\n";
 cout<<"verified all signs independently on "<<checked<<" listed components\n";
}
int main(int argc,char**argv){
 if(argc<2)return 2;
 if(string(argv[1])=="graphs")connectedCheck();
 else if(string(argv[1])=="components"&&argc==3)componentsCheck(argv[2]);
 else return 2;
 return 0;
}
