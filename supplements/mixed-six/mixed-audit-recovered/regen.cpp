// Independently regenerate all positive-gain components using a different
// connected-graph recurrence, BFS sign tree, least-valuation elimination,
// and stronger remaining-label bound. Compare sets to primary census.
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
#include <vector>
using namespace std;using U=uint64_t;using VI=vector<int>;
struct Edge{int a,b,w;};using Ed=vector<Edge>;
int id(int a,int b){if(a>b)swap(a,b);return a*(17-a)/2+(b-a-1);}
vector<pair<int,int>> edges(U x,int n){vector<pair<int,int>>v;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(x>>id(a,b)&1)v.emplace_back(a,b);return v;}
U undcanon(U x,int n){
 auto e=edges(x,n);int deg[9]{},p[9],end[9],g=0;
 for(auto [a,b]:e){deg[a]++;deg[b]++;}
 iota(p,p+n,0);sort(p,p+n,[&](int a,int b){return make_pair(deg[a],a)<make_pair(deg[b],b);});
 for(int i=0;i<n;i++)if(i==n-1||deg[p[i]]!=deg[p[i+1]])end[g++]=i+1;
 U out=~U(0);
 while(true){int ren[9];for(int i=0;i<n;i++)ren[p[i]]=i;U y=0;for(auto [a,b]:e)y|=U(1)<<id(ren[a],ren[b]);out=min(out,y);
  int k=0;for(;k<g;k++)if(next_permutation(p+(k?end[k-1]:0),p+end[k]))break;if(k==g)break;
 }return out;
}
VI dircanon(const Ed&e,int n){
 array<array<int,6>,9> key{};
 for(auto z:e){int t=z.w-1;key[z.a][t]++;key[z.b][2+t]++;if(z.a==z.b)key[z.a][4+t]++;}
 int p[9],end[9],g=0;iota(p,p+n,0);
 sort(p,p+n,[&](int a,int b){return make_pair(key[a],a)<make_pair(key[b],b);});
 for(int i=0;i<n;i++)if(i==n-1||key[p[i]]!=key[p[i+1]])end[g++]=i+1;
 VI ans,v(e.size());
 while(true){int ren[9];for(int i=0;i<n;i++)ren[p[i]]=i;for(int i=0;i<(int)e.size();i++)v[i]=18*ren[e[i].a]+2*ren[e[i].b]+e[i].w-1;
  sort(v.begin(),v.end());if(ans.empty()||v<ans)ans=v;
  int k=0;for(;k<g;k++)if(next_permutation(p+(k?end[k-1]:0),p+end[k]))break;if(k==g)break;
 }return ans;
}
int rank2(int cols[9],int mask,int n){
 int piv[9]{},r=0;
 for(int j=0;j<n;j++)if(mask>>j&1){int x=cols[j]&mask;while(x){int k=__builtin_ctz((unsigned)x);if(!piv[k]){piv[k]=x;r++;break;}x^=piv[k];}}
 return r;
}
bool fit(const Ed&e,int n,int k){
 if(k>n)return false;
 int row=0,col=0,t=0,v[9]{};
 for(auto z:e){row|=1<<z.a;col|=1<<z.b;t+=z.w;if(z.w==1)v[z.b]|=1<<z.a;}
 int o=row&col,h=__builtin_popcount((unsigned)o);
 return t>=2*k&&h>=k&&h<=t-k&&rank2(v,o,n)<=h-k&&rank2(v,(1<<n)-1,n)<=n-k;
}
int count(const Ed&e,int n,int limit,int sig,const VI&free){
 unsigned A[9][9]{};for(int i=0;i<n;i++)A[i][i]=6;
 for(auto z:e)A[z.a][z.b]=(A[z.a][z.b]+z.w)&15;
 for(int i=0;i<(int)free.size();i++)if(sig>>i&1){auto z=e[free[i]];A[z.a][z.b]=(A[z.a][z.b]-2*z.w)&15;}
 int k=0;
 for(int h=0;h<n;h++){
  int v=5,r=-1,c=-1;for(int i=h;i<n;i++)for(int j=h;j<n;j++)if(A[i][j]){
   int a=__builtin_ctz(A[i][j]);if(a<v){v=a;r=i;c=j;}
  }if(r<0)break;if(++k>limit)return k;
  for(int j=h;j<n;j++)swap(A[h][j],A[r][j]);for(int i=h;i<n;i++)swap(A[i][h],A[i][c]);
  unsigned q=16>>v,p=A[h][h]>>v,ip=1;while(p*ip%q!=1)ip+=2;
  for(int i=h+1;i<n;i++){unsigned u=(A[i][h]>>v)*ip%q;for(int j=h;j<n;j++)A[i][j]=(A[i][j]-u*A[h][j])&15;}
 }return k;
}
int gain(const Ed&e,int n,int need){
 // BFS chooses a distinct spanning-forest edge for each newly discovered
 // label; these signs may be made positive by diagonal conjugation.
 bool seen[9]{},fixed[12]{};int queue[9],head=0,tail=0;
 for(int root=0;root<n;root++)if(!seen[root]){
  seen[root]=true;queue[tail++]=root;
  while(head<tail){int a=queue[head++];
   for(int j=0;j<(int)e.size();j++){int b=-1;if(e[j].a==a)b=e[j].b;else if(e[j].b==a)b=e[j].a;
    if(b>=0&&!seen[b]){seen[b]=true;fixed[j]=true;queue[tail++]=b;}}
  }
 }
 VI f;for(int i=0;i<(int)e.size();i++)if(!fixed[i])f.push_back(i);
 int best=0;
 for(int b=0;b<1<<(int)f.size();b++){best=max(best,min(3,n-count(e,n,n-max(need,best+1),b,f)));if(best==3)break;}
 return best;
}
struct Worker{
 int n;map<VI,int>rec;long long raw=0,fits=0,good=0;
 void accept(const Ed&e,int E){
  raw++;int need=max({1,3-(12-E)/2,3-(9-n)});if(!fit(e,n,need))return;fits++;
  int g=gain(e,n,need);if(g<need)return;good++;
  auto [i,new_]=rec.emplace(dircanon(e,n),g);assert(new_||i->second==g);
 }
 void choose(Ed&e,int i,int E){
  if(i==(int)e.size()){if(!e.empty())accept(e,E);return;}
  choose(e,i+1,E);
  if(E+3<=12){e[i].w=2;choose(e,i+1,E+3);e[i].w=1;}
 }
 void loops(Ed&e,int a){
  if(a==n){choose(e,0,e.size());return;}loops(e,a+1);
  if(e.size()<12){e.push_back({a,a,1});loops(e,a+1);e.pop_back();}
 }
 void direction(const vector<pair<int,int>>&p,int j,Ed&e){
  if(e.size()+p.size()-j>12)return;
  if(j==(int)p.size()){loops(e,0);return;}
  auto[a,b]=p[j];
  e.push_back({a,b,1});direction(p,j+1,e);e.pop_back();
  e.push_back({b,a,1});direction(p,j+1,e);
  e.push_back({a,b,1});direction(p,j+1,e);e.pop_back();e.pop_back();
 }
};
int main(int argc,char**argv){
 assert(argc==4);string source=argv[1];int lo=atoi(argv[2]),hi=atoi(argv[3]);set<U>G{0};
 for(int n=1;n<=hi;n++){
  if(n>1){set<U>next;
   for(U g:G)for(int b=1;b<1<<(n-1);b++){
    if(__builtin_popcountll(g)+__builtin_popcount((unsigned)b)>12)continue;
    U h=g;for(int j=0;j<n-1;j++)if(b>>j&1)h|=U(1)<<id(j,n-1);next.insert(undcanon(h,n));
   }G=move(next);
  }
  if(n<lo)continue;
  Worker w;w.n=n;map<int,int>counts;
  for(U g:G){counts[__builtin_popcountll(g)]++;Ed e;w.direction(edges(g,n),0,e);}
  ifstream f(source+to_string(n)+".txt");assert(f);string s;map<VI,int>expected;
  while(getline(f,s)){
   istringstream in(s);int a,g,x,cost=0;in>>a>>g;assert(a==n);VI v;
   while(in>>x){v.push_back(x);int t=x%2+1;cost+=t*t;}
   if(g>=max({1,3-(12-cost)/2,3-(9-n)}))expected.emplace(v,g);
  }
  assert(w.rec==expected);
  cout<<"n "<<n<<" graph counts";for(auto [m,k]:counts)cout<<" "<<m<<"/"<<k;
  cout<<" raw "<<w.raw<<" contact "<<w.fits<<" feasible "<<w.good<<" distinct positive forms "<<w.rec.size()<<" SET EQUALITY PASS"<<endl;
 }
 return 0;
}
