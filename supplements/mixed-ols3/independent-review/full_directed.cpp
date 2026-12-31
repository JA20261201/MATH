// independent directed-support completeness audit of every potentially
// positive-loss component. Includes independent.cpp rather than source.
#define main auxiliary_main
#include "independent.cpp"
#undef main
using VI=vector<int>;
struct Shape{
 int n;
 map<VI,array<int,2>> source;
 long long examined=0,contact=0,feasible=0;set<VI> found;
 VI key(const Graph& e) const {
  int P[9],end[9],s=0;
  // Partition by all in/out/loop counts per magnitude; compare over all
  // permutations tied by this invariant.
  array<array<int,6>,9> sig{};
  for(auto a:e){sig[a.x][a.w-1]++;sig[a.y][a.w+1]++;if(a.x==a.y)sig[a.x][a.w+3]++;}
  iota(P,P+n,0);sort(P,P+n,[&](int i,int j){return pair(sig[i],i)<pair(sig[j],j);});
  for(int i=0;i<n;i++)if(i==n-1||sig[P[i]]!=sig[P[i+1]])end[s++]=i+1;
  VI best,tmp(e.size());
  while(true){
   int inv[9];for(int i=0;i<n;i++)inv[P[i]]=i;
   for(int i=0;i<(int)e.size();i++)tmp[i]=18*inv[e[i].x]+2*inv[e[i].y]+e[i].w-1;
   sort(tmp.begin(),tmp.end());
   if(best.empty()||tmp<best)best=tmp;
   int j=0;for(;j<s;j++)if(next_permutation(P+(j?end[j-1]:0),P+end[j]))break;if(j==s)break;
  }
  return best;
 }
 // Alternative F2 column-pivot elimination on the explicitly selected
 // masked submatrix, independent of the original XOR-basis implementation.
 int rk(const array<unsigned,9>& row,unsigned mask) const {
  auto a=row;int r=0,u=0;for(int i=0;i<n;i++)if(mask>>i&1)a[u++]=row[i]&mask;
  for(int c=0;c<n;c++){
   int j=r;while(j<u&&!(a[j]>>c&1))j++;
   if(j==u)continue;swap(a[j],a[r]);for(int j=r+1;j<u;j++)if(a[j]>>c&1)a[j]^=a[r];
   ++r;if(r==u)break;
  }
  return r;
 }
 void accept(Graph& e,int E){
  int need=max({1,3-(11-E)/2,3-(9-n)});
  ++examined;
  unsigned in=0,out=0;array<unsigned,9> row{};
  for(auto a:e){out|=1u<<a.x;in|=1u<<a.y;if(a.w==1)row[a.x]|=1u<<a.y;}
  unsigned O=in&out;int h=__builtin_popcount(O);
  if(h<need||rk(row,O)>h-need||rk(row,(1<<n)-1)>n-need)return;
  // Use the closed walk on vertices in a breadth-first spanning tree to
  // choose tree contacts whose signs can be normalized. Every extra edge
  // and each loop remains independently signed.
  ++contact;
  VI free;
  bool seen[9]{true};vector<int> path{0};set<int> tree;
  for(int k=0;k<(int)path.size();k++){
   int u=path[k];for(int j=0;j<(int)e.size();j++){
    int x=e[j].x,y=e[j].y;if(y==u)swap(x,y);
    if(x==u&&!seen[y]){seen[y]=true;path.push_back(y);tree.insert(j);}
   }
  }
  assert((int)path.size()==n);
  for(int j=0;j<(int)e.size();j++)if(!tree.count(j))free.push_back(j);
  array<int,2> l{-1,-1};
  for(int s=0;s<(1<<(int)free.size());s++){
   int mask=0;for(int i=0;i<(int)free.size();i++)if(s>>i&1)mask|=1<<free[i];
   for(int d=0;d<2;d++)if(l[d]<3){int z=min(3,n-gen(n,e,d?6:2,mask));if(z>=need)l[d]=max(l[d],z);}
   if(l[0]==3&&l[1]==3)break;
  }
  if(l[0]<0&&l[1]<0)return;
  ++feasible;auto k=key(e);auto it=source.find(k);assert(it!=source.end());
  for(int i=0;i<2;i++)assert(l[i]==(it->second[i]>=need?it->second[i]:-1));
  found.insert(k);
 }
 void assignMagnitudes(Graph& e,int head,int E,int nd){
  if(head==(int)e.size()){if(E)accept(e,E);return;}
  // Lower bound: every remaining contact costs at least one.
  if(E+(int)e.size()-head>11)return;
  e[head].w=1;assignMagnitudes(e,head+1,E+1,nd);
  if(nd<2&&E+3+(int)e.size()-head<=11){e[head].w=2;assignMagnitudes(e,head+1,E+4,nd+1);e[head].w=1;}
 }
 void loops(Graph& e,int head){
  if(e.size()>11)return;
  if(head==n){if(!e.empty())assignMagnitudes(e,0,0,0);return;}
  loops(e,head+1);e.push_back({head,head,1});loops(e,head+1);e.pop_back();
 }
 void directs(const vector<pair<int,int>>& G,int head,Graph& e){
  if(e.size()+G.size()-head>11)return;
  if(head==(int)G.size()){loops(e,0);return;}
  auto [a,b]=G[head];e.push_back({a,b,1});directs(G,head+1,e);
  e.push_back({b,a,1});directs(G,head+1,e);
  // second only, preserving no duplicate entry
  e.pop_back();e.back()={b,a,1};directs(G,head+1,e);e.pop_back();
 }
 void read(const string& root){
  ifstream f(root+"/comp"+to_string(n)+".txt");assert(f);
  for(string line;getline(f,line);){istringstream is(line);int k,l2,l6;is>>k>>l2>>l6;auto e=decode(is);assert(k==n);auto K=key(e);assert(source.emplace(K,array<int,2>{l2,l6}).second);}
 }
 void finish(){
  int expected=0;
  for(auto& [k,L]:source){int E=0;for(int x:k)E+=(1+x%2)*(1+x%2);int need=max({1,3-(11-E)/2,3-(9-n)});if(max(L[0],L[1])>=need){++expected;assert(found.count(k));}}
  assert((int)found.size()==expected);
  cout<<"positive local gain exhaustive "<<n<<" raw "<<examined<<" contact "<<contact<<" feasible "<<feasible<<" distinct "<<found.size()<<endl;
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int low=atoi(argv[1]),high=atoi(argv[2]);string root=argv[3];
 set<U> trees{0};
 for(int n=1;n<=high;n++){
  if(n>1){set<U> G;for(U x:trees)for(int i=0;i<n-1;i++)G.insert(canon(n,x|ebit(i,n-1)).first);trees=move(G);}
  if(n<low)continue;
  Shape a;a.n=n;a.read(root);set<U> G=trees;
  for(int m=n-1;m<=min(11,n*(n-1)/2);m++){
   set<U> H;
   for(U x:G){
    vector<pair<int,int>> g;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(x&ebit(i,j))g.push_back({i,j});
    Graph e;a.directs(g,0,e);
    if(m==11)continue;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(x&ebit(i,j)))H.insert(canon(n,x|ebit(i,j)).first);
   }
   G=move(H);
  }
  a.finish();
 }
}
