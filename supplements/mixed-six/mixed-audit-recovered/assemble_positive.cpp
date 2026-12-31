// Independent positive-component assembly; explicit handling of all
// possible zero-gain components via the leftover budget/label check.
#define main regen_main
#include "regen.cpp"
#undef main
struct Block{int n,E,g;Ed e;};
vector<Block> B;map<int,set<VI>> F;map<pair<int,int>,long long>combos;
void go(int j,int n,int E,int g,Ed&e){
 if(g>=3){
  combos[{n,E}]++;F[E].insert(dircanon(e,n));
  // Any additional disjoint, zero-gain part requires both spare energy
  // and spare vertices. The only such positive combination has exactly
  // one of each; then a unit loop is the sole possible extra component.
  if(n<9&&E<12){
   assert(n==8&&E==11);e.push_back({8,8,1});F[12].insert(dircanon(e,9));e.pop_back();
  }
 }
 for(int i=j;i<(int)B.size();i++){
  auto&b=B[i];if(E+b.E>12)break;
  if(n+b.n>9||g+b.g+(12-E-b.E)/2<3)continue;
  size_t old=e.size();for(auto a:b.e)e.push_back({a.a+n,a.b+n,a.w});
  go(i,n+b.n,E+b.E,g+b.g,e);e.resize(old);
 }
}
int main(int argc,char**argv){
 assert(argc==3);for(int n=1;n<=9;n++){
  ifstream f(string(argv[1])+to_string(n)+".txt");assert(f);string l;
  while(getline(f,l)){istringstream is(l);Block b;is>>b.n>>b.g;assert(b.n==n);int z;b.E=0;
   while(is>>z){int w=z%2+1;b.E+=w*w;b.e.push_back({z/18,z/2%9,w});}
   if(b.g>=max({1,3-(12-b.E)/2,3-(9-n)}))B.push_back(b);
  }
 }
 stable_sort(B.begin(),B.end(),[](auto&a,auto&b){return a.E<b.E;});Ed e;go(0,0,0,0,e);
 ifstream f(argv[2]);assert(f);string l;map<int,set<VI>>expected;
 while(getline(f,l)){istringstream is(l);string k;int E,z;is>>k;if(k!="FORM")continue;is>>E;VI v;while(is>>z)v.push_back(z);expected[E].insert(v);}
 assert(F==expected&&F[11].size()==1&&F[12].size()==18);
 cout<<"positive combinations";for(auto&[k,v]:combos)cout<<" ("<<k.first<<","<<k.second<<","<<v<<")";
 cout<<"\nPASS: all 19 assembled unsigned forms equal the primary set."<<endl;
 return 0;
}
