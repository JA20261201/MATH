// Reconstruct all disjoint connected-component multisets, restore all
// simultaneous label permutations, and all signs on full three-cut survivors.
#define main source_main
#include "exhaust.cpp"
#undef main
#include <sstream>
using Key=__uint128_t;
struct Block{int n,c,z;Ed e;};
vector<Block> blocks;map<int,set<VI>> forms;
void assemble(int start,int n,int E,int gain,Ed&e){
 if(gain>=3)forms[E].insert(canon(n,e,false));
 for(int j=start;j<(int)blocks.size();j++){
  auto&b=blocks[j];if(E+b.c>12)break;
  if(n+b.n>9||gain+b.z+(12-E-b.c)/2<3)continue;
  size_t old=e.size();for(auto x:b.e)e.push_back({x.u+n,x.v+n,x.w});
  assemble(j,n+b.n,E+b.c,gain+b.z,e);e.resize(old);
 }
}
int cut[3][81],word[9][4],inv[81];
void geometry(){
 for(int h=0;h<9;h++){int i=h/3,j=h%3;word[h][0]=i;word[h][1]=j;word[h][2]=(i+j)%3;word[h][3]=(2*i+j)%3;}
 for(int c=0;c<81;c++){
  int w[4]={c/27,c/9%3,c/3%3,c%3};
  for(int k=1;k<4;k++){
   int i=-1,j=-1;for(int t=0;t<9;t++){
    if(word[t][0]==w[0]&&word[t][k]==w[k]){assert(i==-1);i=t;}
    bool eq=true;for(int a=1;a<4;a++)if(a!=k&&word[t][a]!=w[a])eq=false;if(eq){assert(j==-1);j=t;}
   }assert(i>=0&&j>=0);cut[k-1][c]=9*i+j;
  }
 }
 for(int c=0;c<81;c++)inv[cut[0][c]]=c;
}
// Separate least-valuation pivot count, independent of source's repeated
// divide-all algorithm. Each pivot's minimum valuation divides all entries
// in the active block; clearing its column leaves a smaller Smith problem.
int smith(int M[9][9]){
 int count=0;
 for(int h=0;h<9;h++){
  int v=5,r=-1,c=-1;
  for(int i=h;i<9;i++)for(int j=h;j<9;j++)if(M[i][j]){
   int z=__builtin_ctz((unsigned)M[i][j]);if(z<v){v=z;r=i;c=j;}
  }
  if(r<0)break;count++;
  for(int j=0;j<9;j++)swap(M[r][j],M[h][j]);for(int i=0;i<9;i++)swap(M[i][c],M[i][h]);
  int p=M[h][h]>>v,q=16>>v,ip=1;while((p*ip)%q!=1)ip+=2;
  for(int i=h+1;i<9;i++){int z=((M[i][h]>>v)*ip)%q;for(int j=h;j<9;j++)M[i][j]=(M[i][j]-z*M[h][j])&15;assert(!M[i][h]);}
 }
 return count;
}
bool good(const VI&b,int signs){
 for(int k=0;k<3;k++){
  int M[9][9]{};for(int i=0;i<9;i++)M[i][i]=6;
  for(int j=0;j<(int)b.size();j++){int c=cut[k][inv[b[j]/2]],z=b[j]%2+1;if(signs>>j&1)z=-z;M[c/9][c%9]=(M[c/9][c%9]+z)&15;}
  if(smith(M)>6)return false;
 }
 return true;
}
int index(const array<int,4>&x){int z=0;for(int a:x)z=3*z+a;return z;}
int main(int argc,char**argv){
 assert(argc==2);
 for(int n=1;n<=9;n++){
  ifstream f(string(argv[1])+to_string(n)+".txt");assert(f);string l;
  while(getline(f,l)){istringstream is(l);Block b;int z;is>>b.n>>b.z;b.c=0;VI v;
   while(is>>z)v.push_back(z);b.e=decode(v);for(auto x:b.e)b.c+=x.w*x.w;assert(b.n==n);blocks.push_back(b);}
 }
 stable_sort(blocks.begin(),blocks.end(),[](auto&a,auto&b){return a.c<b.c;});
 Ed e;assemble(0,0,0,0,e);assert(forms.size()==2&&forms[11].size()==1&&forms[12].size()==18);
 geometry();
 set<VI> expected;
 set<vector<pair<int,int>>> signed_expected;
 for(int slot=0;slot<4;slot++)for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
  VI S;vector<pair<int,int>>plus,minus;
  for(int i=0;i<9;i++)if(word[i][slot]==a||word[i][slot]==b){
   array<int,4>x;copy(word[i],word[i]+4,x.begin());int c1=index(x);x[slot]=a+b-x[slot];int c2=index(x);
   S.insert(S.end(),{c1,c2});plus.push_back({c1,1});plus.push_back({c2,1});minus.push_back({c1,1});minus.push_back({c2,-1});
  }
  sort(S.begin(),S.end());sort(plus.begin(),plus.end());sort(minus.begin(),minus.end());
  expected.insert(S);signed_expected.insert(plus);signed_expected.insert(minus);
 }
 assert(expected.size()==12&&signed_expected.size()==24);
 for(auto&[E,A]:forms){
  for(auto&v:A){cout<<"FORM "<<E;for(int x:v)cout<<" "<<x;cout<<"\n";}
  vector<Key>K;int label[9];iota(label,label+9,0);
  do{for(auto&s:A){int p[12],n=s.size();assert(n<=12);
   for(int i=0;i<n;i++)p[i]=2*(9*label[s[i]/18]+label[s[i]/2%9])+s[i]%2;
   sort(p,p+n);Key z=0;for(int i=0;i<n;i++)z=256*z+1+p[i];K.push_back(z);
  }}while(next_permutation(label,label+9));
  sort(K.begin(),K.end());K.erase(unique(K.begin(),K.end()),K.end());
  long hits[2]{},both=0,trials=0;set<VI>supports;set<vector<pair<int,int>>>signed_pass;
  for(Key key:K){
   VI b;for(Key v=key;v;v>>=8)b.push_back(int(v&255)-1);bool ok=true;
   for(int k=1;k<3;k++){int s[12];for(int i=0;i<(int)b.size();i++)s[i]=2*cut[k][inv[b[i]/2]]+(b[i]%2);
    sort(s,s+b.size());Key v=0;for(int i=0;i<(int)b.size();i++)v=256*v+s[i]+1;
    bool yes=binary_search(K.begin(),K.end(),v);ok=ok&&yes;hits[k-1]+=yes;
   }
   if(!ok)continue;both++;
   VI S;for(int x:b){assert(x%2==0);S.push_back(inv[x/2]);}sort(S.begin(),S.end());supports.insert(S);
   for(int sign=0;sign<1<<(int)b.size();sign++){
    trials++;if(!good(b,sign))continue;
    vector<pair<int,int>>L;for(int i=0;i<(int)b.size();i++)L.push_back({inv[b[i]/2],(sign>>i&1)?-1:1});sort(L.begin(),L.end());signed_pass.insert(L);
   }
  }
  cout<<"E="<<E<<" forms "<<A.size()<<" labels "<<K.size()<<" cut2 "<<hits[0]<<" cut3 "<<hits[1]<<" BOTH "<<both<<" sign trials "<<trials<<" signed survivors "<<signed_pass.size()<<"\n";
  if(E==11){assert(K.size()==45360&&both==0&&signed_pass.empty());}
  else{assert(E==12&&K.size()==1452780&&both==12&&hits[0]==12&&hits[1]==12&&trials==49152&&supports==expected&&signed_pass==signed_expected);}
 }
 cout<<"PASS: exactly the 24 signed transposition residuals."<<endl;
}
