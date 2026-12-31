// Verify every emitted component's maximal capped loss by all signs,
// using independently coded least-valuation Smith elimination.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Cell{int r,c,w;};
int count(int n,const vector<Cell>&e,int bits,int limit){
 unsigned M[9][9]{};for(int i=0;i<n;i++)M[i][i]=6;
 for(int j=0;j<(int)e.size();j++){auto [r,c,w]=e[j];M[r][c]=(M[r][c]+((bits>>j&1)?-w:w))&15;}
 int k=0;
 for(int h=0;h<n;h++){
  int v=5,r=-1,c=-1;
  for(int i=h;i<n;i++)for(int j=h;j<n;j++)if(M[i][j]){
   int z=__builtin_ctz(M[i][j]);if(z<v){v=z;r=i;c=j;}
  }
  if(r<0)break;if(++k>limit)return k;
  for(int j=0;j<n;j++)swap(M[h][j],M[r][j]);for(int i=0;i<n;i++)swap(M[i][h],M[i][c]);
  unsigned q=16>>v,p=M[h][h]>>v,inv=1;while(p*inv%q!=1)inv+=2;
  for(int i=h+1;i<n;i++){unsigned u=(M[i][h]>>v)*inv%q;for(int j=h;j<n;j++)M[i][j]=(M[i][j]-u*M[h][j])&15;assert(!M[i][h]);}
 }
 return k;
}
int main(int argc,char**argv){
 assert(argc==2);long long total=0,tests=0;
 for(int n=1;n<=9;n++){
  string fn=string(argv[1])+to_string(n)+".txt";ifstream f(fn);assert(f);
  string s;long long nrows=0,nchecks=0;
  while(getline(f,s)){
   istringstream in(s);int k,g,x;in>>k>>g;assert(k==n&&0<=g&&g<=3);vector<Cell>e;
   while(in>>x)e.push_back({x/18,x/2%9,x%2+1});assert(!e.empty());
   // No signed-tree gauge: try every sign until cap3 is witnessed.
   int best=0;
   for(int b=0;b<1<<(int)e.size();b++){
    int r=count(n,e,b,n-best-1);nchecks++;
    best=max(best,min(3,n-r));if(best==3)break;
   }
   assert(best==g);nrows++;
  }
  total+=nrows;tests+=nchecks;cout<<"n="<<n<<" component records "<<nrows<<" sign checks "<<nchecks<<endl;
 }
 cout<<"PASS: "<<total<<" listed components, "<<tests<<" alternate Smith sign checks."<<endl;
}
