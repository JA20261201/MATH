// Independent unsigned cross-cut check. Expands *all* 9! permutations; no
// symmetry group, signs, gadget tensors, Smith computation, or numerical ranks.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std; using Key=__uint128_t;
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream file(argv[1]);assert(file);
 map<pair<int,int>,vector<vector<int>>> forms;string line;
 while(getline(file,line)){istringstream is(line);string flag;int d,E,z;is>>flag>>d>>E; if(flag!="FORM")continue;
  vector<int>A;while(is>>z)A.push_back(z);forms[{d,E}].push_back(A);}
 int cut[3][81],word[9][4];
 for(int h=0;h<9;h++){int i=h/3,j=h%3;word[h][0]=i;word[h][1]=j;word[h][2]=(i+j)%3;word[h][3]=(2*i+j)%3;}
 for(int c=0;c<81;c++){
  int w[4]={c/27,c/9%3,c/3%3,c%3};
  for(int k=1;k<4;k++){int i=-1,j=-1;for(int t=0;t<9;t++){
     if(word[t][0]==w[0]&&word[t][k]==w[k]){assert(i==-1);i=t;}
     bool eq=true;for(int a=1;a<4;a++)if(a!=k&&word[t][a]!=w[a])eq=false;
     if(eq){assert(j==-1);j=t;}}
     assert(i>=0&&j>=0);cut[k-1][c]=9*i+j;
  }
 }
 int inv[81];for(int c=0;c<81;c++)inv[cut[0][c]]=c;
 for(auto &[tag,A]:forms){
  vector<Key>K;
  int label[9];iota(label,label+9,0);
  do{for(auto&s:A){
   int p[11],n=s.size();for(int i=0;i<n;i++)p[i]=2*(9*label[s[i]/18]+label[s[i]/2%9])+s[i]%2;
   sort(p,p+n);Key z=0;for(int i=0;i<n;i++)z=256*z+1+p[i];K.push_back(z);}
  }while(next_permutation(label,label+9));
  sort(K.begin(),K.end());K.erase(unique(K.begin(),K.end()),K.end());
  int hit[2]{},both=0;
  for(Key key:K){
   int b[11],n=0;for(Key v=key;v;v>>=8)b[n++]=int(v&255)-1;bool ok=true;
   for(int k=1;k<3;k++){int s[11];
    for(int i=0;i<n;i++)s[i]=2*cut[k][inv[b[i]/2]]+(b[i]%2);
    sort(s,s+n);Key v=0;for(int i=0;i<n;i++)v=256*v+s[i]+1;
    bool yes=binary_search(K.begin(),K.end(),v);ok=ok&&yes;hit[k-1]+=yes;
   }
   both+=ok;
  }
  cout<<tag.first<<" "<<tag.second<<" shapes "<<A.size()<<" placed "<<K.size()<<" with each further cut "<<hit[0]<<" "<<hit[1]<<" with BOTH "<<both<<"\n";assert(both==0);
 }
 return 0;
}
