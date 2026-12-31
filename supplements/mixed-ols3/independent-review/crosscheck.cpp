// Entirely independent geometric map and support key; two bitmaps rather
// than the original variable-length edge-code byte string.
#define main auxiliary_main
#include "independent.cpp"
#undef main
using Mask=pair<K,K>;
int mod3(int x){return (x%3+3)%3;}
int mapCut(int x,int y,int cut){
 int i=x/3,j=x%3, k=mod3(y/3+y%3),l=mod3(2*(y/3)+y%3);
 if(cut==2)return 9*(3*i+mod3(k-i))+(3*mod3(2*(l-j))+j);
 if(cut==3)return 9*(3*i+mod3(l-2*i))+(3*mod3(k-j)+j);
 return 9*x+y;
}
int index(K z){
 ull a=z;
 if(a)return __builtin_ctzll(a);
 return 64+__builtin_ctzll(ull(z>>64));
}
Mask turn(Mask m,int cut){
 Mask ans{0,0};
 while(m.first){int k=index(m.first),j=mapCut(k/9,k%9,cut);K bit=K(1)<<k;
  ans.first|=K(1)<<j;if(m.second&bit)ans.second|=K(1)<<j;m.first^=bit;}
 return ans;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream f(argv[1]);assert(f);map<pair<int,int>,vector<Graph>> form;
 for(string line;getline(f,line);){istringstream is(line);string f;int d,E;is>>f>>d>>E;assert(f=="FORM");auto e=decode(is);assert(E==cost(e));form[{d,E}].push_back(e);}
 for(int c:{2,3}){set<int>S;for(int i=0;i<9;i++)for(int j=0;j<9;j++)S.insert(mapCut(i,j,c));assert(S.size()==81);}
 for(auto& [tag,F]:form){
  vector<Mask> list;int P[9];iota(P,P+9,0);
  do{for(auto& e:F){Mask k{0,0};for(auto a:e){K bit=K(1)<<(9*P[a.x]+P[a.y]);k.first|=bit;if(a.w==2)k.second|=bit;}list.push_back(k);}}while(next_permutation(P,P+9));
  sort(list.begin(),list.end());list.erase(unique(list.begin(),list.end()),list.end());
  int both=0,C2=0,C3=0;
  for(auto k:list){bool a=binary_search(list.begin(),list.end(),turn(k,2)),b=binary_search(list.begin(),list.end(),turn(k,3));C2+=a;C3+=b;both+=a&&b;}
  cout<<tag.first<<" "<<tag.second<<" distinct "<<list.size()<<" cut2 "<<C2<<" cut3 "<<C3<<" both "<<both<<endl;assert(both==0);
 }
}
