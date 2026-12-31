// Complete multiset assembly and label restoration for sources from exhaust.cpp.
#define main components_main
#include "exhaust.cpp"
#undef main
struct Block{int n,c;array<int,2> h;Ed e;};
vector<Block> blocks;
int cutmap[3][81];array<int,81> inverse1;
void geometry(){
 int word[9][4];
 for(int k=0;k<9;k++){int i=k/3,j=k%3;word[k][0]=i;word[k][1]=j;word[k][2]=(i+j)%3;word[k][3]=(2*i+j)%3;}
 for(int k=1;k<4;k++){
  array<bool,81> seen{};
  for(int i=0;i<9;i++)for(int j=0;j<9;j++){
    int p=0;for(int a=0;a<4;a++)p=3*p+word[(a==0||a==k)?i:j][a];
    assert(!seen[p]);seen[p]=true;cutmap[k-1][p]=9*i+j;if(k==1)inverse1[9*i+j]=p;
  }
 }
}
array<array<long long,8>,12> totals[2]{};
vector<array<int,9>> labels;
void build_labels(){
 // Enumerate exact subgroup of code-preserving permutations of (i,j) on F3^2
 // that keeps the ordered first cut fixed. Acting on cut labels simultaneously
 // permutes the other two cuts (possibly transposing). Use only verified actions.
 array<int,9> P; iota(P.begin(),P.end(),0); vector<array<int,9>> H;
 do{
  bool found=false;
  // We can simply ask whether acting by P on both sides of cut one restores
  // the two remaining incidence arrays up to independent COMMON label permutation P
  // (same action on codewords), swap of the two cuts, and transposes.
  for(int sw=0;sw<=1&&!found;sw++)for(int mask=0;mask<4&&!found;mask++){
     bool ok=true; for(int k=1;k<=2&&ok;k++)for(int c=0;c<81;c++){
        int i=cutmap[0][c]/9,j=cutmap[0][c]%9;
        int dest=inverse1[9*P[i]+P[j]], u=cutmap[k][c]/9,v=cutmap[k][c]%9;
        if((mask>>(k-1))&1)swap(u,v);
        if(cutmap[sw?3-k:k][dest]!=9*P[u]+P[v]){ok=false;break;}
     }
     if(ok)found=true;
  }
  if(found)H.push_back(P);
 }while(next_permutation(P.begin(),P.end()));
 do{bool least=true;for(auto &h:H){for(int v:P){if(h[v]<v)least=false;if(h[v]!=v)break;}if(!least)break;}if(least)labels.push_back(P);}while(next_permutation(P.begin(),P.end()));
 assert(H.size()*labels.size()==362880);
 cout<<"simultaneous-label actions "<<H.size()<<" assignments "<<labels.size()<<"\n";
}
int lim=9;
void read(const string&name) {
 for(int n=1;n<=lim;n++){ifstream f(name+to_string(n)+".txt");assert(f);string l;
  while(getline(f,l)){istringstream is(l); Block b;is>>b.n>>b.h[0]>>b.h[1];int z;b.c=0;
    while(is>>z){int w=z%2+1;b.c+=w*w;b.e.push_back({z/18,z/2%9,w});}
    assert(b.n==n);blocks.push_back(b);}}
 stable_sort(blocks.begin(),blocks.end(),[](auto&a,auto&b){return a.c<b.c;});
}
void filter(const Ed&e,int cost,int l){
 auto&C=totals[l][cost];C[0]++;
 cout<<"FORM "<<(l?6:2)<<" "<<cost;for(auto z:e)cout<<" "<<2*(9*z.u+z.v)+z.w-1;cout<<"\n";
 for(auto &P:labels){
  C[1]++;Ed A,B;for(auto x:e){int p=inverse1[9*P[x.u]+P[x.v]],u=cutmap[1][p],v=cutmap[2][p];
    A.push_back({u/9,u%9,x.w});B.push_back({v/9,v%9,x.w});}
  if(!fit(9,A,3))continue;C[2]++;
  if(!fit(9,B,3))continue;C[3]++;
  if(losses(9,A,3)[l]<3)continue;C[4]++;
  if(losses(9,B,3)[l]<3)continue;C[5]++;
  // Restore all signs if individual cut tests survive.
  int m=e.size();for(int bits=0;bits<1<<m;bits++){
    Ed o=e,s=A,t=B;
    for(int i=0;i<m;i++)if(bits>>i&1){o[i].w=-o[i].w;s[i].w=-s[i].w;t[i].w=-t[i].w;}
    if(generators(9,o,l?6:2,6)<=6&&generators(9,s,l?6:2,6)<=6&&generators(9,t,l?6:2,6)<=6)C[6]++;
  }
 }
}
void assemble(int l,int start,int n,int c,int h,Ed&e){
 if(h>=3)filter(e,c,l);
 for(int j=start;j<(int)blocks.size();j++){
  const auto &b=blocks[j];if(c+b.c>11)break;
  if(b.h[l]<0||n+b.n>9||h+b.h[l]+(11-c-b.c)/2<3)continue;
  size_t old=e.size();for(auto x:b.e)e.push_back({x.u+n,x.v+n,x.w});
  assemble(l,j,n+b.n,c+b.c,h+b.h[l],e);e.resize(old);
 }
}
int main(int argc,char**argv){if(argc<2)return 2;if(argc>2)lim=atoi(argv[2]);geometry();build_labels();read(argv[1]);
 for(int l=0;l<2;l++){
   Ed e;assemble(l,0,0,0,0,e);
   for(int c=1;c<=11;c++){auto&a=totals[l][c];if(a[0]){cout<<(l?6:2)<<" "<<c;for(int i=0;i<7;i++)cout<<" "<<a[i];cout<<"\n";}}
 }return 0;}
