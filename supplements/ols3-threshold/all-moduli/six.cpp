#include "matrix.hpp"
int main(){
 init();std::string ln;int k=0;
 while(getline(cin,ln)){int tag;auto a=decode(ln,tag);++k;
 for(int sg:{1,-1}){auto x=a;for(int &v:x)v*=sg;std::cout<<k<<" sign "<<sg<<" cuts";
 for(int i=0;i<3;i++){Smith<Mat9> f{cut(x,i,6)};std::cout<<" "<<f.reduce(2,2);}
 std::cout<<" K";for(int i=0;i<4;i++){Smith<Kmat> f{pencil(x,6,i)};std::cout<<" "<<f.reduce(2,2);}
 std::cout<<"\n";}}
}
