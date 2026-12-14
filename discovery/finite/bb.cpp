#include <iostream>
#include <vector>
#include <string>
using namespace std;
int main(){
 string name;
 while(cin>>name){
 string s;for(char c:name) if(c!='_')s+=c;
 if(s.size()!=36)return 1;
 int closed=0,used=0;
 for(int k=1;k<=9;k++){
 int size=1<<(2*k+1),mid=1<<k;
 vector<unsigned char> seen(6*size);
 vector<int> todo{0};seen[0]=1;bool fail=false;
 for(size_t i=0;i<todo.size();i++){
 int z=todo[i],t=z%size,j=(z/size*2+!!(t&mid))*3;
 if(s[j]=='H'){fail=true;break;}
 t=(t&~mid)|((s[j]-'0')<<k);
 bool right=s[j+1]=='R';
 int u=right?t>>1:(t<<1)&(size-1), state=s[j+2]-'A';
 for(int b:{0,1}){
 int v=state*size+u+b*(right?size/2:1);
 if(!seen.at(v)){seen[v]=1;todo.push_back(v);}
 }
 }
 if(!fail){closed=k;used=todo.size();break;}
 }
 cout<<name<<" "<<closed<<" "<<used<<"\n";
 }
}
