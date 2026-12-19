// C++17. Compile with g++ -std=c++17 -O3 check.cpp -o check
// Run ./check < arms.txt
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <set>
using namespace std;
using Mask=uint64_t;
Mask bit(int i){ return Mask(1)<<i; }
void require(bool b,const string& msg){ if(!b)throw runtime_error(msg); }
int mex(Mask m){require(~m!=0,"mex overflow");return __builtin_ctzll(~m);}
constexpr int full=-1; // all four members of the block attained
struct Tree {
    Mask adj[64]={}, x;
    vector<Mask> edges;
    int h;
    unordered_map<Mask,int> values, caps;
    Mask component(Mask s,Mask seed) const {
        Mask todo=seed,done=0;
        while(todo){
            int v=__builtin_ctzll(todo);
            done|=bit(v);
            todo=(todo|adj[v])&s&~done;
        }
        return done;
    }
    int sg(Mask s) {
        if(!s)return 0;
        auto known=values.find(s);
        if(known!=values.end())return known->second;
        Mask t=component(s,s&-s);
        if(t!=s)return sg(t)^sg(s^t);
        Mask options=0;
        for(Mask e:edges)if((s&e)==e)options|=bit(sg(s^e));
        int z=mex(options);
        require(z<64,"component value too large for mask");
        values[s]=z;
        return z;
    }
    // Extend the rooted label by XOR on detached pieces.
    int k(Mask s){
        if(!(s&x))return h^sg(s);
        Mask t=component(s,x);
        if(t!=s){
            int r=k(t);
            return r==full?full:(r^sg(s^t));
        }
        auto known=caps.find(s);
        if(known!=caps.end())return known->second;
        int z=sg(s),base=(z^h)&~3;
        require(z<16,"residual value above 15");
        Mask excluded=bit(sg(s^x));
        for(Mask e:edges)if((s&e)==e){
            int delta=z^sg(s^e);
            require(delta<16,"residual edge offset above 15");
            if(delta>=4)continue;
            int r=k(s^e);
            if(r!=full)excluded|=bit(r);
        }
        int answer=full;
        for(int i=base;i<base+4;++i)if(!(excluded&bit(i))){answer=i;break;}
        caps[s]=answer;
        return answer;
    }
    bool high(int d)const{return d>=4 && d<16 && (d&~3)!=h;}
    void verify(istringstream& in,int q){
        int n,a;
        require(bool(in>>n>>a)&&n>0&&n<=63&&0<=a&&a<n,"tree header");
        x=bit(a);
        vector<Mask> ys;
        Mask used=x;
        if(q<4)for(int i=0;i<4;++i){
            int b;
            require(bool(in>>b)&&0<=b&&b<n&&!(used&bit(b)),"exit neighbor");
            ys.push_back(bit(b));
            used|=bit(b);
        }
        for(int i=1;i<n;++i){
            int j;
            require(bool(in>>j)&&0<=j&&j<i,"invalid parent");
            adj[i]|=bit(j);adj[j]|=bit(i);
            edges.push_back(bit(i)|bit(j));
        }
        string extra;
        require(!(in>>extra),"extra fields");
        for(int i=0;i<n;++i)require(__builtin_popcountll(adj[i])+bool(used&bit(i))<=50,"degree");
        Mask s=bit(n)-1;
        int z=sg(s);
        cout<<"h="<<h<<" q="<<q<<" n="<<n<<" SG="<<z<<flush;
        require(z==(h^12),"initial value");
        require((sg(s^x)^z)==q,"entry offset");
        for(Mask e:edges){
            require(high(z^sg(s^e)),"edge offset");
            require(k(s^e)!=full,"full block after edge");
        }
        for(int j=0;j<int(ys.size());++j){
            Mask y=ys[j];
            require(high(z^sg(s^y)),"exit offset");
            require((sg(s^x^y)^z)==j,"joint offset");
            require(k(s^y)!=full,"full block after exit");
        }
        cout<<" edges="<<edges.size()<<" y="<<ys.size()<<" k_states="<<caps.size()
            <<" sg_states="<<values.size()<<" OK"<<endl;
    }
};
int main(){
    try{
        set<pair<int,int>> wanted;
        for(int h:{4,8})for(int q=0;q<16;++q)if((q&~3)!=h)wanted.insert({h,q});
        string line;
        while(getline(cin,line)){
            istringstream in(line);
            int h,q;
            require(bool(in>>h>>q)&&wanted.erase({h,q})==1,"row absent or duplicate");
            Tree tree;
            tree.h=h;
            tree.verify(in,q);
        }
        require(wanted.empty(),"incomplete table");
        cout<<"All 24 rooted trees passed."<<endl;
    }catch(exception const& e){cerr<<" FAILED: "<<e.what()<<endl;return 1;}
}
