#include "checks.h"
#include "matrix.h"
int main(int argc,char **argv) {
    try {
        require(argc==2,"need checks, matrix or scan");
        if(string(argv[1])=="checks"){
            probe_control();
            alias_pair();
            force_checks();
            feedback_check();
            trajectories();
        } else if(string(argv[1])=="matrix") matrix();
        else if(string(argv[1])=="scan") scan();
        else throw runtime_error("unknown mode");
        require(parity_calls>0,"original kernel not called");
        cout<<"Bit-matched original calls: "<<parity_calls<<'\n';
    } catch(const exception &e) {
        cerr<<"FAIL: "<<e.what()<<'\n';
        return 1;
    }
}
