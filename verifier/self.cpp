#include "search.hpp"

int main() {
    try {
        self_test();
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "search test failed: " << e.what() << '\n';
        return 1;
    }
}
