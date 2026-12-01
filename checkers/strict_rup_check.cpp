// Strict checker for the RUP-only subset of textual LRAT.
// Written independently for the Pammer reproduction, 22 October 2026.
// Compile: c++ -O2 -std=c++17 strict_rup_check.cpp -o strict-rup-check
// Run:     ./strict-rup-check formula.cnf proof.lrat
//
// Every added clause is checked by assigning all its literals FALSE,
// then applying the listed earlier clauses as unit propagations until
// an actual conflicting clause is reached. In particular, an empty
// added clause is NEVER accepted without an actual conflict.
// RAT steps (negative hints) are deliberately unsupported and rejected.
// Input clauses are trusted only as the premise CNF, not as graph facts.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct Clause { std::vector<int> literals; bool live = false; };

static void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

static int integer(const std::string& token) {
    size_t end = 0;
    long long value = std::stoll(token, &end);
    require(end == token.size() && value >= -2000000000LL &&
            value <= 2000000000LL, "invalid integer");
    return int(value);
}

static std::vector<int> normalized(std::vector<int> literals) {
    std::sort(literals.begin(), literals.end());
    literals.erase(std::unique(literals.begin(), literals.end()), literals.end());
    return literals;
}

int main(int argc, char** argv) {
    try {
        require(argc == 3, "usage: strict-rup-check FORMULA.cnf PROOF.lrat");
        std::ifstream formula(argv[1]), proof(argv[2]);
        require(bool(formula) && bool(proof), "cannot open input file");
        std::vector<Clause> clauses(1);
        std::string token;
        int variables = -1, expected = -1;
        std::vector<int> pending;
        while (formula >> token) {
            if (token == "c") { std::getline(formula, token); continue; }
            if (token == "p") {
                require(variables < 0, "duplicate CNF header");
                formula >> token >> variables >> expected;
                require(token == "cnf" && variables >= 0 && expected >= 0,
                        "bad CNF header");
                continue;
            }
            require(variables >= 0, "missing CNF header");
            int literal = integer(token);
            if (literal == 0) {
                clauses.push_back({normalized(pending), true});
                pending.clear();
            } else {
                require(std::abs(literal) <= variables, "CNF literal exceeds header");
                pending.push_back(literal);
            }
        }
        require(pending.empty() && int(clauses.size()) == expected + 1,
                "CNF clause count mismatch or unterminated clause");

        // A stamp avoids clearing every variable assignment for each lemma.
        std::vector<uint64_t> stamp(variables + 1, 0);
        std::vector<signed char> value(variables + 1, 0);
        uint64_t round = 0, additions = 0, deletions = 0, hints_used = 0;
        bool empty_derived = false;
        for (size_t i = 1; i < clauses.size(); ++i)
            if (clauses[i].literals.empty()) empty_derived = true;
        int largest_id = expected;
        std::string line;
        size_t line_number = 0;
        while (std::getline(proof, line)) {
            ++line_number;
            std::istringstream row(line);
            std::vector<std::string> fields;
            while (row >> token) fields.push_back(token);
            if (fields.empty() || fields[0] == "c") continue;
            require(fields.size() >= 3, "short LRAT line");
            int id = integer(fields[0]);
            require(id > 0, "nonpositive LRAT line identifier");
            if (fields[1] == "d") {
                require(fields.back() == "0", "unterminated deletion line");
                for (size_t j = 2; j + 1 < fields.size(); ++j) {
                    int old = integer(fields[j]);
                    require(old > 0 && old < int(clauses.size()) && clauses[old].live,
                            "deleting a nonexistent or deleted clause");
                    clauses[old].live = false;
                    clauses[old].literals.clear();
                    ++deletions;
                }
                continue;
            }
            require(id > largest_id, "addition identifiers are not increasing");
            std::vector<int> added, hints;
            size_t j = 1;
            for (; j < fields.size() && fields[j] != "0"; ++j)
                added.push_back(integer(fields[j]));
            require(j < fields.size(), "missing added-clause delimiter");
            for (++j; j < fields.size() && fields[j] != "0"; ++j) {
                int hint = integer(fields[j]);
                require(hint > 0, "RAT / negative hints are unsupported");
                hints.push_back(hint);
            }
            require(j + 1 == fields.size(), "missing hint terminator or trailing fields");
            added = normalized(added);
            ++round;
            bool conflict = false;
            auto assign = [&](int variable, int truth) {
                if (variable >= int(stamp.size())) {
                    stamp.resize(variable + 1, 0);
                    value.resize(variable + 1, 0);
                }
                if (stamp[variable] == round) return value[variable] == truth;
                stamp[variable] = round;
                value[variable] = truth;
                return true;
            };
            for (int literal : added)
                if (!assign(std::abs(literal), literal > 0 ? -1 : 1)) conflict = true;
            // A tautological added clause has contradictory negated assumptions.
            for (int hint : hints) {
                require(hint < int(clauses.size()) && clauses[hint].live,
                        "using a nonexistent or deleted hint clause");
                if (conflict) continue;
                ++hints_used;
                int unit = 0, unassigned = 0;
                bool satisfied = false;
                for (int literal : clauses[hint].literals) {
                    int v = std::abs(literal);
                    if (v >= int(stamp.size()) || stamp[v] != round) {
                        unit = literal; ++unassigned;
                    } else if (value[v] == (literal > 0 ? 1 : -1)) {
                        satisfied = true;
                    }
                }
                require(!satisfied && unassigned <= 1,
                        "hint is not a unit clause or a conflict at LRAT line " +
                        std::to_string(line_number));
                if (unassigned == 0) conflict = true;
                else require(assign(std::abs(unit), unit > 0 ? 1 : -1),
                             "internal assignment inconsistency");
            }
            require(conflict, "no actual RUP conflict at LRAT line " +
                              std::to_string(line_number));
            if (id >= int(clauses.size())) clauses.resize(id + 1);
            clauses[id] = {added, true};
            largest_id = id;
            ++additions;
            if (added.empty()) empty_derived = true;
        }
        require(empty_derived, "proof never derives the empty clause");
        std::cout << "s VERIFIED STRICT RUP\n"
                  << "c additions " << additions << " deletions " << deletions
                  << " checked_hints " << hints_used << "\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "s NOT VERIFIED\nc " << error.what() << "\n";
        return 1;
    }
}
