/*******************************************************************\

Module: Unit tests for smt2_dect

\*******************************************************************/

/// \file
/// Unit tests for smt2_dect

#ifndef _WIN32

#  include <util/arith_tools.h>
#  include <util/bitvector_types.h>
#  include <util/namespace.h>
#  include <util/std_expr.h>
#  include <util/symbol_table.h>
#  include <util/tempdir.h>

#  include <solvers/smt2/smt2_dec.h>
#  include <sys/stat.h>
#  include <testing-utils/message.h>
#  include <testing-utils/use_catch.h>

#  include <fstream>

namespace
{
/// Write an executable solver script that optionally prints \p verdict on
/// stdout, prints \p message on stderr, and exits with \p exit_code.
std::string failing_solver(
  temp_dirt &dir,
  const std::string &message,
  const std::string &verdict = "",
  int exit_code = 16)
{
  const std::string path = dir("failing-solver");
  {
    std::ofstream out(path);
    out << "#!/bin/sh\n"
        << (verdict.empty() ? "" : "echo " + verdict + "\n") << "echo '"
        << message << "' >&2\nexit " << exit_code << '\n';
  }
  chmod(path.c_str(), 0700);
  return path;
}
} // namespace

TEST_CASE(
  "smt2_dect reports a solver that ran out of memory",
  "[core][solvers][smt2]")
{
  using resultt = decision_proceduret::resultt;

  temp_dirt dir("smt2_dec_XXXXXX");
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  const symbol_exprt x{"x", unsignedbv_typet{4}};

  SECTION("out of memory")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "Out of memory"),
      null_message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE(solver.solver_out_of_memory());
  }

  SECTION("an allocation failure in GMP")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "GNU MP: Cannot allocate memory (size=8)", "", 21),
      null_message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE(solver.solver_out_of_memory());
  }

  SECTION("a C++ bad_alloc diagnostic")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(
        dir, "terminate called after throwing std::bad_alloc", "", 1),
      null_message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE(solver.solver_out_of_memory());
  }

  SECTION("an accepted verdict despite the message")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "Out of memory", "unsat"),
      null_message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_UNSATISFIABLE);
    REQUIRE_FALSE(solver.solver_out_of_memory());
  }

  SECTION("another failure")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "syntax error"),
      null_message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE_FALSE(solver.solver_out_of_memory());
  }
}

#endif
