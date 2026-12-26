/*******************************************************************\

Module: Unit tests for prop_conv_solvert

\*******************************************************************/

/// \file
/// Unit tests for prop_conv_solvert

#include <util/cout_message.h>
#include <util/std_expr.h>

#include <solvers/prop/prop_conv_solver.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/use_catch.h>

#include <new>

namespace
{
/// Runs out of memory in the underlying SAT solve on the first call.
class solve_out_of_memory_propt : public satcheckt
{
public:
  using satcheckt::satcheckt;

  bool fail = true;

protected:
  resultt do_prop_solve(const bvt &assumptions) override
  {
    if(fail)
    {
      fail = false;
      throw std::bad_alloc();
    }
    return satcheckt::do_prop_solve(assumptions);
  }
};
} // namespace

SCENARIO(
  "prop_conv_solvert propagates solve-time out-of-memory and pops assumptions",
  "[core][solvers][prop][prop_conv_solver]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);
  solve_out_of_memory_propt satcheck(message_handler);
  prop_conv_solvert solver(satcheck, message_handler);
  const symbol_exprt a{"a", bool_typet{}};
  solver.set_to_true(a);

  WHEN("the SAT solve throws std::bad_alloc under a contradicting assumption")
  {
    REQUIRE_THROWS_AS(solver(not_exprt{a}), std::bad_alloc);

    THEN("the assumption scope was popped for a subsequent solve")
    {
      REQUIRE(solver() == decision_proceduret::resultt::D_SATISFIABLE);
    }
  }
}
