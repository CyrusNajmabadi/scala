package scala.tools.nsc.transform.patmat

import org.junit.Assert._
import org.junit.Test
import scala.reflect.internal.util.BatchSourceFile
import scala.reflect.io.VirtualDirectory
import scala.tools.nsc.{Global, Settings}
import scala.tools.nsc.reporters.StoreReporter

class BoundedEnumerationTest {
  @Test def boundedWarningsAcrossRunsAndDeclarationOrders(): Unit = {
    val orders = List((0 until 25).toList, (0 until 25).reverse.toList, (0 until 25 by 2).toList ++ (1 until 25 by 2).toList)
    orders.foreach { order =>
      val settings = new Settings
      settings.usejavacp.value = true
      settings.outputDirs.setSingleOutput(new VirtualDirectory("warnings", None))
      val reporter = new StoreReporter
      val global = new Global(settings, reporter)
      val declarations = order.map(i => f"case object S$i%02d extends Securable").mkString("\n")
      val code = "sealed trait Securable\n" + declarations +
        "\nobject Test { def f(x: Securable): Unit = x match { case S00 | S01 | S02 | S03 => () } }\n"
      var reference = List.empty[(Int, Int, Int, String)]
      for (index <- 0 until 12) {
        reporter.reset()
        val run = new global.Run
        run.compileSources(List(new BatchSourceFile("Bounded.scala", code)))
        assertFalse(reporter.infos.mkString("\n"), reporter.hasErrors)
        val warnings = reporter.infos.toList.sortBy(w => (w.pos.point, w.msg))
        assertEquals(warnings.mkString("\n"), 2, warnings.size)
        warnings.foreach { w =>
          assertEquals(reporter.WARNING, w.severity)
          assertEquals(27, w.pos.line)
        }
        assertEquals(1, warnings.count(_.msg.startsWith("Exhaustivity analysis reached max recursion depth")))
        val missing = warnings.find(_.msg.startsWith("match may not be exhaustive.")).get.msg
        val alternatives = missing.split("following inputs: ")(1).split(", ").toList
        assertEquals(missing, 20, alternatives.size)
        assertEquals(missing, alternatives.distinct, alternatives)
        alternatives.foreach { alternative =>
          assertTrue(missing, (4 until 25).map(i => f"S$i%02d").contains(alternative))
        }
        val current = warnings.map(w => (w.pos.line, w.pos.column, w.severity.id, w.msg))
        if (index == 0) reference = current else assertEquals(reference, current)
      }
    }
  }
  @Test def clauseInsertionOrderAndEqualKeys(): Unit = {
    val settings = new Settings
    settings.usejavacp.value = true
    val global = new Global(settings)
    val run = new global.Run
    val unit = new global.CompilationUnit(new BatchSourceFile("test.scala", ""))
    val typer = global.analyzer.newTyper(global.analyzer.rootContext(unit))
    val analysis = new global.patmat.OptimizingMatchTranslator(typer, global.NoPosition, false)
    import analysis._
    val symbols = (0 until 3).map { i =>
      val tree = global.Ident(global.TermName("v" + i)).setType(global.definitions.AnyRefTpe)
      Sym(Var(tree), TypeConst(global.definitions.AnyRefTpe))
    }
    val mapping = new SymbolMapping(symbols.toSet)
    val a = mapping.lit(symbols(0))
    val b = mapping.lit(symbols(1))
    val c = mapping.lit(symbols(2))
    val clauses = List(clause(a, b), clause(-a, -b), clause(c))
    val reference = findAllModelsFor(Solvable(clauses.toArray, mapping), global.NoSymbol)
    assertEquals(2, reference.size)
    reference.foreach { solution =>
      assertTrue(solution.model(symbols(0)) != solution.model(symbols(1)))
      assertTrue(solution.model(symbols(2)))
      assertTrue(solution.unassigned.isEmpty)
    }
    clauses.permutations.foreach { order =>
      assertEquals(reference, findAllModelsFor(Solvable(order.toArray, mapping), global.NoSymbol))
      // Equal literal sequences represent the same clause, so tied keys must preserve models.
      assertEquals(reference, findAllModelsFor(Solvable((order :+ order.head).toArray, mapping), global.NoSymbol))
    }
  }
  @Test def semanticSymbolMappingFollowsCreationOrder(): Unit = {
    val settings = new Settings
    settings.usejavacp.value = true
    val global = new Global(settings)
    val run = new global.Run
    val unit = new global.CompilationUnit(new BatchSourceFile("Mapping.scala", ""))
    val typer = global.analyzer.newTyper(global.analyzer.rootContext(unit))
    for (attempt <- 0 until 8) {
      val analysis = new global.patmat.OptimizingMatchTranslator(typer, global.NoPosition, false)
      import analysis._
      val tree = global.Ident(global.TermName("v")).setType(global.definitions.IntTpe)
      val variable = Var(tree)
      val constants = (0 until 24).map(i => TypeConst(global.ConstantType(global.Constant(i))))
      val symbols = constants.map(c => Sym(variable, c))
      val orders = List(symbols, symbols.reverse, symbols.drop(7) ++ symbols.take(7))
      orders.foreach { order =>
        val mapping = new SymbolMapping(order.toSet)
        assertEquals((1 to 24).toList, symbols.map(mapping.variableForSymbol).toList)
        assertEquals(24, mapping.variableForSymbol.size)
        symbols.foreach(s => assertSame(s, mapping.symForVar(mapping.variableForSymbol(s))))
      }
      // Equal rendered constants on distinct variables must keep distinct SAT identities.
      val sameText = (0 until 12).map { _ =>
        val path = global.Ident(global.TermName("same")).setType(global.definitions.AnyRefTpe)
        Sym(Var(path), TypeConst(global.definitions.AnyRefTpe))
      }
      assertEquals(1, sameText.map(_.const.toString).distinct.size)
      val tiedMapping = new SymbolMapping(sameText.toSet)
      assertEquals(12, tiedMapping.size)
      assertEquals((1 to 12).toList, sameText.map(tiedMapping.variableForSymbol).toList)
    }
  }

  @Test def boundedWarningsAcrossCompilerWarmupStates(): Unit = {
    val declarations = (0 until 25).map(i => f"case object S$i%02d extends Securable").mkString("\n")
    val code = "sealed trait Securable\n" + declarations +
      "\nobject Test { def f(x: Securable): Unit = x match { case S00 | S01 | S02 | S03 => () } }\n"
    var reference = Option.empty[List[(String, Int, Int, Int, String)]]
    for (warmupCount <- List(0, 1, 5, 20)) {
      val settings = new Settings
      settings.usejavacp.value = true
      settings.outputDirs.setSingleOutput(new VirtualDirectory("warnings", None))
      val reporter = new StoreReporter
      val global = new Global(settings, reporter)
      if (warmupCount > 0) {
        val prelude = "package warm; " + (0 until warmupCount).map { i =>
          s"class C$i { def f(x: Int): Int = x + $i }"
        }.mkString("\n")
        new global.Run().compileSources(List(new BatchSourceFile("Warmup.scala", prelude)))
        assertFalse(reporter.infos.mkString("\n"), reporter.hasErrors)
        reporter.reset()
      }
      new global.Run().compileSources(List(new BatchSourceFile("Bounded.scala", code)))
      assertFalse(reporter.infos.mkString("\n"), reporter.hasErrors)
      val warnings = reporter.infos.toList.sortBy(w => (w.pos.point, w.msg))
      assertEquals(2, warnings.size)
      assertEquals(1, warnings.count(_.msg.startsWith("Exhaustivity analysis reached max recursion depth")))
      warnings.foreach { w =>
        assertEquals(reporter.WARNING, w.severity)
        assertEquals(27, w.pos.line)
      }
      val missing = warnings.find(_.msg.startsWith("match may not be exhaustive.")).get.msg
      val alternatives = missing.split("following inputs: ")(1).split(", ").toList
      assertEquals(20, alternatives.size)
      assertEquals(alternatives.distinct, alternatives)
      alternatives.foreach(a => assertTrue(missing, (4 until 25).map(i => f"S$i%02d").contains(a)))
      val current = warnings.map(w => (w.severity.toString, w.pos.line, w.pos.column, w.pos.point, w.msg))
      reference match {
        case Some(expected) => assertEquals(expected, current)
        case None => reference = Some(current)
      }
    }
  }

  @Test def boundedTupleWarningsAcrossCompilerWarmupStates(): Unit = {
    val declarations = (0 until 25).map(i => f"case object S$i%02d extends Securable").mkString("\n")
    val code = "sealed trait Securable\n" + declarations +
      "\nobject Test { def f(xs: Map[Securable, Securable]): Unit = xs.foreach { " +
      "case (S00, _: Securable) => (); case (S01, _: Securable) => () } }\n"
    var reference = Option.empty[List[(Int, Int, Int, String)]]
    for (warmupCount <- List(0, 1, 2, 5, 10, 20, 40, 80)) {
      val settings = new Settings
      settings.usejavacp.value = true
      settings.outputDirs.setSingleOutput(new VirtualDirectory("tuple-warnings", None))
      val reporter = new StoreReporter
      val global = new Global(settings, reporter)
      if (warmupCount > 0) {
        val prelude = "package warm; " + (0 until warmupCount).map { i =>
          s"class C$i { def f(x: Int): Int = x + $i }"
        }.mkString("\n")
        new global.Run().compileSources(List(new BatchSourceFile("Warmup.scala", prelude)))
        assertFalse(reporter.infos.mkString("\n"), reporter.hasErrors)
        reporter.reset()
      }
      new global.Run().compileSources(List(new BatchSourceFile("Tuple.scala", code)))
      assertFalse(reporter.infos.mkString("\n"), reporter.hasErrors)
      val warnings = reporter.infos.toList.sortBy(w => (w.pos.point, w.msg))
      assertEquals(warnings.mkString("\n"), 2, warnings.size)
      assertEquals(1, warnings.count(_.msg.startsWith("Exhaustivity analysis reached max recursion depth")))
      warnings.foreach { w =>
        assertEquals(reporter.WARNING, w.severity)
        assertEquals(27, w.pos.line)
      }
      val missing = warnings.filter(_.msg.startsWith("match may not be exhaustive."))
      assertEquals(1, missing.size)
      val examples = "\\(S([0-9]{2}), S([0-9]{2})\\)".r.findAllMatchIn(missing.head.msg).map { m =>
        (m.group(1).toInt, m.group(2).toInt)
      }.toList
      assertEquals(missing.head.msg, 20, examples.size)
      assertEquals(examples.distinct, examples)
      examples.foreach { case (left, right) =>
        assertTrue(missing.head.msg, left >= 2 && left < 25 && right >= 0 && right < 25)
      }
      val current = warnings.map(w => (w.pos.line, w.pos.column, w.severity.id, w.msg))
      reference match {
        case Some(expected) => assertEquals(expected, current)
        case None => reference = Some(current)
      }
    }
  }

}
