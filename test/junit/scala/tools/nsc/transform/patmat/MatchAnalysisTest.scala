package scala.tools.nsc.transform.patmat

import org.junit.Assert._
import org.junit.Test

import scala.reflect.internal.util.BatchSourceFile
import scala.reflect.io.VirtualDirectory
import scala.tools.nsc.{Global, Settings}
import scala.tools.nsc.reporters.StoreReporter

class MatchAnalysisTest {
  @Test def negativeConstraintOrder(): Unit = {
    val settings = new Settings
    settings.usejavacp.value = true
    val global = new Global(settings)
    val run = new global.Run
    val unit = new global.CompilationUnit(new BatchSourceFile("test.scala", ""))
    val typer = global.analyzer.newTyper(global.analyzer.rootContext(unit))
    val analysis = new global.patmat.OptimizingMatchTranslator(typer, global.NoPosition, false)
    import analysis._

    val root = TypeConst(global.definitions.AnyRefTpe)
    def constant() = {
      val symbol = global.rootMirror.RootClass.newClassSymbol(global.TypeName("Same"))
      symbol.setInfo(global.ClassInfoType(List(global.definitions.AnyRefTpe), global.newScope, symbol))
      TypeConst(symbol.tpe)
    }
    val first = constant()
    val second = constant()
    assertNotEquals(first, second)
    assertEquals(first.toString, second.toString)

    val forward = NegativeExample(root, Set(first, second))
    val reverse = NegativeExample(root, Set(second, first))
    assertEquals(forward, reverse)
    assertEquals(forward.hashCode, reverse.hashCode)
    assertEquals(List(forward), CounterExample.prune(List(forward, reverse)))
    // Equal rendering must not conflate different constraints.
    val onlyFirst = NegativeExample(root, Set(first))
    val onlySecond = NegativeExample(root, Set(second))
    assertEquals(onlyFirst.toString, onlySecond.toString)
    assertEquals(List(onlyFirst, onlySecond), CounterExample.prune(List(onlyFirst, onlySecond)))
  }

  @Test def exhaustiveWarningsAcrossCompilerRuns(): Unit = {
    val settings = new Settings
    settings.usejavacp.value = true
    settings.outputDirs.setSingleOutput(new VirtualDirectory("warnings", None))
    val reporter = new StoreReporter
    val global = new Global(settings, reporter)
    val code = """abstract class Expression
                 |abstract class Attribute extends Expression
                 |case class Add(left: Expression, right: Expression, mode: Int) extends Expression
                 |case class Subtract(left: Expression, right: Expression, mode: Int) extends Expression
                 |object Test {
                 |  def first(value: Option[Expression]): Int = value match {
                 |    case Some(Add(_: Attribute, _, _)) => 1
                 |    case Some(Subtract(_: Attribute, _, _)) => 2
                 |    case None => 3
                 |  }
                 |  def second(value: Option[Expression]): Int = value match {
                 |    case Some(Add(_: Attribute, _, _)) => 1
                 |    case Some(Subtract(_: Attribute, _, _)) => 2
                 |    case None => 3
                 |  }
                 |}
                 |""".stripMargin
    val negative = "Some((x: Expression forSome x not in (Add, Subtract)))"
    var reference = List.empty[(Int, Int, String)]
    // Reusing Global exercises the hash-consed constraints across fresh compiler runs.
    for (index <- 0 until 12) {
      reporter.reset()
      val run = new global.Run
      run.compileSources(List(new BatchSourceFile("Test.scala", code)))
      assertFalse(reporter.infos.mkString("\n"), reporter.hasErrors)
      val warnings = reporter.infos.toList.sortBy(_.pos.point)
      assertEquals(2, warnings.size)
      assertEquals(List(6, 11), warnings.map(_.pos.line))
      warnings.foreach { warning =>
        assertEquals(reporter.WARNING, warning.severity)
        assertTrue(warning.msg, warning.msg.startsWith("match may not be exhaustive."))
        val start = warning.msg.indexOf(negative)
        assertTrue(warning.msg, start >= 0)
        assertEquals(warning.msg, -1, warning.msg.indexOf(negative, start + negative.length))
      }
      val current = warnings.map(w => (w.pos.line, w.pos.column, w.msg))
      if (index == 0) reference = current
      else assertEquals(reference, current)
    }
  }
}
