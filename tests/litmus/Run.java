import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.ast.Command;
import edu.mit.csail.sdg.ast.Module;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import kodkod.engine.satlab.SATFactory;

/** Runs every NAME.gen given, and compares the answers with NAME.ref. For Alloy 6. */
public class Run {
  public static void main(String[] files) throws Exception {
    int wrong = 0;
    for (String file : files) {
      Module world = CompUtil.parseEverything_fromFile(A4Reporter.NOP, null, file);
      List<String> got = new ArrayList<>();
      for (Command command : world.getAllCommands()) {
        A4Options options = new A4Options();
        options.solver = SATFactory.find("sat4j").get();
        got.add(TranslateAlloyToKodkod.execute_command(
            A4Reporter.NOP, world.getAllReachableSigs(), command, options).satisfiable()
            ? "SATISFIABLE" : "NOSOLUTION");
      }
      List<String> want = new ArrayList<>();
      for (String line : Files.readAllLines(Paths.get(file.replaceAll("\\.gen$", ".ref")))) {
        if (!line.isBlank()) want.add(line.trim());
      }
      if (!got.equals(want)) {
        wrong++;
        System.out.println(file + ": Alloy says " + got + ", expected " + want);
      }
    }
    System.out.println(files.length + " files, " + wrong + " mismatches");
    if (wrong > 0) System.exit(1);
  }
}
