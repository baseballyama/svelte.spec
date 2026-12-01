import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.unrecognised"],
	description: "An unknown option name inside experimental is rejected for a module compilation too",
	kind: "compile-error",
	compileOptions: {"experimental":{"bogus":1}},
	error: {"code":"options_unrecognised"},
});
