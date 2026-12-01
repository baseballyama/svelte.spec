import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.nullish"],
	description: "In development mode, a non-optional render tag whose callee is an undefined prop throws invalid_snippet (client only: the server throws a TypeError)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	runtimeError: "invalid_snippet"
});
