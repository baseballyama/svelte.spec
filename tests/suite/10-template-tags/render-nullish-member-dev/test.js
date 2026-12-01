import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.nullish"],
	description: "In development mode, a non-optional render tag whose callee is a member expression (even of a const object) that evaluates to undefined throws invalid_snippet (client only: the server throws a TypeError)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	runtimeError: "invalid_snippet"
});
