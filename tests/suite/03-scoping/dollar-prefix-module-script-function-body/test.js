import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.prefix","scope.dollar.depth"],
	description: "In the module script, declarations in the body of a top-level function have depth 1 and are checked",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "dollar_prefix_invalid"}
});
