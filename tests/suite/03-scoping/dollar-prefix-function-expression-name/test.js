import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.prefix","scope.dollar.depth"],
	description: "The name of a function expression outside any function body is checked",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "dollar_prefix_invalid"}
});
