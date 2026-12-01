import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.prefix","scope.dollar.depth"],
	description: "A top-level catch parameter whose name starts with $ is rejected",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "dollar_prefix_invalid"}
});
