import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.prefix","scope.dollar.runes-declarations"],
	description: "In runes mode a nested function declaration whose name starts with $ is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "dollar_prefix_invalid"}
});
