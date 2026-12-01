import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.prefix","scope.dollar.runes-declarations"],
	description: "In a module, variables whose names start with $ are rejected at any depth",
	kind: 'compile-error',
	error: {code: "dollar_prefix_invalid"}
});
