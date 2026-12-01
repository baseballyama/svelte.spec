import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.runes-declarations"],
	description: "In runes mode, a nested function declaration named $f is rejected even when a parameter has the same name (proposed expected failure: the reference finds the parameter binding and skips the check)",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "dollar_prefix_invalid"}
});
