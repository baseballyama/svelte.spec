import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.binding-const"],
	description: "bind: to an each index is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_binding"}
});
