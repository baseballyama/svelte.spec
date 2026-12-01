import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.binding-const"],
	description: "bind:this to a const is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_binding"}
});
