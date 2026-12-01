import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "Compound assignment to a const is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
