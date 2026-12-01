import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "Assigning a {@const} is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
