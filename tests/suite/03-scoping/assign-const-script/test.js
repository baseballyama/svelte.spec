import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "Assigning a const in the script is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
