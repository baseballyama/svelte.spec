import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "Assigning a const in a template expression is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
