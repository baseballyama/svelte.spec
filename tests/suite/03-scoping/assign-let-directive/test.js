import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.const"],
	description: "Assigning a let: directive binding is rejected",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "constant_assignment"}
});
