import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.import"],
	description: "Assigning a namespace import is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
