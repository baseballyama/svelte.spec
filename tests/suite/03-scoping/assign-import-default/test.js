import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.import"],
	description: "Updating a default import is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
