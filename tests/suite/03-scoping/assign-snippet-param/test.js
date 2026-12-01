import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.snippet-param"],
	description: "Assigning a snippet parameter is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "snippet_parameter_assignment"}
});
