import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.snippet-param"],
	description: "Assigning a snippet parameter is rejected in legacy mode too",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "snippet_parameter_assignment"}
});
