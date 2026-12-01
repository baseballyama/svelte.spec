import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.snippet-param","scope.assign.patterns"],
	description: "A destructuring assignment to a snippet parameter is rejected (reference defect: produces code that fails to load)",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "snippet_parameter_assignment"}
});
