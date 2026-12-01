import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.snippet-param","scope.assign.patterns"],
	description: "The head of a for-in statement that assigns a snippet parameter is rejected",
	kind: 'compile-error',
	error: { code: "snippet_parameter_assignment" }
});
