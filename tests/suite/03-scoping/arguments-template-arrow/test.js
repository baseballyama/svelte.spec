import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "arguments in an arrow function in the template is rejected",
	kind: 'compile-error',
	error: {code: "invalid_arguments_usage"}
});
