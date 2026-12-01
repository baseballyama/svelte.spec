import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "arguments in an arrow function that is not inside a function is rejected",
	kind: 'compile-error',
	error: {code: "invalid_arguments_usage"}
});
