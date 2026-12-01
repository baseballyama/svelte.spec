import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "arguments in a template expression is rejected",
	kind: 'compile-error',
	error: {code: "invalid_arguments_usage"}
});
