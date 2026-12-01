import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "arguments at the top level of the instance script is rejected",
	kind: 'compile-error',
	error: {code: "invalid_arguments_usage"}
});
