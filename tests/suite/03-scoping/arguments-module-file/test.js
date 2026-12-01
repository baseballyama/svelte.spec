import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.arguments"],
	description: "arguments at the top level of a .svelte.js module is rejected",
	kind: 'compile-error',
	error: {code: "invalid_arguments_usage"}
});
