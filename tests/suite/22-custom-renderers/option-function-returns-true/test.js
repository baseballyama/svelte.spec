import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.select.function-invalid'],
	description: "A customRenderer function that returns true is rejected: true is a valid value of the option, not of the result of the function",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: () => true } },
	error: { code: 'options_invalid_value' }
});
