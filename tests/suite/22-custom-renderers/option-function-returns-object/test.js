import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.select.function-invalid'],
	description: "A customRenderer function that returns an object is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: () => ({}) } },
	error: { code: 'options_invalid_value' }
});
