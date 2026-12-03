import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.select.function-invalid'],
	description: "A customRenderer function that returns false is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: () => false } },
	error: { code: 'options_invalid_value' }
});
