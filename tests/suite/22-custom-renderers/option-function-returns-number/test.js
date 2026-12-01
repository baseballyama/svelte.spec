import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.select.function-invalid"],
	description: "A customRenderer function that returns a value other than a string or null is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: () => 42 } },
	error: { code: 'options_invalid_value' }
});
