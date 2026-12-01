import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.select.function-invalid"],
	description: "A customRenderer function that returns undefined for a component is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: () => undefined } },
	error: { code: 'options_invalid_value' }
});
