import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.custom-renderer-value"],
	description: "experimental.customRenderer: false is rejected",
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: false } },
	error: { code: 'options_invalid_value' }
});
