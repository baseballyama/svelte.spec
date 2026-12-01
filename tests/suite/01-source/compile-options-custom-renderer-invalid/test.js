import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.custom-renderer-value"],
	description: "experimental.customRenderer must be true, a string or a function",
	kind: 'compile-error',
	compileOptions: {"experimental":{"customRenderer":1}},
	error: { code: "options_invalid_value" }
});
