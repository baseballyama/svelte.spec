import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.expression"],
	description: "An empty key is not an expression",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
