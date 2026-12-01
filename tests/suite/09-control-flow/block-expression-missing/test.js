import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.expression"],
	description: "A block expression that is not an ECMAScript expression is rejected with js_parse_error",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
