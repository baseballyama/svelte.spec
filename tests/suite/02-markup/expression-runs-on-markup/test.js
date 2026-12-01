import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.expression-runs-on"],
	description: "An unterminated expression tag followed by markup is a JavaScript parse error",
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
