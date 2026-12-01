import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.js-parse-error"],
	description: "A script whose content is not an ECMAScript module is rejected with js_parse_error",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "js_parse_error" }
});
