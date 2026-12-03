import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values"],
	description: "An as expression in an expression tag is a syntax error when [TS] is false",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
