import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.error-invalid"],
	description: "A bracketed pattern that is not a valid destructuring target is rejected with js_parse_error",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
