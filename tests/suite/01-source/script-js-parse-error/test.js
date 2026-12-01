import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.js-parse-error"],
	description: "Script content that is not a valid module",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
