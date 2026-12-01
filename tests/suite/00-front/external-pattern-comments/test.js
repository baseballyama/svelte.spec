import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.comments","notation.syntax-error.js-parse-error"],
	description: "Bracket matching does not recognize comments, so a } inside a comment ends the pattern",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
