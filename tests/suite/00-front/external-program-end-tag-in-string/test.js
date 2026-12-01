import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.program.end-tag","notation.syntax-error.js-parse-error"],
	description: "The script content ends at the first </script> even inside a string literal",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "js_parse_error" }
});
