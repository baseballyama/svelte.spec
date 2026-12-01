import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.program.end-tag"],
	description: "The script content ends at the first </script> even inside a comment",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "js_parse_error" }
});
