import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.end-tag"],
	description: "The script ends at the first </script> even inside a string literal",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
