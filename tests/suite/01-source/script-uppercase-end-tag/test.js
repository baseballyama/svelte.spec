import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.end-tag"],
	description: "</SCRIPT> does not end a top-level script (the end tag is matched case-sensitively), so it is part of the JavaScript",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
