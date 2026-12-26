import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute"],
	description: "The match of R captures the last lang= of the start tag, here inside the title attribute, so lang=\"ts\" does not enable TypeScript",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
