import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.no-lang"],
	description: "lang=\"typescript\" does not enable TypeScript",
	kind: 'compile-error',
	error: {code: "js_parse_error"}
});
