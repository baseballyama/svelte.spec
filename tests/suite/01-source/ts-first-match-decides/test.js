import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.first-match"],
	description: "The first script start tag with a lang attribute decides: lang=\"js\" before lang=\"ts\" gives [TS] false",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
