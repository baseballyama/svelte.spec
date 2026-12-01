import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.lang-any-script","ts.no-lang"],
	description: "Only the first script start tag with a lang attribute decides [TS]: lang=\"ts\" on a later script does not enable TypeScript",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
