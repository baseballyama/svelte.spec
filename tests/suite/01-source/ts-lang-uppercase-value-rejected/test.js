import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.other-values"],
	description: "lang=\"TS\" does not enable TypeScript (the value is compared exactly)",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
