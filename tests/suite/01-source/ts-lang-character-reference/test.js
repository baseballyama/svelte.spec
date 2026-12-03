import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.raw-text","source.ts.other-values"],
	description: "lang=\"&#116;s\" is decoded to \"ts\" as a static attribute, but [TS] is computed over the raw text and is false",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
