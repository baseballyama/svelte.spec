import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values","notation.syntax-error.ts-retry"],
	description: "Without lang=\"ts\", a type annotation on an each context fails where } is required; the component parses with [TS] true and contains TypeScript syntax, so the code is js_parse_error",
	kind: "compile-error",
	error: {"code":"js_parse_error"},
});
