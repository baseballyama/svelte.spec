import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute","ts.lang-any-script"],
	description: "R does not match a start tag in which a value with > and an attribute without a value precede lang",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
