import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.no-space-after-equals"],
	description: "lang= \"ts\" (white space after =) does not match the detection regular expression, so [TS] is false",
	kind: "compile-error",
	error: {"code":"js_parse_error"},
});
