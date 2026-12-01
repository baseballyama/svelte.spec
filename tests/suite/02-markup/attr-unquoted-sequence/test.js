import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.unquoted-sequence"],
	description: "In runes mode an unquoted value with text and an expression is rejected",
	kind: "compile-error",
	error: {"code":"attribute_unquoted_sequence"}
});
