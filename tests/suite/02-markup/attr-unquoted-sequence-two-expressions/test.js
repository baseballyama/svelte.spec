import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.unquoted-sequence"],
	description: "In runes mode an unquoted value with two expressions is rejected",
	kind: "compile-error",
	error: {"code":"attribute_unquoted_sequence"}
});
