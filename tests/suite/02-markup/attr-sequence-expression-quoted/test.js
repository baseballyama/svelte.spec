import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.sequence-expression"],
	description: "The rule also applies inside a quoted value",
	kind: "compile-error",
	error: {"code":"attribute_invalid_sequence_expression"}
});
