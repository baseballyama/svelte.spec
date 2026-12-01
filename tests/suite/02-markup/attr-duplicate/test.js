import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "Two attributes with the same name are rejected",
	kind: "compile-error",
	error: {"code":"attribute_duplicate"}
});
