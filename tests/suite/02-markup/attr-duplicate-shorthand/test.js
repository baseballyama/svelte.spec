import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "A shorthand and an attribute with the same name are duplicates",
	kind: "compile-error",
	error: {"code":"attribute_duplicate"}
});
