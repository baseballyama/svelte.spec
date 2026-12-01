import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.name.invalid"],
	description: "An attribute name starting with a digit is rejected",
	kind: "compile-error",
	error: {"code":"attribute_invalid_name"}
});
