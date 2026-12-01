import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.missing-value"],
	description: "An = with no value in a top-level script start tag",
	kind: "compile-error",
	error: {"code":"expected_attribute_value"},
});
