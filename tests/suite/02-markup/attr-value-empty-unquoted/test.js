import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.empty-unquoted"],
	description: "`=` followed by no value is rejected",
	kind: "compile-error",
	error: {"code":"expected_attribute_value"}
});
