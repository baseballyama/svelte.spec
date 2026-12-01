import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.block"],
	description: "A special tag inside an attribute value is rejected",
	kind: "compile-error",
	error: {"code":"tag_invalid_placement"}
});
