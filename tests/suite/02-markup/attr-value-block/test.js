import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.value.block"],
	description: "A block inside an attribute value is rejected",
	kind: "compile-error",
	error: {"code":"block_invalid_placement"}
});
