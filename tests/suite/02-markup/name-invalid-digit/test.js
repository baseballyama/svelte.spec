import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "A tag name starting with a digit is rejected",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
