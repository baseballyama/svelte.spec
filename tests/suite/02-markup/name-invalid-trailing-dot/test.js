import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "A dotted name with an empty last part is invalid",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
