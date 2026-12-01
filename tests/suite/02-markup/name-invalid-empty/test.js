import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "An empty tag name is rejected",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
