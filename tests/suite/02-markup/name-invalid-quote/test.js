import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "A quote in a tag name makes it invalid",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
