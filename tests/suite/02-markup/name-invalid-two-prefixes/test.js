import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "A name with two namespace prefixes is invalid",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
