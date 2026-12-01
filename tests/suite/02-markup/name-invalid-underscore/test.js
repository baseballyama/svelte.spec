import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "A tag name with `_` is not a valid element name",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
