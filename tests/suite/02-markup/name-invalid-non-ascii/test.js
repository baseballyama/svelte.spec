import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.invalid"],
	description: "A non-ASCII code point before the first `-` makes the name invalid",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
