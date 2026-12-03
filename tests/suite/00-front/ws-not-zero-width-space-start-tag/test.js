import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.in-tags","notation.ws.not-other"],
	description: "U+200B between a tag name and an attribute is not white space: it is read as part of the tag name, which is then invalid (the end tag repeats that name, so the element is closed)",
	kind: "compile-error",
	compileOptions: {},
	error: {"code":"tag_invalid_name"}
});
