import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.syntax.delimiters","markup.name.invalid"],
	description: "A literal `<` followed by white space in text is rejected",
	kind: "compile-error",
	error: {"code":"tag_invalid_name"}
});
