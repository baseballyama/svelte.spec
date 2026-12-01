import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.name"],
	description: "arguments is a template reserved word and cannot name a snippet",
	kind: "compile-error",
	error: {"code":"unexpected_reserved_word"}
});
