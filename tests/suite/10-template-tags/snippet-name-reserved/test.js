import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.name"],
	description: "A reserved word as snippet name is rejected with unexpected_reserved_word",
	kind: "compile-error",
	error: {"code":"unexpected_reserved_word"}
});
