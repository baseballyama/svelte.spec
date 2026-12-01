import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.ws.optional","notation.tests.whitespace-insignificant"],
	description: "White space between { and #if is matched by _ but forbidden in runes mode by the early error block_unexpected_character",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"block_unexpected_character"}
});
