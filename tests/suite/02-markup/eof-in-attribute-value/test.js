import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.unexpected-eof","attr.value.eof"],
	description: "An unterminated quoted attribute value is rejected",
	kind: "compile-error",
	error: {"code":"unexpected_eof"}
});
