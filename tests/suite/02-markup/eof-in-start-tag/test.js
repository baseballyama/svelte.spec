import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.unexpected-eof"],
	description: "Source text ending inside a start tag is rejected",
	kind: "compile-error",
	error: {"code":"unexpected_eof"}
});
