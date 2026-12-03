import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.eof", "markup.error.unexpected-eof"],
	description: "textarea content without an end tag is rejected",
	kind: "compile-error",
	error: {"code":"unexpected_eof"}
});
