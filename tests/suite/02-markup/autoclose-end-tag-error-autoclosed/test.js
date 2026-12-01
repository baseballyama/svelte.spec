import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag-error-autoclosed"],
	description: "An end tag for an element closed by a start tag is rejected with a specific code",
	kind: "compile-error",
	error: {"code":"element_invalid_closing_tag_autoclosed"}
});
