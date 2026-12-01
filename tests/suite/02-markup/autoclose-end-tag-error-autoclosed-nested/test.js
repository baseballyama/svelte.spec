import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag-error-autoclosed","html.autoclose.warning-end"],
	description: "The autoclosed code also applies when other elements are closed on the way",
	kind: "compile-error",
	error: {"code":"element_invalid_closing_tag_autoclosed"}
});
