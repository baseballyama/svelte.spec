import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.value-conflict"],
	description: "textarea with both content and a value attribute is rejected",
	kind: "compile-error",
	error: {"code":"textarea_invalid_content"}
});
