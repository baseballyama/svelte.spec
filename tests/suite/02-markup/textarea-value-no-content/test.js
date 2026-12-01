import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.value-conflict"],
	description: "textarea with a value attribute and no content is accepted",
	kind: "compile",
	warnings: []
});
