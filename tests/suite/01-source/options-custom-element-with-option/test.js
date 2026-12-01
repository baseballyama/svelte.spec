import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.missing-custom-element", "options.ce.null"],
	description: "No warning when the customElement compile option is true (near miss); null is accepted",
	kind: 'compile',
	compileOptions: {"customElement":true},
	warnings: []
});
