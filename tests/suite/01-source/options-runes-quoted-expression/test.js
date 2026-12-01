import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.boolean"],
	description: "runes=\"{true}\" is a static Boolean (near miss)",
	kind: 'compile',
	warnings: []
});
