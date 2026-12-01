import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.export"],
	description: "Exporting a function that returns a derived value is allowed",
	kind: 'compile',
	warnings: []
});
