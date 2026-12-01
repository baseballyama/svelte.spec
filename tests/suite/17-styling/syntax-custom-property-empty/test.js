import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.custom-property-empty"],
	description: "A custom property with an empty value is accepted",
	kind: 'compile',
	warnings: []
});
