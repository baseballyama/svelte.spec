import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.as-is"],
	description: "The content of a nested style element is not checked",
	kind: 'compile',
	warnings: []
});
