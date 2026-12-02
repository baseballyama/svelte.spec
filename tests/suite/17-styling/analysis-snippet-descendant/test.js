import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.snippet","css.analysis.descendant"],
	description: "Descendant selectors inside a rendered snippet (ported from the reference test css/snippets-elements)",
	kind: 'compile',
	warnings: []
});
