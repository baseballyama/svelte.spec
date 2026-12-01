import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.sibling", "css.analysis.has"],
	description: "Mutually and self-recursive snippets do not prevent the analysis from terminating, and elements reachable through them are found",
	kind: 'compile',
	warnings: []
});
