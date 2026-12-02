import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.analysis.has","css.analysis.sibling"],
	description: "Mutually and self-recursive snippets terminate the analysis (ported from the reference test css/render-tag-loop)",
	kind: 'compile',
	warnings: []
});
