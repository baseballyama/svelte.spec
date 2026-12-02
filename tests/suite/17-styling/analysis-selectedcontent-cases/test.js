import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.analysis.has","css.analysis.nesting"],
	description: "Elements inside option elements are descendants of the selectedcontent element of the select (ported from the reference test css/selectedcontent)",
	kind: 'compile',
	warnings: []
});
