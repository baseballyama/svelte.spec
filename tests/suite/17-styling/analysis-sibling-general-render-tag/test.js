import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element of a rendered snippet is a general sibling of the elements before the render tag (ported from the reference test css/general-siblings-combinator-render-tag)",
	kind: 'compile',
	warnings: []
});
