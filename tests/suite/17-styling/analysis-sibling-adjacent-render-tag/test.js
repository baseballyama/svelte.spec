import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element of a rendered snippet may be the adjacent sibling of the element before the render tag (ported from the reference test css/siblings-combinator-render-tag)",
	kind: 'compile',
	warnings: []
});
