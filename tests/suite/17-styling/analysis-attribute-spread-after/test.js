import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.spread'],
	description: "Id and attribute selectors that a spread attribute after an attribute of the same name might satisfy are not reported as unused (expected failure: the reference stops at the static attribute)",
	kind: 'compile',
	warnings: []
});
