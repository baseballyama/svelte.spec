import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-values-falsy'],
	description: "Selectors that test for the value of a falsy literal on the left of && are not reported as unused (expected failure: the reference compares the stringified literal, which is truthy)",
	kind: 'compile',
	warnings: []
});
