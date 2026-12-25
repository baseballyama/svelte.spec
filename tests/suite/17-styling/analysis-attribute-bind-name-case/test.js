import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-directives'],
	description: 'A bind: directive possibly provides its attribute for a selector that writes the name in another letter case',
	kind: 'compile',
	warnings: []
});
