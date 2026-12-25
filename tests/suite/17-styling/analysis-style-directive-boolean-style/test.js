import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-directives'],
	description: 'A selector on the style attribute might match an element with a style: directive after a style attribute without a value',
	kind: 'compile',
	warnings: []
});
