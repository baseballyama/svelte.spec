import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.handlers'],
	description: 'onClick contributes the handler name Click, which no rule looks for',
	kind: 'compile',
	warnings: []
});
