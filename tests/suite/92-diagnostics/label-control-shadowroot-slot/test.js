import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A regular slot element inside a declarative shadow root template counts as a labelable descendant',
	kind: 'compile',
	warnings: []
});
