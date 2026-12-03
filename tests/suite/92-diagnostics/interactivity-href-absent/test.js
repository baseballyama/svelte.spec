import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-to-noninteractive'],
	description: 'Near miss of interactivity-href-any-value: a and area without href are static, so a non-interactive role is not reported',
	kind: 'compile',
	warnings: []
});
