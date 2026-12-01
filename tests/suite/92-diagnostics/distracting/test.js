import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.distracting'],
	description: 'marquee and blink are reported, even with a spread',
	kind: 'compile-warning',
	warnings: ['a11y_distracting_elements', 'a11y_distracting_elements', 'a11y_distracting_elements']
});
