import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.distracting'],
	description: 'blink and marquee are reported (ported from validator/a11y-no-distracting-elements)',
	kind: 'compile-warning',
	warnings: ['a11y_distracting_elements', 'a11y_distracting_elements']
});
