import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.img-redundant-alt'],
	description: 'Whole words only; any static aria-hidden, a spread or a dynamic alt suppress the warning',
	kind: 'compile',
	warnings: []
});
