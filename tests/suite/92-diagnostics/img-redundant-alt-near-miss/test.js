import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.img-redundant-alt'],
	description: 'Whole words only; aria-hidden="true", a spread or a dynamic alt suppress the warning',
	kind: 'compile',
	warnings: []
});
