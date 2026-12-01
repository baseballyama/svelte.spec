import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.idlist'],
	description: 'A white-space-only idlist is accepted',
	kind: 'compile',
	warnings: []
});
