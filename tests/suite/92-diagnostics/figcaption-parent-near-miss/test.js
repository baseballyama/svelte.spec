import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent'],
	description: 'Blocks and components between figure and figcaption are skipped; svelte:element is assumed to be fine',
	kind: 'compile',
	warnings: []
});
