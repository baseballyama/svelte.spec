import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent'],
	description: 'figcaption needs figure (or a svelte:element) as nearest element ancestor; a component in between is skipped, a div is not',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_parent']
});
