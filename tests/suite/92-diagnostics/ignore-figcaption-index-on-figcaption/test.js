import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore', 'a11y.figcaption-index'],
	description: 'A svelte-ignore comment before the figcaption does not suppress a11y_figcaption_index, which belongs to the figure',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_index']
});
