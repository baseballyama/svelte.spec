import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore', 'a11y.figcaption-index'],
	description: 'A svelte-ignore comment before the figure suppresses a11y_figcaption_index',
	kind: 'compile',
	warnings: []
});
