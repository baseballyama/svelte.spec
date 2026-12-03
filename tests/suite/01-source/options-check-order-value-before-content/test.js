import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.element.check-order'],
	description: 'An invalid attribute value is reported before content (which error is reported for several error conditions is pinned only at the reference level)',
	kind: 'compile-error',
	level: 'reference',
	error: { code: 'svelte_options_invalid_attribute_value' }
});
