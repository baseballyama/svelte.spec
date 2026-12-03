import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'A svelte-ignore comment before an element suppresses the warnings of its per-attribute checks, and only for that element',
	kind: 'compile-warning',
	warnings: ['a11y_accesskey', 'a11y_incorrect_aria_attribute_type_boolean']
});
