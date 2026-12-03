import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'The autocomplete rule applies to every input with a type attribute (even without value, even hidden), compares case-insensitively, and does not apply to select or form',
	kind: 'compile-warning',
	warnings: ['a11y_autocomplete_valid', 'a11y_autocomplete_valid']
});
