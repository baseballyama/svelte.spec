import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'Invalid autocomplete values on input elements are reported, valid ones are not (ported from validator/a11y-autocomplete-valid)',
	kind: 'compile-warning',
	warnings: ['a11y_autocomplete_valid', 'a11y_autocomplete_valid', 'a11y_autocomplete_valid']
});
