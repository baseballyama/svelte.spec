import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'Invalid autocomplete values on input are reported',
	kind: 'compile-warning',
	warnings: ['a11y_autocomplete_valid', 'a11y_autocomplete_valid', 'a11y_autocomplete_valid', 'a11y_autocomplete_valid']
});
