import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'Tokens must appear in the order section, address type, field name, webauthn',
	kind: 'compile-warning',
	warnings: ['a11y_autocomplete_valid', 'a11y_autocomplete_valid', 'a11y_autocomplete_valid', 'a11y_autocomplete_valid', 'a11y_autocomplete_valid']
});
