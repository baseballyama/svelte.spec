import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'A contact or address type token alone, a section alone, webauthn alone, a contact type before an autofill field name, two field names, repeated optional tokens and tokens out of order are invalid',
	kind: 'compile-warning',
	warnings: [...Array(20).fill('a11y_autocomplete_valid')]
});
