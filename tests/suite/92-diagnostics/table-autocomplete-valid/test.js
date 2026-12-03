import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'Every autofill field name token, and every contact field name token with or without each contact type token, is a valid autocomplete value, with the optional section, address type and webauthn tokens',
	kind: 'compile',
	warnings: []
});
