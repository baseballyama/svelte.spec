import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'Each listed alternative of the required attributes of area and object satisfies the rule, and so does the only one of html, iframe and img',
	kind: 'compile',
	warnings: []
});
