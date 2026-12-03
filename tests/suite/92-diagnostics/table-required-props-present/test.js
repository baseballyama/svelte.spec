import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.required-props'],
	description: 'Each role with required properties is not reported when all of them are present',
	kind: 'compile',
	warnings: []
});
