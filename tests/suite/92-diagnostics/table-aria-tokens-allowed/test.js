import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.aria-type.token', 'a11y.aria-type.tokenlist'],
	description: 'Every allowed token of each token and tokenlist ARIA attribute is accepted, in any ASCII case; a tokenlist may contain all of its tokens',
	kind: 'compile',
	warnings: []
});
