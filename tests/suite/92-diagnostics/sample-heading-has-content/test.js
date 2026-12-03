import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content', 'a11y.hidden'],
	description: 'Empty headings and aria-hidden headings are reported (ported from validator/a11y-heading-has-content)',
	kind: 'compile-warning',
	warnings: ['a11y_hidden', 'a11y_missing_content']
});
