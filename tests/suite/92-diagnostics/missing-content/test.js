import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content'],
	description: 'Headings need content',
	kind: 'compile-warning',
	warnings: ['a11y_missing_content', 'a11y_missing_content', 'a11y_missing_content', 'a11y_missing_content', 'a11y_missing_content']
});
