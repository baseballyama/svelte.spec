import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'An iframe without title is reported (ported from validator/a11y-iframe-has-title)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
