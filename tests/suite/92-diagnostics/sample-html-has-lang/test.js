import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'An html element without lang is reported (ported from validator/a11y-html-has-lang)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
